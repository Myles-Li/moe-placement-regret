"""Offline ranking and load comparisons. Read only the v1 final-layer arrays."""
import replay
import numpy as np
from triples import summarize, pairs_from_triples, quarter_score
from itertools import combinations
from pathlib import Path
import io,zipfile,hashlib,csv,sys
from risk import require

def data(path):
    raw=Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest()=='7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e','wrong supplement')
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        return np.load(io.BytesIO(z.read('data.npz')),allow_pickle=False)

def records():
    with open('replay.csv',encoding='ascii') as f:return list(csv.DictReader(f))

def layout(s):
    a=np.array(list(map(int,s)),dtype=np.int64)
    require(len(a)==64 and np.array_equal(np.bincount(a),[16]*4),'layout')
    return a

def checkroutes(r,n):
    require(r.shape==(n,4) and r.dtype.kind in 'iu' and r.min()>=0 and r.max()<64
            and np.all(np.diff(np.sort(r.astype(np.int64),axis=1),axis=1)>0),'routes')

def metrics(L,r):
    y=L[r]
    h=np.stack([(y==d).sum(1) for d in range(4)],axis=1)
    loads=(h>0).reshape(-1,256,4).sum(1).max(1)
    # Linear interpolation at 0.95 * (256-1) = 242.25.
    t=sorted(map(int,loads))
    return int((h>0).sum()),int(h.sum(0).max()),sum(t),3*t[242]+t[243]

def endpoints(m):
    starts=[replay.greedy(m),np.arange(64)//16]
    starts += [np.random.Generator(np.random.PCG64(100+j)).permutation(64)//16 for j in range(6)]
    return [replay.descend(a,m) for a in starts]

def one_swap(a):
    result=[a]
    for i,j in combinations(range(64),2):
        if a[i]!=a[j]:
            z=a.copy()
            z[i],z[j]=z[j],z[i]
            result.append(z)
    return result

def tables(r):
    hist=summarize(r.tolist())
    w=np.zeros((64,64),dtype=np.int64)
    for (i,j),v in pairs_from_triples(hist).items():
        w[i,j]=w[j,i]=v
    require(np.array_equal(w,replay.counts(r)[1]),'pair projection')
    return hist,w

def evaluate(candidates,hist,m,r):
    # Evaluate all proxy scores before using the log for the full comparator.
    n=sum(hist.values())//4
    i,j=np.triu_indices(64,1)
    x,y,z=np.asarray(list(hist)).T
    weights=np.asarray(list(hist.values()),dtype=np.int64)
    C=[];T=[];V=[]
    for start in range(0,len(candidates),64):
        a=np.array(candidates[start:start+64])
        C.extend(((a[:,i]==a[:,j])@m[i,j]).tolist())
        T.extend((((a[:,x]==a[:,y])&(a[:,x]==a[:,z]))@weights).tolist())
    for start in range(0,len(candidates),64):
        a=np.array(candidates[start:start+64])
        h=np.stack([(a[:,r]==d).sum(2) for d in range(4)],axis=2)
        cost=(h>0).sum((1,2))
        pair=(h*(h-1)//2).sum((1,2))
        tri=(h*(h-1)*(h-2)//6).sum((1,2))
        require(np.array_equal(pair,C[start:start+64]) and np.array_equal(tri,T[start:start+64]),'direct scores')
        require(np.all(4*cost==16*n-4*pair+3*tri+(h==3).sum((1,2))),'remainder')
        V.extend(cost.tolist())
    return [(c,t,16*n-4*c+3*t,4*n-c+t,v) for c,t,v in zip(C,T,V)]

def main(path):
    d=data(path)
    rows=records()
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['seed','draw','pool','rule','index','ties','pairs','triples','score_q4',
                  'unit_score','fit','later','peak_calls','peak_sum','p95_q4','min_tied_later','max_tied_later','layout'])
    for seed in (42,43,44):
        test=d[f'top4-{seed}__heldout_routes'].reshape(-1,4)
        checkroutes(test,65536)
        for draw,r in enumerate(d[f'top4-{seed}__routes']):
            checkroutes(r,2048)
            hist,m=tables(r)
            old=[row for row in rows if int(row['seed'])==seed and int(row['draw'])==draw]
            require(len(old)==7,'shortlist size')
            ep=endpoints(m)
            base=max(ep,key=lambda L:m[L[:,None]==L[None,:]].sum())
            require(np.array_equal(base,layout(old[2]['layout'])),'pair start')
            cache={}
            for pool,cand in [('saved',[layout(row['layout']) for row in old]),
                              ('endpoints',ep),('swap',one_swap(base))]:
                scores=evaluate(cand,hist,m,r)
                def emit(rule,j,tied):
                    L=cand[j]; key=''.join(map(str,L))
                    if key not in cache:cache[key]=metrics(L,test)
                    v=cache[key]
                    if pool=='saved':
                        require(v[:2]==(int(old[j]['test_visits']),int(old[j]['peak_calls']))
                                and scores[j][-1]==int(old[j]['fit_visits']),'legacy counts')
                    require(scores[j][2]==quarter_score(hist,L),'labelled score')
                    # Diagnostics only. Selection already fixed by calibration and list order.
                    late=[]
                    for i in tied:
                        y=''.join(map(str,cand[i]))
                        if y not in cache:cache[y]=metrics(cand[i],test)
                        late.append(cache[y][0])
                    out.writerow([seed,draw,pool,rule,j,len(tied),*scores[j],*v,min(late),max(late),key])
                if pool=='saved':
                    for j,row in enumerate(old):emit('row_'+row['method'],j,[j])
                for rule,k in [('pairs',0),('galambos',2),('unit',3),('full',4)]:
                    values=[(-1 if k==0 else 1)*s[k] for s in scores]
                    j=values.index(min(values))
                    if rule=='galambos':
                        require(4*(scores[j][-1]-min(t[-1] for t in scores))<=len(r),'proxy loss')
                    emit(rule,j,[i for i,w in enumerate(values) if w==values[j]])

if __name__=='__main__':main(sys.argv[1])
