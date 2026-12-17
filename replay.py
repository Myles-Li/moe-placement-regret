"""Optional CPU replay on the separate public rowstride v1 supplement."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[k]='1'
import sys, io, zipfile, hashlib, csv
from pathlib import Path
import numpy as np

def counts(r):
    x=np.zeros((len(r),64),dtype=np.int32)
    x[np.arange(len(r))[:,None],r]=1
    if x.sum()!=4*len(r): raise ValueError('bad routes')
    m=x.T@x
    np.fill_diagonal(m,0)
    return x,m

def greedy(m):
    # A degree seed followed by maximum raw affinity to the open group.
    a=np.full(64,-1)
    for k in range(4):
        for j in range(16):
            score=m[:,a==k].sum(1) if j else m.sum(1)
            a[np.argmax(np.where(a==-1,score,-1))]=k
    return a

def descend(a,m,x=None):
    a=a.copy()
    while True:
        mask=(a[:,None]==np.arange(4)).astype(np.int32)
        if x is None:
            z=(m@mask)[:,a]
            gain=z+z.T-z.diagonal()[:,None]-z.diagonal()[None,:]-2*m
        else:
            # Device i loses a visit on a unique hit of i unless j replaces
            # it, and gains a visit on a miss with j present.
            h=(x@mask)[:,a]
            only=(h==1)*x
            one=only.sum(0)[:,None]-((h==0)+only).T@x
            gain=one+one.T
        gain[a[:,None]==a[None,:]]=0
        i,j=np.unravel_index(np.argmax(gain),gain.shape)
        if gain[i,j]<=0:return a
        a[i],a[j]=a[j],a[i]

def visits(r,a):
    return int(len(r)+np.count_nonzero(np.diff(np.sort(a[r],axis=1),axis=1)))

def changed(a,b):
    from itertools import permutations
    return min(np.count_nonzero(a!=np.array(p)[b]) for p in permutations(range(4)))

def main(path):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!='7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e':
        raise ValueError('wrong supplement')
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        data=np.load(io.BytesIO(z.read('data.npz')),allow_pickle=False)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['seed','draw','method','fit_visits','test_visits','peak_calls','moved_vs_pair','layout'])
    for seed in [42,43,44]:
        start='top4-'+str(seed)+'__'
        test=data[start+'heldout_routes'].reshape(-1,4)
        if test.shape!=(65536,4):raise ValueError(test.shape)
        load=np.bincount(test.flatten(),minlength=64)
        for draw,train in enumerate(data[start+'routes']):
            x,m=counts(train)
            if len(train)!=2048:raise ValueError(train.shape)
            pool=[descend(a,m) for a in [greedy(m),np.arange(64)//16]+
                  [np.random.Generator(np.random.PCG64(100+j)).permutation(64)//16 for j in range(6)]]
            base=max(pool,key=lambda a:m[a[:,None]==a[None,:]].sum())
            methods={'contiguous':np.arange(64)//16,'greedy':greedy(m),'pair':base}
            for n in (128,512,2048):
                methods['pick'+str(n)]=min(pool,key=lambda a:visits(train[:n],a))
            methods['refine']=descend(base,m,x)
            for label,a in methods.items():
                fit=visits(train,a)
                if label=='refine':
                    # Independent check of all one-swap neighbors by direct replay.
                    local=(x@(a[:,None]==np.arange(4)).astype(np.int32))
                    for i in range(64):
                        j=np.flatnonzero((np.arange(64)>i)&(a!=a[i]))
                        delta=x[:,j]-x[:,i,None]
                        left=local[:,a[i],None]
                        right=local[:,a[j]]
                        diff=((left+delta>0).sum(0)+(right-delta>0).sum(0)
                              -(left>0).sum(0)-(right>0).sum(0))
                        if min(diff,default=0)<0:raise ValueError('missed swap')
                peak=max(sum(load[a==k]) for k in range(4))
                out.writerow([seed,draw,label,fit,visits(test,a),peak,changed(base,a),''.join(map(str,a))])
if __name__=='__main__':
    main(sys.argv[1])
