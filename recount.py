"""Independent recount from published route IDs and fitted layouts."""
import replay
import numpy as np
import csv, hashlib, io, sys, zipfile
from pathlib import Path
from collections import Counter
from itertools import combinations, permutations

def check(ok):
    if not ok:
        raise ValueError('inconsistent replay record')

def count(routes,layout):
    return sum(
        w*len({layout[i],layout[j],layout[k],layout[l]}) for (i,j,k,l),w in routes.items())

data=Path(sys.argv[1]).read_bytes()
check(hashlib.sha256(data).hexdigest()=='7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e')
with zipfile.ZipFile(io.BytesIO(data)) as z:
    arrays=np.load(io.BytesIO(z.read('data.npz')),allow_pickle=False)
records=list(csv.DictReader(open('replay.csv',encoding='ascii')))
check(len(records)==84)
totals={}
for seed in range(42,45):
    prefix='top4-'+str(seed)+'__'
    def histogram(matrix):
        h=Counter(tuple(sorted(x)) for x in matrix.tolist())
        check(all(len(set(e))==4 and min(e)>=0 and max(e)<64 for e in h))
        return h
    out=histogram(arrays[prefix+'heldout_routes'].reshape(-1,4))
    for draw,train in enumerate(arrays[prefix+'routes']):
        fit=histogram(train)
        group={d['method']:d for d in records if int(d['seed'])==seed and int(d['draw'])==draw}
        check(len(group)==7)
        base=group['pair']['layout']
        edges=Counter()
        for e,w in fit.items():
            for i,j in combinations(e,2):
                edges[i,j]+=w
                edges[j,i]+=w
        for i,j in combinations(range(64),2):
            if base[i]!=base[j]:
                check(sum((edges[i,k]-edges[j,k])*((base[k]==base[i])-(base[k]==base[j]))
                          for k in range(64) if k!=i and k!=j)>=0)
        for method,d in group.items():
            a=d['layout']
            check(Counter(a)==Counter({c:16 for c in '0123'}))
            calls=Counter()
            for e,w in out.items():
                for i in e:calls[a[i]]+=w
            moves=64-max(sum(p[int(i)]==j for i,j in zip(a,base)) for p in permutations('0123'))
            result=(count(fit,a),count(out,a),max(calls.values()),moves)
            check(result==tuple(int(d[k]) for k in ('fit_visits','test_visits','peak_calls','moved_vs_pair')))
            totals[method]=[v+w for v,w in zip(totals.get(method,[0]*4),result)]
for method,t in totals.items():print(method,*t)
