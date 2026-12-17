"""Deterministic placement on 16 experts, with a guarantee of at most 9/10."""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as Q
from risk import bound, require, tree
from pathlib import Path
import argparse,json

ids=range(16)
blocks=list(combinations(ids,4))
def mask(group):
    return sum(1<<x for x in group)
masks=[mask(s) for s in blocks]

def optimize(scores):
    """Maximize additive block score. Fix the block containing the first free ID."""
    lookup=dict(zip(masks,scores))
    @lru_cache(None)
    def rec(free):
        if free.bit_count()==4:return lookup[free],(free,)
        first=free & -free
        rest=[1<<i for i in ids if free & (1<<i) and 1<<i!=first]
        best=None
        for a,b,c in combinations(rest,3):
            g=first+a+b+c
            value,tail=rec(free-g)
            value+=lookup[g]
            if best is None or value>best[0]:
                best=value,(g,)+tail
        return best
    value,groups=rec(65535)
    layout=[next(k for k,g in enumerate(groups) if g & (1<<i)) for i in ids]
    return value,layout

def plan(counts):
    require(len(counts)==16,'expected 16 experts')
    N=bound(counts,[x//4 for x in ids])['tokens']
    load=[sum(row)//3 for row in counts]
    pair=[]
    upper=[]
    for S in blocks:
        e=[counts[i][j] for i,j in combinations(S,2)]
        pair.append(sum(e))
        # Twice the savings from a tree, the collision bound or a signed price.
        saving=max(2*tree(S,counts),sum(e),2*(sum(e)-min(e)-min(e[i]+e[5-i] for i in range(3))))
        upper.append(-min(2*N,2*sum(load[i] for i in S)-saving))
    c,A=optimize(pair)
    val,L=optimize(upper)
    c=Q(c,N)
    lo=max(4-c,3-c/2,(10-c)/4)
    u=-Q(val,2*N)-lo
    a=min(1,c/2,(6-c)/4)
    # If the alternative cannot certify 9/10, Appendix E certifies A.
    pick=u<=min(a,Q(9,10))
    layout=L if pick else A
    gap=u if pick else min(a,Q(9,10))
    cross=bound(counts,layout)
    require(cross['layout_pairs']<=c<=cross['max_pair_upper'],'pair optimum')
    gap=min(gap,cross['visits_upper']-lo)
    require(0<=gap<=Q(9,10),'bad interval')
    return dict(layout=layout,rule='block' if pick else 'pair',regret_upper=gap,
                max_pairs=c,oracle_lower=lo,block_gap=u,pair_layout=A)

def full(routes):
    """Optimize the actual empirical visits, for offline comparison only."""
    require(routes and all(len(S)==len(set(S))==4 and all(type(x)==int and x in ids for x in S)
                           for S in routes),'expected nonempty lists of four distinct IDs')
    from collections import Counter
    hist=Counter(mask(s) for s in routes)
    value,L=optimize([-sum(w for a,w in hist.items() if g&a) for g in masks])
    return dict(layout=L,visits=Q(-value,len(routes)))

def test():
    from table16 import value
    for name,f in [('uniform',lambda i,j:1),('two halves',lambda i,j:
            1 if i//8!=j//8 else 0 if i//2^j//2==3 else 2),('weighted',value)]:
        w=[[f(i,j) if i!=j else 0 for j in ids] for i in ids]
        result=plan(w)
        print(name,result)
        require(result['regret_upper']>={'uniform':Q(3,5),'two halves':Q(2,3),'weighted':Q(264,365)}[name],'known lower')
    uniform_inside=[[0 if i==j else 2 if i//4==j//4 else 1 for j in ids] for i in ids]
    branch=plan(uniform_inside)
    require(branch['rule']=='pair' and branch['block_gap']==1 and branch['regret_upper']==Q(9,10),
            'overlap fallback')
    print('fallback',branch)
    logs=json.loads(Path('table16.json').read_text())[0]
    j,items=logs[0]
    routes=[blocks[i] for i,w in items for _ in range(w)]
    oracle=full(routes)
    def visits(L):return Q(sum(len({L[i] for i in S}) for S in routes),len(routes))
    require(oracle['visits']==visits(oracle['layout']) and
            0<=visits(result['layout'])-oracle['visits']<=result['regret_upper'],'log check')
    print('weighted log',len(routes),'full',oracle['visits'],'pair',visits(result['pair_layout']),
          'output',visits(result['layout']))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',help='JSON with counts, or routes with --full')
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    if args.input:
        data=json.loads(Path(args.input).read_text())
        print(json.dumps(full(data['routes']) if args.full else plan(data['counts']),default=str,indent=2))
    else:test()
