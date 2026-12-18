"""Deterministic top-4 placement on sixteen experts from labelled triple counts."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import argparse, json
from plan16 import optimize, blocks
from risk import require

def summarize(routes):
    hist=Counter()
    for route in routes:
        require(len(route)==len(set(route))==4 and all(type(x)==int and x>=0 for x in route),
                'four distinct nonnegative integer IDs required')
        hist.update(combinations(sorted(route),3))
    return hist

def pairs_from_triples(hist):
    pairs=Counter()
    for s,w in hist.items():
        for e in combinations(s,2):pairs[e]+=w
    require(all(x%2==0 for x in pairs.values()),'odd doubled pair count')
    return {e:w//2 for e,w in pairs.items()}

def quarter_score(hist,layout):
    # Contributions of a triple on one, two or three devices.
    return sum(w*(1,2,4)[len({layout[i] for i in s})-1] for s,w in hist.items())

def plan16(triples):
    """Input rows [i,j,k,count]. Counts are assumed realizable by a log."""
    hist={}
    for row in triples:
        require(len(row)==4 and all(type(x)==int for x in row),'integer rows required')
        i,j,k,w=row
        require(0<=i<j<k<16 and w>0 and (i,j,k) not in hist,'invalid triple')
        hist[i,j,k]=w
    n,r=divmod(sum(hist.values()),4)
    require(n>0 and not r and max(hist.values())<=n,'bad total')
    m=pairs_from_triples(hist)
    for i in range(16):
        x=sum(t for s,t in hist.items() if i in s)
        require(x%3==0 and x<=3*n,'bad single count')
    saved,L=optimize([4*sum(m.get(e,0) for e in combinations(b,2))-
                      3*sum(hist.get(t,0) for t in combinations(b,3)) for b in blocks])
    score=quarter_score(hist,L)
    require(score==16*n-saved and 4*n<=score<=16*n,'inconsistent score')
    u=min(Q(4),Q(score+n,4*n))
    return dict(layout=L,requests=n,proxy=Q(score,4*n),visits_upper=u,
                regret_upper=u-Q(score,4*n))

def parity():
    # MoEAtlas D.5.4, in two disjoint pools.
    return [[tuple(2*i+x for i,x in enumerate(w))
              for w in product(range(2),repeat=4) if sum(w)%2==p] for p in range(2)]

def test():
    for r in product(range(4),repeat=4):
        v=len(set(r))
        p=sum(i==j for i,j in combinations(r,2))
        t=sum(i==j==k for i,j,k in combinations(r,3))
        e=int(3 in Counter(r).values())
        require(4*v==16-4*p+3*t+e==quarter_score(summarize([range(4)]),r)+e,'identity')
    a,b=parity()
    require(summarize(a)==summarize(b),'triple margins')
    # Enumerate every placement of one pool into up to four devices.
    def charge(L,S):return sum(len({L[i] for i in r}) for r in S)
    costs=Counter((charge(L,a),charge(L,b)) for L in product(range(4),repeat=8)
                  if max(Counter(L).values())<=4)
    require(min(map(max,costs))==16 and min(map(sum,costs))==30 and
            min(min(k) for k in costs)==14,'pool game')
    # Check two opposite parities against the two pure logs.
    axes=[[i%2 for i in range(8)],[i%2 ^ int(i<2) for i in range(8)]]
    require(all(sorted((charge(L,a),charge(L,b)))==[14,16] for L in axes),'oracle')
    require(sum(charge(L,a+b) for L in axes)==60,'orientation totals')
    # For a fixed transversal use all 16 orientations uniformly.
    require(all(sum(len({(i%2)^s[i//2] for i in r}) for s in product(range(2),repeat=4))==30
                for r in a+b),'uniform hedge')
    def combined(x,y):return x+[tuple(8+i for i in r) for r in y]
    hist=summarize(combined(a,a))
    result=plan16([[*t,w] for t,w in hist.items()])
    require(result['proxy']==Q(7,4) and result['regret_upper']==Q(1,4),'planner')
    worst=0
    for x,y in product((a,b),repeat=2):
        r=combined(x,y)
        require(summarize(r)==hist,'pooled table')
        worst=max(worst,charge(result['layout'],r))
    require(worst==32,'adverse log')
    print('Triple table, pool placements',sum(costs.values()),'worst',worst,'oracle 28/16, regret 1/4, mixed 1/8')
    return result

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',help='JSON with a triples list of [i,j,k,count] rows')
    args=parser.parse_args()
    result=plan16(json.loads(Path(args.input).read_text())['triples']) if args.input else test()
    print(json.dumps(result,default=str))
