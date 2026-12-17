"""A 16-expert table with exact deterministic regret 264/365."""
from itertools import combinations,product,permutations
from collections import Counter
from fractions import Fraction as F
from math import factorial
import json

def require(x):
    if not x:raise ValueError('bad 16-expert certificate')

def value(i,j):
    if i//8!=j//8:return 66
    if i//2==j//2:return 175
    if i//2^j//2==3:return 6
    return 95

def visits(l,r):return len({l[x] for x in r})

def check(l):
    require(Counter(l)==Counter({i:4 for i in range(4)}))

def patterns(x):
    # Opposite twin cells are paired together. The square symmetry
    # can independently swap the two ends of each diagonal.
    def norm(t):
        return tuple(sorted(tuple(sorted(tuple(sorted(t[j:j+2])) for j in group))
                            for group in ((0,6),(2,4))))
    sets=set()
    for p in permutations(range(4)):
        z=[p[i] for i in x]
        a,b=norm(z[:8]),norm(z[8:])
        sets.add((a,b))
        sets.add((b,a))
    def size(t):
        left,right=t
        z=2 if left!=right else 1
        for d in t:
            if d[0]!=d[1]:z*=2
            for pair in d:
                if pair[0]!=pair[1]:z*=2
        return z
    return min(sets),len(sets)*size(a)*size(b)

def main():
    with open('table16.json') as f:logs,prices,layouts=json.load(f)
    people=range(16)
    edges=list(combinations(people,2))
    routes=list(combinations(people,4))
    axes=[tuple(2*(i//8)+(i//(2<<(a,b)[i//8]))%2 for i in people)
          for a,b in product(range(2),repeat=2)]
    target=tuple(map(int,'1122332300002311'))
    check(target)
    for b in axes:check(b)
    W=[value(i,j) for i,j in edges]
    require(sum(W)==1460*6)
    attacks=[]
    for j,items in logs:
        denominator=sum(w for k,w in items)
        require(denominator>0)
        q=Counter()
        comp=0
        for k,w in items:
            require(w>0 and 0<=k<len(routes))
            for e in combinations(routes[k],2):q[e]+=w
            comp+=w*visits(axes[j],routes[k])
        require(all(1460*q[e]==denominator*value(*e) for e in edges))
        attacks.append((items,comp,denominator))
    seen=set()
    total=0
    for s in layouts:
        l=tuple(map(int,s))
        check(l)
        key,amount=patterns(l)
        require(key not in seen)
        seen.add(key)
        total+=amount
        score=sum(value(i,j) for i,j in edges if l[i]==l[j])
        require(score<=2688 or score==2920 and key==patterns(axes[0])[0])
        require(any(365*(sum(w*visits(l,routes[k]) for k,w in items)-c)>=264*d
                    for items,c,d in attacks))
    require(total==factorial(16)//factorial(4)**4 and len(seen)==635)
    require(len(prices)==5)
    for (d,p),b in zip(prices,[None]+axes):
        require(len(p)==120 and d>0)
        y=dict(zip(edges,p))
        for r in routes:
            v=visits(target,r)-(visits(b,r) if b else 0)
            require(sum(y[e] for e in combinations(r,2))>=d*v)
        require(sum(i*j for i,j in zip(p,W)) <= d*(1056 if b else 4181))
    require(4181-4*1460+2688<=1056)
    print('Weighted table, layouts',total,'orbits',len(seen),'logs',len(logs),'dual bounds',len(prices),'exact value',F(1056,1460))

if __name__=='__main__':main()
