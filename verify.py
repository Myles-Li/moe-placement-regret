"""Exact verification. Run in the release directory with Python 3.10+."""
import gzip
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from fractions import Fraction as F
import sys

def require(test):
    if not test:
        raise ValueError("certificate mismatch")

def canon(s):
    # Sort within twins, then pools, then the full list of four pools.
    def key(p):
        twins = [''.join(sorted(p[int(a)] for a in s[i:i+2])) for i in range(0,32,2)]
        return ''.join(sorted(''.join(sorted(twins[j:j+4])) for j in range(0,16,4)))
    return min(key(p) for p in permutations("0123"))

def audit16():
    people = range(16)
    groups = list(combinations(people,4))
    hist = {}
    for a,b in product(range(2),repeat=2):
        def x(h,i,j,k):
            return 8*h + 2*(2*i+j if (a,b)[h]==0 else 2*j+i) + k
        rows = [tuple(x(h,i,j,k) for j,k in product(range(2),repeat=2))
                for h,i in product(range(2),repeat=2)]
        cols = [tuple(x(h,i,j,k) for i,k in product(range(2),repeat=2))
                for h,j in product(range(2),repeat=2)]
        log = rows*2+[(x(0,0,j,s),x(0,1,j,s^l),x(1,0,l,t),x(1,1,l,t^j))
                      for j,l,s,t in product(range(2),repeat=4)]
        pairs = Counter(e for r in log for e in combinations(sorted(r),2))
        require(all(len(set(r))==4 for r in log))
        for i,j in combinations(people,2):
            require(pairs[i,j] == (1 if i//8!=j//8 else 0 if i//2^j//2==3 else 2))
        h = {g: sum(not set(g).isdisjoint(r) for r in log) for g in groups}
        require(all(h[g]==12 if g in cols else h[g]>=16 for g in groups))
        require(sum(h[g] for g in rows)==72)
        require(sum(h[g] for g in cols)==48)
        hist[a,b] = h
    # Direct check on all unlabelled placements, independent of the row argument.
    blocks = {}
    for g in groups:
        mask = sum(1<<i for i in g)
        blocks[mask] = tuple(h[g] for h in hist.values())
    def covers(mask,depth):
        if depth==1:
            yield blocks[mask]
            return
        bit = mask & -mask
        for t in combinations((1<<i for i in people if (1<<i)&(mask-bit)),3):
            m = bit+sum(t)
            for x in covers(mask-m,depth-1):
                yield tuple(a+b for a,b in zip(blocks[m],x))
    out = Counter(map(max,covers(65535,4)))
    require(sum(out.values())==2627625 and min(out)==64)
    print("16 experts, placements",sum(out.values()),"minimum worst total",min(out),
          "oracle 48/24, regret 2/3")

def fast_family():
    # Direct construction for each parity class. Endpoint parity can be set
    # separately on every permutation. Its pair marginals are checked below.
    for u in range(2):
        log = []
        for i,j in combinations(range(4),2):
            for a in range(4):
                log.extend([(8*i+2*a,8*i+2*a+1,8*j+2*a,8*j+2*a+1)]*2)
        for p in permutations(range(4)):
            if sum(p[i]>p[j] for i,j in combinations(range(4),2))%2!=u:
                continue
            alts=[]
            for mask,parity in product((7,11,13,14,15),range(2)):
                r=[tuple(8*i+2*p[i]+bits[i] for i in range(4))
                   for bits in product(range(2),repeat=4) if sum(b for i,b in enumerate(bits) if mask>>i&1)%2==parity]
                alts.append(Counter(e for row in r for e in combinations(row,2)))
                if mask==15 and not parity:log.extend(r)
            require(all(pair==alts[0] for pair in alts[1:]))
        shift = (0,1,2,3) if u else (1,0,2,3)
        B = [(i//2%4)^shift[i//8] for i in range(32)]
        require(len(log)==144 and all(len({B[i] for i in r})==2 for r in log))
        freq=Counter(e for r in log for e in combinations(r,2))
        require(all(freq[i,j]==(6 if i//2==j//2 else 2 if i//8!=j//8 else 0)
                    for i,j in combinations(range(32),2)))
    print("32 experts, two parity classes and all local bit choices checked")

def exceptions(path):
    failures={canon(s) for s in Path(path).read_text(encoding='ascii').splitlines()}
    original=len(failures)
    lowest=F(4)
    with gzip.open("exceptions.gz","rt",encoding="ascii") as f:
        for line in f:
            layout,*rows=line.split()
            require(Counter(layout)==Counter({c:8 for c in '0123'}))
            failures.remove(canon(layout))
            pairs=[0]*1024
            mass=value=0
            for row in rows:
                a=tuple(ord(c)-65 for c in row[:4])
                w=int(row[4:])
                require(w>0 and len(set(a))==4 and all(0<=i<32 for i in a))
                require(len({i//2%4 for i in a})==2)
                value+=w*len({layout[i] for i in a})
                mass+=w
                # Independently flip each like-coloured twin. A single expert
                # occurs with weight 1/2 at each endpoint under this action.
                for i,j in combinations(a,2):
                    if i//2==j//2:
                        pairs[min(i,j)*32+max(i,j)]+=4*w
                    else:
                        for x in (i,i^1 if layout[i]==layout[i^1] else i):
                            for y in (j,j^1 if layout[j]==layout[j^1] else j):
                                pairs[min(x,y)*32+max(x,y)]+=w
            require(mass>0 and 24*value>=67*mass)
            for i,j in combinations(range(32),2):
                require(72*pairs[32*i+j]==4*mass*(3 if i//2==j//2 else 1 if i//8!=j//8 else 0))
            lowest=min(lowest,F(value,mass))
    require(not failures and original==3118)
    print("32 experts, exceptional classes",original,"minimum mean",lowest,"oracle 2, regret",lowest-2)

if __name__=="__main__":
    audit16()
    fast_family()
    exceptions(sys.argv[1] if len(sys.argv)>1 else 'uncovered.txt')
