"""Independent finite checks for the paper. No third-party dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multi, product, permutations
from math import comb

def expect(p):
    if not p:
        raise ValueError("failed check")

def affine():
    # Polynomial multiplication in binary, reduced by X^2+X+1.
    def mul(a,b):
        t=a*(b%2) ^ ((a<<1)*(b//2))
        return t^7 if t&4 else t
    pts=list(product(range(4),repeat=2))
    lines=[[p for p in pts if p[0]==t] for t in range(4)]
    lines+=[[p for p in pts if p[1]==(mul(p[0],a)^b)] for a,b in pts]
    expect(all(len(l)==4 for l in lines))
    expect(Counter(tuple(e) for l in lines for e in combinations(l,2))==Counter(combinations(pts,2)))
    expect(sum(len({x for x,y in l}) for l in lines)==68)
    expect(sum(len({y^mul(x,x) for x,y in l}) for l in lines)==56)
    expect(4*(1-F(comb(12,4),comb(16,4)))-F(56,20)==F(51,455))
    print("Affine example 68 vs 56, mixed gap on the log 51/455")

def rigidity():
    count=0
    for k in range(1,5):
        for rows in product(list(combinations(range(k),2)),repeat=k):
            if any(sum(j in r for r in rows)!=2 for j in range(k)):
                continue
            options=[z for z in product(*rows) if all(z.count(j) in (0,2) for j in range(k))]
            expect(bool(options)==(k%2==0))
            if k!=4:continue
            count+=1
            for ordering in permutations(range(4)):
                halves=[ordering[:2],ordering[2:]]
                if all(set(rows[a])&set(rows[b]) for a,b in halves):break
            else:raise ValueError("no matching")
            banned=set()
            for a,b in halves:
                good={(x[a],x[b]) for x in options}
                expect(len(good)==2 and len({x for x,y in good})==len({y for x,y in good})==2)
                for i,j in product(rows[a],rows[b]):
                    if (i,j) not in good:banned.add(frozenset([(a,i),(b,j)]))
            expect(len(banned)==4)
            cells=[(a,i) for a in range(4) for i in rows[a]]
            for z in multi(cells,4):
                if any(z.count(e)>2 for e in z):continue
                f=sum(frozenset(p) in banned for p in combinations(z,2))
                expect(f<=4)
                if len({a for a,j in z}) in (1,4) and sorted(Counter(j for a,j in z).values())==[2,2]:
                    expect(f==0)
            for half in halves:
                four=[e for e in cells if e[0] in half]
                for n in (3,4):
                    for z in combinations(four,n):
                        expect(sum(frozenset(e) in banned for e in combinations(z,2))>=n-2)
    print("Appendix A, labelled four-by-four incidence patterns",count)
    for a in product(range(4),repeat=4):
        k=list(Counter(a).values())
        d=8-2*len(k)-sum(comb(j,2) for j in k)
        disjoint=int(a[0]==a[1])+int(a[2]==a[3])
        expect(disjoint<=2*int(len(k)==1)+d)
        expect(len(k)<=2+a.count(0)*a.count(1)+a.count(2)*a.count(3))

def randomized():
    # Directly enumerate each conditional law for a fixed hidden comparator.
    logs={3:[],4:[]}
    for s in combinations(range(32),4):
        if any(i//8==j//8 and i//2!=j//2 for i,j in combinations(s,2)):continue
        if sorted(Counter(i//2%4 for i in s).values())!=[2,2]:continue
        k=len({i//8 for i in s})
        if k in logs:logs[k].append(s)
    pairs=Counter()
    for k,rs in logs.items():
        u=F(5-k,3*len(rs))
        for s in rs:
            for e in combinations(s,2):pairs[e]+=u
    for i,j in combinations(range(32),2):
        expect(pairs[i,j]==F(3 if i//2==j//2 else 1 if i//8!=j//8 else 0,72))
    def miss(n):
        u=[F(8-x,8) for x in n]
        return F(1,6)*sum(a*b*c for a,b,c in combinations(u,3))+u[0]*u[1]*u[2]*u[3]/3
    expect(max(miss(n) for n in multi(range(9),4) if sum(n)==8)==F(99,256))
    print("Mixed lower law, route counts",list(map(len,logs.values())),"maximum miss 99/256")

if __name__=="__main__":
    affine()
    rigidity()
    randomized()
