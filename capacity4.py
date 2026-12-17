"""An exact upper certificate for all tables on 16 experts."""
from itertools import combinations, permutations, product
from math import factorial,prod
from fractions import Fraction as Q
import json
P=list(permutations(range(4)))
pairs=list(combinations(range(16),2))
routes=list(combinations(range(16),4))
six=list(combinations(range(4),2))
def require(ok):
    if not ok:raise ValueError('invalid upper certificate')
def weights(t):
    if t<4:return [int(t in e) for e in six]
    i,j=divmod(t-4,6)
    require(0<=i<3)
    return [1-int(k in (i,5-i))-int(k==j) for k in range(6)]
def local():
    for t in range(22):
        a=weights(t)
        for k in range(1,5):
            for r in combinations(range(4),k):
                require(sum(w for w,(i,j) in zip(a,six) if i in r and j in r)<=k-1)
def verify(N,terms):
    require(len(N)==4 and all(len(u)==4 and sum(u)==4 and min(u)>=0 for u in N))
    require(all(sum(u)==4 for u in zip(*N)))
    relabel={}
    for p,q in product(P,P):
        x=tuple(N[i][j] for i in p for j in q)
        relabel.setdefault(x,[]).append((p,q))
    key=tuple(v for row in N for v in row)
    G=relabel[key]
    size=len(relabel)*24**4//prod(factorial(n) for n in key)
    # Price in units of one quarter. Each term certifies
    # k*r <= constant + expected route price / 4.
    cells=[x for x,n in enumerate(key) for _ in range(n)]
    row=[x//4 for x in cells]
    col=[x%4 for x in cells]
    w={e:0 for e in pairs}
    K=rhs=diff=0
    for t,code in terms:
        require(t>0)
        mode=code if isinstance(code,int) else code[0]
        require(mode in (0,1,2,3,4,5,7,8,10))
        if mode not in (2,5):K+=t
        rhs+=t*{0:4,4:6,7:6,8:4}.get(mode,0)
        if mode==1:diff+=t
        ca={2:4,3:2,4:-1,5:4,7:1,8:2,10:4}.get(mode,0)
        for i,j in pairs:
            w[i,j]+=t*(ca*(row[i]==row[j])-4*(mode==2)*(col[i]==col[j]))
        if mode>=5:
            L=[routes[i] for i in code[1]]
            require(len(L)==4 and sorted(sum(map(list,L),[]))==list(range(16)))
            for h,S in enumerate(L):
                vals=[1]*6 if mode==5 else weights(code[2][h])
                for e,v in zip(combinations(S,2),vals):w[e]-=4*t*v
    require(K>0)
    # Average over the stabilizer of the overlap matrix, lifting
    # row/column permutations and arbitrary permutations inside cells.
    avg={}
    for i,j in pairs:
        def image(p,q):
            return tuple(sorted(4*p[cells[v]//4]+q[cells[v]%4] for v in (i,j)))
        orbit=min(image(p,q) for p,q in G)
        avg.setdefault(orbit,[]).append((i,j))
    z={}
    for O in avg.values():
        u=Q(sum(w[e] for e in O),len(O))
        for e in O:z[e]=u
    def val(S):
        return (rhs+4*diff*(len({row[i] for i in S})-len({col[i] for i in S}))+
                sum(z[e] for e in combinations(S,2)))/(4*K)
    mx=max(map(val,routes))
    require(mx<=Q(9,10))
    return min(relabel),size,mx
def main():
    local()
    with open('r4upper.json') as f:data=json.load(f)
    seen=set()
    total=24
    maxv=0
    for N,t in data:
        k,u,v=verify(N,t)
        require(k not in seen and any(0<x<4 for x in k))
        seen.add(k);total+=u
        maxv=max(maxv,v)
    require(len(seen)==42 and total==factorial(16)//24**4)
    print("Capacity four, overlap classes",len(seen)+1,"labelled competitors",total,"upper bound",maxv)

if __name__=='__main__':main()
