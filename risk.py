"""A sufficient test for a fixed layout, on realizable integer pair counts."""
import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

def require(test,message):
    if not test:raise ValueError(message)

def tree(S,w):
    # Prim's algorithm on a complete graph of nonnegative weights.
    best={x:w[S[0]][x] for x in S[1:]}
    total=0
    while best:
        y=max(best,key=best.get)
        total+=best.pop(y)
        for z in best:best[z]=max(best[z],w[y][z])
    return total

def tighten(w,b,top):
    """Integer dual bounds from degrees and transitivity. Keep the best iterate."""
    n=len(w)
    if n>128 or b==1:return top
    big=(n%4)*b
    degree=b-2 if big else b-1
    u=[0]*n
    a=[list(row) for row in w]
    extra=0
    def upper():
        return (extra+degree*sum(u)+sum(sorted(u,reverse=True)[:big])+
                sum(max(0,a[i][j]) for i,j in combinations(range(n),2)))
    for _ in range(5):
        for _ in range(3):
            for i in range(n):
                row=sorted((a[i][j] for j in range(n) if i!=j),reverse=True)
                step=(row[b-2]+row[b-1])//2
                u[i]+=step
                for j in range(n):
                    if i!=j:
                        a[i][j]-=step
                        a[j][i]-=step
            top=min(top,upper())
        for i in range(n):
            pos=[j for j in range(n) if a[i][j]>0]
            for j,k in combinations(pos,2):
                t=min(a[i][j],a[i][k],-a[j][k])
                if t>0:
                    extra+=t
                    a[i][j]-=t
                    a[j][i]-=t
                    a[i][k]-=t
                    a[k][i]-=t
                    a[j][k]+=t
                    a[k][j]+=t
        top=min(top,upper())
    return top

def bound(counts,layout):
    n=len(counts)
    require(n>=4 and len(layout)==n,'four or more IDs and one layout label per ID')
    require(all(type(x)==int and 0<=x<4 for x in layout),'expected device IDs 0..3')
    S=[[i for i in range(n) if layout[i]==j] for j in range(4)]
    b=max(map(len,S))
    require(b-min(map(len,S))<=1,'capacity imbalance')
    w=counts
    require(all(len(r)==n and all(type(x)==int and x>=0 for x in r) for r in w),'expected square nonnegative integer matrix')
    N,rem=divmod(sum(map(sum,w)),12)
    require(not rem and N>0,'bad total')
    require(all(sum(r)%3==0 for r in w),'bad row sum')
    load=[sum(r)//3 for r in w]
    require(all(x<=N for x in load),'bad frequency')
    for i in range(n):
        require(w[i][i]==0,'diagonal must be zero')
        for j in range(i):
            require(w[i][j]==w[j][i] and max(0,load[i]+load[j]-N)<=w[i][j]<=min(load[i],load[j]),'inconsistent pair')
    # Upper endpoints for the best collision score. Each row has at most b-1 partners.
    top=sum(sum(sorted(r,reverse=True)[:b-1]) for r in w)//2
    if n%4:
        # Exactly r*b vertices have b-1 partners. Others have b-2.
        q=n%4
        top=min(top,(sum(sum(sorted(r,reverse=True)[:b-2]) for r in w)+
                     sum(sorted((sorted(r,reverse=True)[b-2] for r in w),reverse=True)[:q*b]))//2)
    basic=top
    top=tighten(w,b,top)
    U=0
    C=0
    for group in S:
        total=sum(load[i] for i in group)
        intra=sum(w[i][j] for i,j in combinations(group,2))
        C+=intra
        saving=max(tree(group,w),Q(intra,2))
        if len(group)<=2:saving=intra
        if len(group)==3:saving=max(saving,Q(2*intra,3))
        if len(group)==4:
            e=[w[i][j] for i,j in combinations(group,2)]
            saving=max(saving,intra-min(e)-min(e[k]+e[5-k] for k in range(3)))
        U+=min(N,total-saving)
    def cross(i,j):
        return sum(w[x][y] for x in S[i] for y in S[j])
    U=min(U,2*N+min(cross(0,1)+cross(2,3),cross(0,2)+cross(1,3),cross(0,3)+cross(1,2)))
    lower=max(Q(N),4*N-top,3*N-Q(top,2),Q(10*N-top,4),((4+b-1)//b)*N)
    require(N<=U<=4*N and U>=lower,'incompatible moment bounds')
    return dict(experts=n,tokens=N,layout_pairs=Q(C,N),row_upper=Q(basic,N),max_pair_upper=Q(top,N),
                visits_upper=Q(U,N),oracle_lower=Q(lower,N),regret_upper=Q(U-lower,N))

def demo():
    w=[[int(i!=j and i//4==j//4) for j in range(16)] for i in range(16)]
    a=[i//4 for i in range(16)]
    require(bound(w,a)['regret_upper']==0,'concentrated test')
    require(bound(w,[i%4 for i in range(16)])['regret_upper']==3,'split test')
    require(bound([[int(i!=j) for j in range(16)] for i in range(16)],a)['regret_upper']==Q(3,5),'uniform test')
    w=[[0 if i==j else 3 if i//2==j//2 else int(i//8!=j//8) for j in range(32)] for i in range(32)]
    z=bound(w,[2*(i//16)+(i//4)%2 for i in range(32)])
    require(z['regret_upper']==Q(8,9),'pool test')
    return z

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',nargs='?',help='JSON with counts and layout, omit for synthetic examples')
    parser.add_argument('--tolerance',type=Q)
    args=parser.parse_args()
    result=bound(**json.loads(Path(args.input).read_text())) if args.input else demo()
    if args.tolerance is not None:
        result['decision']='certified' if result['regret_upper']<=args.tolerance else 'inconclusive'
    print(json.dumps(result,default=str,indent=2))
