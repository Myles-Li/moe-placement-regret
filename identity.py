"""Exact interpolation check of the two projected price polynomials."""
from strict import A,B,prices
from filter import Q,lines,require,EPS
from itertools import product

def project(z,f,y,h,price,delta=0,shift=0):
    # Odd Walsh moments vanish under simultaneous negation.
    L=Q(1,9)
    kernel=[[1,0,0,y],[0,L,y*L,0],[0,y*L,L,0],[y,0,0,h]]
    had=[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]
    ans=Q(0)
    for i,j in product(range(4),repeat=2):
        mass=sum(had[i][a]*kernel[a][b]*had[j][b] for a,b in product(range(4),repeat=2))*Q(1,16)
        def distribution(i):
            if i in [0,3]:
                rate=z+delta if i==0 else z-delta
                return [(i,1-rate),(4 if i==0 else 5,rate)]
            return [(i,1)]
        val=sum(p*q*price[r][s] for r,p in distribution(i) for s,q in distribution(j))
        if i==j and i in [0,3]:
            k=4 if i==0 else 5
            val+=(f+shift if i==0 else f-shift)*(2*price[i][k]-price[i][i]-price[k][k])
        ans+=mass*val/5
    return ans

def main():
    prices()
    for z,f,y,h in product([Q(0),Q(1),Q(2)],*[ [Q(0),Q(1)] for i in range(3)]):
        for p,(a,c,d) in zip((A,B),lines(z,f)):
            require(project(z,f,y,h,p)==3-110*EPS-a-c*y+d*h)
            m=h/16+5*y/36+Q(11,144)
            r=h/16+y/9+Q(7,144)
            coeff=4*r-8*m if p==A else -(36*r+48*m)/5
            for delta,shift in product(map(Q,range(3)),map(Q,range(2))):
                require(project(z,f,y,h,p,delta,shift)==3-110*EPS-a-c*y+d*h+delta**2*coeff)
    for g in (A,B):
        flip=(3,2,1,0,5,4)
        require(all(g[i][j]==g[flip[i]][flip[j]] for i,j in product(range(6),repeat=2)))
    for b in range(5,32):
        for k in range(b+1):
            n=b+k
            z=Q(k,n)
            f=z*(1-z)/(n-1)
            require(z*(1-z)+f==Q(k*(n-k),n*(n-1)))
            require(z*z-f==Q(k*(k-1),n*(n-1)))
    print('Projection, sign reversal and sampling identities checked')
if __name__=='__main__':main()
