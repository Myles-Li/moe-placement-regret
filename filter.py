"""Exact screen for the strict upper bound. All divisions use Fraction."""
from fractions import Fraction as Q
from itertools import product, permutations, combinations_with_replacement
from math import comb
from functools import lru_cache

EPS=Q(1,10**6)
ALPHAS=[Q(k,100) for k in (30,55,72,99,120)]
def lines(z,f):
    # Return (intercept, slope, denominator) for h >= (a + c*y)/d.
    return [(Q(1,36)+29*z*z/36-11*z/18-f*11/18-110*EPS,
             Q(4,9)+14*z*z/9-10*z/9-f*10/9,
             Q(1,4)+z/2-3*z*z/4+f/2),
            (Q(1,36)+23*z*z/60+z/6-f*11/15-110*EPS,
             -Q(4,9)+8*z*z/15+4*z/15-f*4/3,
             Q(1,4)-z/10-3*z*z/20+f*3/5)]

def require(p):
    if not p:raise ValueError('verification failure')

def large():
    # Check the two quadratic coefficient triples and the degree-four
    # elimination polynomial by exact Bernstein coefficients on 16 pieces.
    def polynomials(z):
        (a,c,d),(g,h,i)=lines(z,z*(1-z)/32)
        alpha=Q(55,100)
        target=(Q(1,9)+alpha+Q(1,600))/9
        p=c+alpha*d
        q=-h-alpha*i
        return (d,i,p,q,(a-target*d)*q+(g-target*i)*p)
    # value at integer arguments gives the power basis by forward differences
    for j in range(16):
        for values in zip(*(polynomials(Q(j+x,32)) for x in range(5))):
            diff=list(values)
            poly=[Q(0)]*5
            term=[Q(1)]
            for k in range(5):
                for t,v in enumerate(term):poly[t]+=v*diff[0]
                diff=[b-a for a,b in zip(diff,diff[1:])]
                term=[(a-k*b)/(k+1) for a,b in zip([Q(0)]+term,term+[Q(0)])]
            for k in range(5):
                require(sum(poly[t]*comb(k,t)/comb(4,t) for t in range(k+1))>0)

@lru_cache(None)
def bounds(b,k):
    z=Q(k,b+k)
    (a,c,d),(g,h,i)=lines(z,z*(1-z)/(b+k-1))
    require(d>0 and i>0 and c*i>h*d)
    y=(g*d-a*i)/(c*i-h*d)
    vals=[]
    for alpha in ALPHAS:
        v=min(max((a+c*t)/d,(g+h*t)/i)+alpha*abs(t) for t in (-1,0,1,y))
        vals.append(int(v*10**9//1))
    return tuple(vals)

def rows(b):
    minima=[10**15]*len(ALPHAS)
    options=[]
    for i,j,k in product(range(-b,b+1),repeat=3):
        if (i+j+k-b)%2 or abs(i)+abs(j)+abs(k)>b:continue
        a=(i+j+k,i-j-k,j-i-k,k-i-j)
        w=tuple(map(sum,zip(*(bounds(b,abs(t)) for t in (i,j,k)))))
        minima=list(map(min,minima,w))
        options.append((a,w))
    limit=[int((Q(1,9)+t+Q(1,600))*10**9) for t in ALPHAS]
    keep=[(a,c) for a,c in options if all(x+2*y<=z for x,y,z in zip(c,minima,limit))]
    return keep,limit,minima

def matrices(b):
    # Rows of 2 by 2 overlap imbalances in the three sign bases.
    options,limit,mins=rows(b)
    if not options:return
    perms=list(permutations(range(4)))
    def valid(x):
        if any(i<0 or i%4 for i in x):return False
        return True
    # Preindex the last row by congruences and lexicographic constraints.
    buckets={}
    for z,w in options:
        buckets.setdefault(tuple(i%4 for i in z),[]).append((z,w))
    for x,u in options:

        for y,v in options:

            rem=[r-i-j for r,i,j in zip(limit,u,v)]
            if any(i<j for i,j in zip(rem,mins)):continue
            upper=[b+i+j for i,j in zip(x,y)]
            for z,w in buckets.get(tuple(-t%4 for t in upper),()):
                if any(i>j for i,j in zip(w,rem)):continue
                a=tuple(i+j for i,j in zip(upper,z))
                if not valid(a) or not (a[0]>=a[1]>=a[2]>=a[3]):continue
                m=(a,tuple(b+i-j-k for i,j,k in zip(x,y,z)),
                     tuple(b-i+j-k for i,j,k in zip(x,y,z)),
                     tuple(b-i-j+k for i,j,k in zip(x,y,z)))
                if not (m[0]>=m[1]>=m[2]>=m[3]) or min(map(min,m))<0:continue
                if any(t%4 for r in m for t in r):continue
                if any(tuple(sorted((tuple(r[j] for j in p) for r in m),reverse=True))>m
                       for p in perms):continue
                yield tuple(i//4 for row in m for i in row)
if __name__=='__main__':
    large()
    for b in range(5,32):
        print(b,len(rows(b)[0]),flush=True)
