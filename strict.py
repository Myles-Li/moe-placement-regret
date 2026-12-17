"""Verify the uniform strict upper bound. Run from the release root."""
from filter import EPS, Q, require, large, matrices
from itertools import combinations, combinations_with_replacement, product
from math import lcm
import gzip,json

# Prices multiplied by five. Label 4 joins device 1, label 5 joins device 2.
A=[[1,3,3,5,3,5],[3,1,7,3,1,5],[3,7,1,3,5,1],
   [5,3,3,1,5,3],[3,1,5,5,1,3],[5,5,1,3,3,1]]
A=[[5*x for x in row] for row in A]
B=[[5,15,15,35,17,17],[15,5,25,15,5,21],[15,25,5,15,21,5],
   [35,15,15,5,17,17],[17,5,21,17,5,17],[17,21,5,17,17,5]]
devices=(0,1,2,3,1,2)
signs=[[1 if i//k%4 in (0,j) else -1 for i in range(16)]
       for k in (4,1) for j in (1,2,3)]

def prices():
    for D in (A,B):
        require(all(D[i][j]==D[j][i] and 0<=D[i][j]<=35 for i,j in product(range(6),repeat=2)))
        for t in combinations_with_replacement(range(6),4):
            require(sum(D[i][j] for i,j in combinations(t,2))>=30*len(set(devices[i] for i in t)))

def shapes(n):
    # All cell multisets that survive the deletion.
    active=[i for i,x in enumerate(n) if x>=2]
    return [r for r in combinations_with_replacement(active,4)
            if len({x//4 for x in r}) in (1,4) and
               sorted([sum(x%4==j for x in r) for j in range(4)])==[0,0,2,2]]

def check(n,certificate):
    rr=shapes(n)
    moves,dual=certificate
    if not rr:
        require(not moves and not dual)
        return
    # Common scale for ordered pair expectations and all without-replacement terms.
    L=180*lcm(*(x*y-(x if i==j else 0)
                for i,x in enumerate(n) for j,y in enumerate(n) if min(x,y)>=2))
    K=[[0]*16 for _ in range(16)]
    W=0
    for kind,s,m,w in moves:
        require(w>0 and kind in (0,1) and len(m)==len(s)==16)
        W+=w
        D=(A,B)[kind]
        counts=[0]*4
        labels=[]
        for a,x,y in zip(map(int,s),n,m):
            require(0<=y<=x and 0<=a<4 and (a in (0,3) or not y))
            c=4 if a==0 else 5
            counts[a]+=x-y
            counts[devices[c]]+=y
            labels.append([(a,x-y),(c,y)])
        require(counts==[sum(n)//4]*4)
        for i,j in product(range(16),repeat=2):
            if min(n[i],n[j])<2:continue
            num=sum(r*(t-(i==j and u==v))*D[u][v]
                    for u,r in labels[i] for v,t in labels[j])
            den=5*n[i]*(n[j]-(i==j))
            require(L%den==0)
            K[i][j]+=w*num*(L//den)
    coeff=[0]*96
    for i,w in dual:
        require(0<=i<96)
        coeff[i]+=w
    d=max(map(abs,coeff))
    for i,j in product(range(16),repeat=2):
        K[i][j]-=sum(coeff[6*i+k]*(9*g[j]-g[i]) for k,g in enumerate(signs))*(L//9)
    for r in rr:
        t=sum(K[i][j]+K[j][i] for i,j in combinations(r,2))
        # If no move is present the dual alone contradicts feasibility.
        cap=3*W if W else 0
        require(t*EPS.denominator < 12*L*(cap*EPS.denominator-500*W-540*d))

def main():
    prices()
    large()
    with gzip.open('upper.gz','rt') as f:
        records=[json.loads(row) for row in f]
    cert={tuple(n):z for n,z in records}
    require(len(cert)==len(records)==2010)
    for n,z in cert.items():check(n,z)
    print("All dual inequalities OK",flush=True)
    hist=[]
    for b in range(5,32):
        count=0
        for n in matrices(b):
            require(min(n)>=0 and sum(n)==4*b and n in cert)
            del cert[n]
            count+=1
        hist.append(count)
    require(not cert)
    print('Screen survivors at capacities 5 to 31',hist)
    print('Strict bound verified at epsilon =',EPS)
if __name__=='__main__':main()
