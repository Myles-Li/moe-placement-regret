"""A tight guarantee for plan16 and a smaller optimum on the same table."""
from itertools import combinations
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from table16 import patterns,check,visits,require
from plan16 import plan,blocks,ids,mask,full
from collections import Counter
import json

def weight(i,j):
    if i==j:return 0
    if i//8!=j//8:return 3
    if i//2==j//2:return 8
    return 2 if i//2^j//2==3 else 6

def main():
    w=[[weight(i,j) for j in ids] for i in ids]
    output=plan(w)
    require(output['regret_upper']==Q(9,10) and output['block_gap']==Q(9,10))
    require(output['layout']==output['pair_layout']==[x//4 for x in ids])
    L=list(map(int,'0001011122232333'))
    check(L)
    axis=[2*(i//8)+(i//2)%2 for i in ids]
    check(axis)
    logs,duals,witness=json.loads(Path('tight.json').read_text())
    require(len(logs)==1 and logs[0][0]==0 and logs[0][1]==witness)
    edges=list(combinations(ids,2))
    def recover(items):
        h=Counter()
        for k,t in items:
            require(0<=k<len(blocks) and t>0)
            h[k]+=t
        require(sum(h.values())==320)
        for i,j in edges:
            require(sum(t for k,t in h.items() if i in blocks[k] and j in blocks[k])==4*w[i][j])
        def cost(layout):
            return sum(t*visits(layout,blocks[k]) for k,t in h.items())
        return cost
    attack=recover(witness)
    require(attack(output['layout'])-attack(axis)==288)
    require(attack(axis)==640)
    optimum=full([blocks[k] for k,t in witness for _ in range(t)])
    require(optimum['visits']==2)
    cost=recover(logs[0][1])
    layouts=json.loads(Path('table16.json').read_text())[2]
    seen=set()
    total=0
    for s in layouts:
        x=list(map(int,s))
        check(x)
        k,a=patterns(x)
        require(k not in seen)
        seen.add(k)
        total+=a
        require(cost(x)-cost(axis)>=192)
    require(total==factorial(16)//24**4)
    # Verify U(L) <= 232/80 by a single signed price per block.
    saving=0
    for j in range(4):
        S=[i for i in ids if L[i]==j]
        e=[w[a][b] for a,b in combinations(S,2)]
        saving+=sum(e)-min(e)-min(e[i]+e[5-i] for i in range(3))
    require(saving==88)
    weights={mask(S):sum(w[i][j] for i,j in combinations(S,2)) for S in blocks}
    require(max(weights.values())==40)
    def competitors(used,parts,score):
        if score+40*(4-len(parts))<=136:return
        if used==65535:
            yield ''.join(str(next(i for i,g in enumerate(parts) if (1<<j)&g)) for j in ids)
            return
        left=[x for x in ids if not (1<<x)&used]
        for triple in combinations(left[1:],3):
            g=mask((left[0],*triple))
            yield from competitors(used|g,parts+[g],score+weights[g])
    require(set(competitors(0,[],0))==set(duals) and len(duals)==356)
    for name,(d,y) in duals.items():
        B=list(map(int,name))
        check(B)
        require(len(y)==120 and d>0)
        price=dict(zip(edges,y))
        require(sum(w[i][j]*price[i,j] for i,j in edges)<=48*d)
        for S in blocks:
            require(sum(price[e] for e in combinations(S,2))>=d*(visits(L,S)-visits(B,S)))
    print('Tight rule',Q(288,320),'on a table of exact value',Q(192,320),
          'competitors above cutoff',len(duals),'full optimum',optimum['visits'])
if __name__=='__main__':main()
