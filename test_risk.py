"""Small regression checks against exhaustive independent enumeration."""
from itertools import combinations
from random import Random
from fractions import Fraction as Q
from risk import bound,require
def assignments(n):
    def rec(todo,layout,d):
        if not todo:
            if d==4:yield layout
            return
        if d==4:return
        for k in sorted({n//4,(n+3)//4}):
            rem=len(todo)-k
            if rem<(3-d)*(n//4) or rem>(3-d)*((n+3)//4):continue
            for a in combinations(todo[1:],k-1):
                sub=[todo[0],*a]
                L=layout[:]
                for i in sub:L[i]=d
                yield from rec([i for i in todo if i not in sub],L,d+1)
    yield from rec(list(range(n)),[0]*n,0)
def main():
    random=Random(647)
    total=0
    for n in range(4,12):
        layouts=list(assignments(n))
        for _ in range(3):
            w=[[0]*n for i in range(n)]
            data=[random.sample(range(n),4) for _ in range(19)]
            for r in data:
                for i,j in combinations(r,2):
                    w[i][j]+=1
                    w[j][i]+=1
            def visits(L):
                return Q(sum(len(set(L[i] for i in r)) for r in data),len(data))
            def score(L):
                return Q(sum(w[i][j] for i,j in combinations(range(n),2) if L[i]==L[j]),len(data))
            c=max(map(score,layouts))
            v=min(map(visits,layouts))
            total+=len(layouts)
            for L in random.sample(layouts,min(len(layouts),8)):
                a=bound(w,L)
                require(a['max_pair_upper']>=c and a['oracle_lower']<=v and a['visits_upper']>=visits(L)
                        and a['regret_upper']>=visits(L)-v,'failed interval')
    for counts,L in [([[0]*4 for i in range(4)],[0,1,2,3]),(w,[0]*n),([w[0],*w[:-1]],layouts[0])]:
        try:bound(counts,L)
        except ValueError:continue
        raise ValueError('expected invalid input')
    print('Table bounds checked against',total,'small placements')
if __name__=='__main__':main()
