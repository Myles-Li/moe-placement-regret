"""Summarize triple_replay.py output without external data or dependencies."""
import csv
from collections import Counter

def main():
    with open('triples.csv',encoding='ascii') as f:rows=list(csv.DictReader(f))
    series={(p,k):[r for r in rows if r['pool']==p and r['rule']==k]
            for p,k in dict.fromkeys((r['pool'],r['rule']) for r in rows)}
    print('pool rule fit later difference wins ties losses seed_differences mean_peak p95')
    for (p,k),s in series.items():
        t=series[p,'pairs']
        if [(r['seed'],r['draw']) for r in s]!=[(str(i),str(j)) for i in range(42,45) for j in range(4)]:
            raise ValueError('incomplete replay')
        def total(key):return sum(int(r[key]) for r in s)
        delta=[int(a['later'])-int(b['later']) for a,b in zip(s,t)]
        z=Counter((d>0)-(d<0) for d in delta)
        print(p,k,total('fit'),total('later'),sum(delta),z[-1],z[0],z[1],
              [sum(delta[i:i+4]) for i in (0,4,8)],round(total('peak_sum')/3072,4),round(total('p95_q4')/48,4))
        if k=='galambos':
            print('  later differences by draw',delta)
            print('  total visits over possible ties',total('min_tied_later'),total('max_tied_later'))
    # Diagnostic ablations, preserving the declared ordering on ties.
    without=augmented=0
    for i in range(12):
        saved=[v[i] for (p,k),v in series.items() if p=='saved' and k.startswith('row_')]
        if saved[-1]['rule']!='row_refine':raise ValueError('saved order')
        start=int(series['saved','pairs'][i]['later'])
        def pick(pool):return min(pool,key=lambda r:int(r['score_q4']))
        without+=int(pick(saved[:-1])['later'])-start
        augmented+=int(pick([series['endpoints','galambos'][i],saved[-1]])['later'])-start
    print('Triple differences after removing refinement from saved or adding it to endpoints',
          without,augmented)
if __name__=='__main__':main()
