"""Optional single-device integer cross-check. No distributed execution."""
import argparse,csv,time
import triple_replay as tr
from risk import require

def check(path,device):
    import torch as t
    t.set_num_threads(1)
    if device=='cuda':
        require(t.cuda.is_available(),'CUDA required')
        t.cuda.reset_peak_memory_stats()
    started=time.perf_counter()
    d=tr.data(path)
    with open('triples.csv',encoding='ascii') as f:rows=list(csv.DictReader(f))
    n=0
    for seed in (42,43,44):
        key=f'top4-{seed}__'
        test=t.tensor(d[key+'heldout_routes'].reshape(-1,4),device=device,dtype=t.long)
        for j,fit in enumerate(d[key+'routes']):
            cal=t.tensor(fit,device=device,dtype=t.long)
            for r in rows:
                if int(r['seed'])!=seed or int(r['draw'])!=j:continue
                a=t.tensor(tr.layout(r['layout']),device=device,dtype=t.long)
                ids=a[test].sort(1).values
                cost=65536+(ids[:,1:]!=ids[:,:-1]).sum()
                peak=t.bincount(ids.flatten(),minlength=4).max()
                batch=t.stack([(ids==i).any(1).view(256,256).sum(1) for i in range(4)],1).amax(1)
                b=batch.sort().values
                h=t.nn.functional.one_hot(a[cal],4).sum(1)
                c=(h*(h-1)//2).sum()
                q=(h*(h-1)*(h-2)//6).sum()
                actual=t.stack([cost,peak,batch.sum(),3*b[242]+b[243],c,q,(h>0).sum()]).tolist()
                require(actual==[int(r[k]) for k in ('later','peak_calls','peak_sum','p95_q4','pairs','triples','fit')],str(n))
                n+=1
    require(n==228,'row count')
    print(device,t.__version__,'matched',n,'rows including 84 saved rows')
    print('seconds including data load after imports',round(time.perf_counter()-started,3))
    if device=='cuda':
        print(t.cuda.get_device_name(0),'peak allocated bytes',t.cuda.max_memory_allocated())

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive')
    parser.add_argument('--device',choices=['cpu','cuda'],default='cpu')
    args=parser.parse_args()
    check(args.archive,args.device)
