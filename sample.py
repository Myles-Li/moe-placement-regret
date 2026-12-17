"""Compare two scores on identical resamples of the fixed calibration log."""
import replay as rp
import numpy as np
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
import sys, io

def costs(r,a):
    d=a[r]
    v=1+np.count_nonzero(np.diff(np.sort(d,axis=1),axis=1),axis=1)
    c=sum((d[:,i]==d[:,j]).astype(int) for i in range(4) for j in range(i))
    return v,c

raw=Path(sys.argv[1]).read_bytes()
if sha256(raw).hexdigest()!='7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e':
    raise ValueError('wrong supplement')
with ZipFile(io.BytesIO(raw)) as z:
    data=np.load(io.BytesIO(z.read('data.npz')),allow_pickle=False)
rng=np.random.Generator(np.random.PCG64(98761))
print("seed,draw,size,score,fit_excess_sum,test_change_sum,selection_ties")
for seed in [42,43,44]:
    prefix='top4-'+str(seed)+'__'
    test=data[prefix+'heldout_routes'].reshape(-1,4)
    for draw,train in enumerate(data[prefix+'routes']):
        _,m=rp.counts(train)
        starts=[rp.greedy(m),np.arange(64)//16]+[
            np.random.Generator(np.random.PCG64(100+j)).permutation(64)//16 for j in range(6)]
        pool=[rp.descend(a,m) for a in starts]
        v,c=np.asarray([costs(train,a) for a in pool]).transpose(1,0,2)
        fit=v.sum(1)
        pair=c.sum(1)
        val=np.array([rp.visits(test,a) for a in pool])
        if not all(pair[j]*2==m[a[:,None]==a[None,:]].sum() for j,a in enumerate(pool)):
            raise ValueError('pair count')
        sample=rng.integers(0,len(train),size=(256,512))
        for n in [128,512]:
            for mode in ['plain','corrected']:
                h=sample[:,:n]
                loss=2*v[:,h].sum(2)*len(train)
                if mode=='corrected':
                    loss+=c[:,h].sum(2)*len(train)-pair[:,None]*n
                pick=loss.argmin(0)
                ties=np.count_nonzero((loss==loss.min(0)).sum(0)>1)
                print(seed,draw,n,mode,(fit[pick]-fit.min()).sum(),
                      (val[pick]-val[pair.argmax()]).sum(),ties,sep=',')
