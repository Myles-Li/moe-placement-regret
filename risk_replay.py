"""Check same-table bounds against calibration costs."""
import replay as rp
from risk import bound,require
import numpy as np
import csv,sys,io,zipfile,hashlib
from pathlib import Path
from fractions import Fraction as Q
raw=Path(sys.argv[1]).read_bytes()
require(hashlib.sha256(raw).hexdigest()=='7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e','archive')
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    arrays=np.load(io.BytesIO(z.read('data.npz')),allow_pickle=False)
records=list(csv.DictReader(open('replay.csv',encoding='ascii')))
out=csv.writer(sys.stdout,lineterminator='\n')
out.writerow(['seed','draw','method','visits_upper','oracle_lower','regret_upper','basic_regret_upper'])
for seed in (42,43,44):
    for draw,r in enumerate(arrays[f'top4-{seed}__routes']):
        w=rp.counts(r)[1].tolist()
        results=[]
        for row in records:
            if int(row['seed'])!=seed or int(row['draw'])!=draw:continue
            z=bound(w,list(map(int,row['layout'])))
            v=Q(int(row['fit_visits']),len(r))
            require(z['oracle_lower']<=v<=z['visits_upper'],'out of interval')
            results.append((z,v))
            c=z['row_upper']
            basic=z['visits_upper']-max(Q(1),4-c,3-c/2,(10-c)/4)
            require(basic>=z['regret_upper'],'bad baseline')
            out.writerow([seed,draw,row['method'],z['visits_upper'],z['oracle_lower'],z['regret_upper'],basic])
        require(all(v-min(t for _,t in results)<=z['regret_upper'] for z,v in results),'bad lower bound')
