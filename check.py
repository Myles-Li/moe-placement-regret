"""Run from the release root with Python 3.10 or later."""
import hashlib, os, re, shutil, subprocess, sys
from pathlib import Path
import tempfile

def run(cmd,**kw):
    return subprocess.run(cmd,check=True,**kw)

def hashes():
    for line in Path('SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
            raise ValueError(name)
    print('Manifest OK',flush=True)

def finite():
    with tempfile.TemporaryDirectory(dir='.') as d:
        exe=Path(d).resolve()/('cover.exe' if os.name=='nt' else 'cover')
        compiler=os.environ.get('CXX') or shutil.which('c++') or shutil.which('g++') or 'cl'
        if Path(compiler).stem.lower()=='cl':
            run([compiler,'/nologo','/O2','/std:c++17','/EHsc','/Fo'+str(exe.with_suffix('.obj')),
                 '/Fe'+str(exe),'cover.cpp'])
        else:
            run([compiler,'-std=c++17','-O2','cover.cpp','-o',str(exe)])
        file=Path(d)/'uncovered.txt'
        with file.open('wb') as f:run([str(exe)],stdout=f)
        run([sys.executable,'-B','verify.py',str(file)])
        run([sys.executable,'-B','crosscheck.py'])
        run([sys.executable,'-B','table16.py'])
        for module in ('capacity4','plan16','tight','risk','test_risk','identity','triples','triple_summary'):
            run([sys.executable,'-B',module+'.py'])
        run([sys.executable,'-B','strict.py'])
        run([sys.executable,'-B','test_packing.py','--all'])
        for module in ('test_windows','access_replay','timing_summary'):
            run([sys.executable,'-B',module+'.py'])

def lean(cmd):
    os.environ['LEAN_NUM_THREADS']='1'
    for path in map(Path,['Placement.lean','Strict.lean','Weighted.lean','Parity.lean','TripleTrade.lean','Sixteen.lean','RoutePacking.lean']):
        code=path.read_bytes()
        names=set(re.findall(r'^#print axioms (\w+)',code.decode(),re.M))
        if re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',code):
            raise ValueError('unexpected proof escape')
        print(path,hashlib.sha256(code).hexdigest(),flush=True)
        p=subprocess.run(cmd+['-j1','--stdin'],input=code,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=p.stdout.decode()
        print(log,flush=True)
        p.check_returncode()
        found=set()
        for item in log.splitlines():
            if not item.strip():continue
            m=re.fullmatch(r"'\w+\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",item.strip())
            if not m:raise ValueError(item)
            found.add(m[1])
            if m[2] and set(m[2].split(', '))-{'Classical.choice','propext','Quot.sound'}:
                raise ValueError(m[2])
        if not names or names!=found:raise ValueError('missing axiom report')
        print('Verified',len(found),'axiom reports',flush=True)

def replay(path):
    for module in ('replay','sample','risk_replay','triple_replay','packing_replay','access_replay'):
        b=run([sys.executable,'-B',module+'.py',path],stdout=subprocess.PIPE).stdout
        output={'risk_replay':'risk','triple_replay':'triples','packing_replay':'packing','access_replay':'access'}.get(module,module)
        if b.splitlines()!=Path(output+'.csv').read_bytes().splitlines():
            raise ValueError('replay mismatch: '+module)
        print(module,'matched',flush=True)
    run([sys.executable,'-B','recount.py',path])

if __name__=='__main__':
    hashes()
    args=sys.argv[1:]
    if not args:finite()
    elif args[0]=='lean':lean(args[1:] or ['lake','env','lean'])
    elif args[0]=='replay' and len(args)==2:replay(args[1])
    else:raise SystemExit('use check.py [lean [launcher ...] | replay ARCHIVE]')
