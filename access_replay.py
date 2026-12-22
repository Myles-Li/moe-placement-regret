"""Deterministic checks and optional single-thread CPU timings. See README."""
import argparse
import csv
import hashlib
import io
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter_ns
import zipfile

from route_codec import K, pack, unpack, unrank
from window_codec import SIZES, encode, decode, window, read_window
from ef_direct import costs, indices, score
from packing_replay import SHA, require, match
from test_windows import independent, rejects


def compiler(exe):
    cxx = os.environ.get("CXX") or shutil.which("c++") or shutil.which("g++") or "cl"
    if Path(cxx).stem.lower() == "cl":
        args = ["/nologo","/O2","/std:c++17","/EHsc","/Fo"+str(exe.with_suffix(".obj")),
                "/Fe"+str(exe),"efscore.cpp"]
    else:
        args = ["-O2","-std=c++17","efscore.cpp","-o",str(exe)]
    subprocess.run([cxx]+args, stdout=sys.stderr, check=True)


def total(rows, layout):
    return sum(len({layout[e] for e in row}) for row in rows)


def encode_input(blob, layouts):
    require(len(layouts)==19 and len(blob)==3648, "native input format")
    return blob + b"".join(map(bytes,layouts))


def run_native(exe, data):
    raw = subprocess.run([str(exe)],input=data,stdout=subprocess.PIPE,check=True).stdout
    return [list(map(int,line.split())) for line in raw.splitlines()]


def smoke(exe):
    layout = tuple(i//16 for i in range(64))
    rev = tuple(i%4 for i in range(64))
    table = costs(layout)
    for r in range(K):
        require(table[r]==len({layout[e] for e in unrank(r)}),"Python table order")
    rejects(costs, layout[:-1])
    rejects(costs, (0,)*64)
    rejects(score,bytes(3648),table[:-1])
    rows = [unrank(r) for r in [0,1,4095,4096,4097,K-2,K-1,K-1]*256]
    expected = []
    records = []
    layouts = [layout,rev]*9+[layout]
    for frame in [rows,[unrank(0)]*2048,[unrank(K-1)]*2048]:
        blob = pack(frame,"ef128")
        require(score(blob,table)==total(frame,layout),"Python direct sum")
        records.append(encode_input(blob,layouts))
        expected.extend([[total(frame[:128],l)]*16 for l in layouts])
    require(run_native(exe,b"".join(records))==expected,"native rank boundaries")
    rng = random.Random(614)
    probe = [rng.sample(range(64),4) for _ in range(2048)]
    other = [tuple(rng.sample(layout,64)) for _ in range(19)]
    expected = [[total(probe[i:i+128],l) for i in range(0,2048,128)] for l in other]
    trial = pack(probe,"ef128")
    require(run_native(exe,encode_input(trial,other))==expected,"random layouts")
    require(score(trial,costs(other[0]))==sum(expected[0]),"fresh cost table")
    blank = pack([unrank(0)]*2048,"ef128")
    bad = [bytes(3648),blank[:227]+bytes([128])+blank[228:],
           bytes([1])+blank[1:],blank[:-1]+bytes([128])]
    # Largest high quotient with an unused low suffix.
    over = bytearray(blob)
    over[191] = 255
    bad.append(bytes(over))
    for b in bad:
        rejects(score,b,table)
        rejects(unpack,b,2048,"ef128")
    rejects(score,blob[:-1],table)
    def reject(data):
        p = subprocess.run([str(exe)],input=data,stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
        require(p.returncode==1 and b"invalid payload" in p.stderr,"native invalid input")
    for b in bad:
        reject(encode_input(b,layouts))
    reject(encode_input(blob,layouts)[:-1])
    reject(encode_input(blob,[(0,)*64]*19))
    print("Python and native score paths, 635376 ranks and invalid frames OK")


def load(path):
    import numpy as np
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==SHA,"wrong v1 supplement")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        arrays = z.read("data.npz")
    with open("triples.csv",encoding="ascii",newline="") as f:
        saved = list(csv.DictReader(f))
    frames = []
    with np.load(io.BytesIO(arrays),allow_pickle=False) as data:
        for seed in (42,43,44):
            cube = data[f"top4-{seed}__routes"]
            require(cube.shape==(4,2048,4) and cube.dtype==np.uint8,"unexpected data shape")
            for draw,rows in enumerate(cube.tolist()):
                records = match(saved,seed,draw)
                layouts = [tuple(map(int,r["layout"])) for r in records]
                fits = [int(r["fit"]) for r in records]
                frames.append((seed,draw,rows,layouts,fits,pack(rows,"ef128")))
    return frames


def verify(frames,exe):
    sample = random.Random(2436)
    result = [["seed","draw","tight128","joint128","ef128","random_reads","rows",
               "blocks_checked","fit_sum","sorted_first_changed","sorted_first_visit_changes"]]
    expected = []
    records = []
    memo = {}
    for seed,draw,rows,layouts,fits,blob in frames:
        base = [tuple(sorted(x)) for x in rows]
        ref = [[total(base[j:j+128],l) for j in range(0,2048,128)] for l in layouts]
        require(list(map(sum,ref))==fits,"saved reference")
        sizes = []
        for m in SIZES:
            wire = encode(rows,m)
            sizes.append(len(wire))
            independent(wire,rows,m)
            require(decode(wire,m)==base,"full reconstruction")
            ordered = [None]*16
            for i in sample.sample(range(16),16):
                off,n = window(m,i)
                ordered[i] = read_window(wire[off:off+n],m,i)
                require(ordered[i]==base[i*128:i*128+128],"wrong independent window")
            require([[total(part,l) for part in ordered] for l in layouts]==ref,"window scores")
        restored = unpack(blob,2048,"ef128")
        paired = pack(rows,"pair20")
        for i in range(16):
            require(unpack(paired[320*i:320*(i+1)],128,"pair20")==base[128*i:128*(i+1)],
                    "pair20 aligned read")
            require(unpack(blob[228*i:228*(i+1)],128,"ef128")==restored[128*i:128*(i+1)],
                    "ef128 aligned read")
        require([unrank(r) for r in indices(blob)]==restored,"EF index stream")
        for l,v in zip(layouts,fits):
            if l not in memo:
                memo[l] = costs(l)
            require(score(blob,memo[l])==v==total(restored,l),"Python EF score")
        expected.extend(ref)
        records.append(encode_input(blob,layouts))
        changed = sum(total(base[:1],l)!=total(restored[:1],l) for l in layouts)
        result.append([seed,draw,*sizes,len(blob),32,len(fits),16*len(fits),sum(fits),
                       int(base[0]!=restored[0]),changed])
    require(run_native(exe,b"".join(records))==expected and len(expected)==228,"native comparisons")
    csv.writer(sys.stdout,lineterminator="\n").writerows(result)


def bank_of(frames):
    # First eight distinct partitions, modulo renaming, from the saved layout rows.
    seen = {}
    for _,_,_,layouts,_,_ in frames:
        for l in layouts:
            seen.setdefault(tuple(l.index(d) for d in l),l)
    require(len(seen)>=8,"insufficient distinct layouts")
    return list(seen.values())[:8]


def py_times(frames,bank):
    rng = random.Random(3619)
    packets = []
    for _,_,rows,_,_,_ in frames:
        packets.append({**{m:encode(rows,m) for m in SIZES},
                        **{m:pack(rows,m) for m in ["sequence","pair20","ef128"]}})
    def prebuilt(blob,table):
        return score(blob,table)
    # Same OR/popcount function for a cached ID list and a freshly decoded list.
    def by_id(rows,ms):
        return sum((ms[a]|ms[b]|ms[c]|ms[d]).bit_count() for a,b,c,d in rows)
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["case","method","sample","ns_per_job","frames","layouts"])
    l = bank[0]
    ms = [1<<d for d in l]
    table = costs(l)
    ids = [unpack(p["ef128"],2048,"ef128") for p in packets]
    ranks = [list(indices(p["ef128"])) for p in packets]
    for trial in range(-1,7):
        jobs = {}
        for j,(_,_,rows,_,_,b) in enumerate(frames):
            methods = []
            for m,buf in packets[j].items():
                if m in SIZES:
                    methods.extend([("encode",m,lambda m=m:encode(rows,m)),
                                    ("decode",m,lambda m=m,buf=buf:decode(buf,m))])
                    order = rng.sample(range(16),16)
                    def random_reads(m=m,buf=buf,order=order):
                        for i in order:
                            a,n = window(m,i)
                            read_window(buf[a:a+n],m,i)
                    methods.append(("read128",m,random_reads))
                else:
                    methods.extend([("encode",m,lambda m=m:pack(rows,m)),
                                    ("decode",m,lambda m=m,buf=buf:unpack(buf,2048,m))])
                    if m in ("pair20","ef128"):
                        n = len(buf)//16
                        order = rng.sample(range(16),16)
                        def aligned(m=m,buf=buf,order=order,n=n):
                            for i in order:
                                unpack(buf[n*i:n*(i+1)],128,m)
                        methods.append(("read128",m,aligned))
            methods.extend([("fixed","unpack",lambda:by_id(unpack(b,2048,"ef128"),ms)),
                            ("fixed","dense",lambda:prebuilt(b,table)),
                            ("ready","ids",lambda:by_id(ids[j],ms)),
                            ("ready","ranks",lambda:sum(map(table.__getitem__,ranks[j])))])
            rng.shuffle(methods)
            for case,m,fn in methods:
                start = perf_counter_ns()
                val = fn()
                elapsed = perf_counter_ns()-start
                if case in ("fixed","ready"):
                    require(val==by_id(ids[j],ms),"Python scoring mismatch")
                del val
                jobs.setdefault((case,m),[]).append(elapsed/(16 if case=="read128" else 1))
        start = perf_counter_ns()
        costs(bank[trial%8])
        jobs["build","dense"] = [perf_counter_ns()-start]
        if trial>=0:
            for (case,m),v in sorted(jobs.items()):
                out.writerow([case,m,trial,round(sum(v)/len(v),2),int(case!="build"),
                              int(case in ("fixed","ready"))])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("supplement",nargs="?")
    parser.add_argument("--bench",choices=("native","python"))
    args = parser.parse_args()
    if args.bench and not args.supplement:
        parser.error("benchmarks need a supplement")
    if args.supplement:
        frames = load(args.supplement)
        bank = bank_of(frames)
        if args.bench=="python":
            py_times(frames,bank)
            return
    with tempfile.TemporaryDirectory(dir=".") as d:
        exe = Path(d).resolve()/("efscore.exe" if os.name=="nt" else "efscore")
        compiler(exe)
        if not args.supplement:
            smoke(exe)
        elif args.bench:
            data = b"".join(map(bytes,bank))
            data += b"".join(encode_input(b,l) for _,_,_,l,_,b in frames)
            raw = subprocess.run([str(exe),"--bench"],input=data,stdout=subprocess.PIPE,check=True)
            sys.stdout.write(raw.stdout.decode("ascii").replace("\r\n","\n"))
        else:
            verify(frames,exe)


if __name__ == "__main__":
    main()
