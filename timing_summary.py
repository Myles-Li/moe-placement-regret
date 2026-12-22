"""Read timing receipts, with no performance threshold in the tests."""
import csv
from math import isfinite
from pathlib import Path
from statistics import median
import sys


def summary(path, native):
    groups = {}
    with path.open(encoding="ascii", newline="") as f:
        for row in csv.DictReader(f):
            name,method = row["case"],row["method"]
            key = (name,method,int(row["frames"]),int(row["layouts"]))
            v = float(row["ns_per_job"])/1000
            sample = int(row["sample"])
            values = groups.setdefault(key,{})
            if not (isfinite(v) and v>0) or sample in values:
                raise ValueError(row)
            values[sample] = v
    expected = set()
    if native:
        for job,n,l in [("cold1",1,1),("cold8",1,8),("reuse768",768,1),
                        ("one",1,1),("eight",1,8),("reuse12",12,1),("reuse192",192,1),
                        ("resident8",1,8),("ready",1,1),("build",0,0)]:
            for m in ("binary","idbook","mask","dense"):
                if job!="build" or m!="binary":
                    expected.add((job,m,n,l))
    else:
        for m in ("tight128","joint128","pair20","sequence","ef128"):
            for job in ("encode","decode"):
                expected.add((job,m,1,0))
        for m in ("tight128","joint128","pair20","ef128"):
            expected.add(("read128",m,1,0))
        for m in ("ids","ranks"):
            expected.add(("ready",m,1,1))
        for m in ("unpack","dense"):
            expected.add(("fixed",m,1,1))
        expected.add(("build","dense",0,0))
    if set(groups)!=expected:
        raise ValueError("missing or extra timings")
    print(path.name,"microseconds per job (min / median / max), median per frame-layout")
    for (job,m,n,l),r in sorted(groups.items()):
        if set(r)!=set(range(9 if native else 7)):
            raise ValueError("sample count")
        v = list(r.values())
        print(f"{job:10} {m:10} {min(v):10.3f} {median(v):10.3f} {max(v):10.3f}",
              f"{median(v)/(n*l):9.3f}" if n*l else "")


if __name__=="__main__":
    if len(sys.argv) not in (1,3):
        raise SystemExit("use timing_summary.py [native.csv python.csv]")
    for i,name in enumerate(sys.argv[1:] or ["native_times.csv","python_times.csv"]):
        summary(Path(name),i==0)
