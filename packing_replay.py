"""Rebuild packing.csv from rowstride's separate v1 supplement (NumPy)."""
import csv
import hashlib
import io
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
from time import perf_counter_ns
import zipfile

from route_codec import MODES, pack, unpack

SHA = "7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e"


def require(test, message):
    if not test:
        raise ValueError(message)


def subset_counts(rows, k):
    return Counter(subset for row in rows for subset in combinations(sorted(row), k))


def batch_costs(rows, layout):
    # Per 128 tokens, total visits and number of tokens reaching each device.
    stats = []
    for start in range(0, len(rows), 128):
        counts = [0] * 4
        for row in rows[start:start + 128]:
            for d in set(layout[i] for i in row):
                counts[int(d)] += 1
        stats.append((sum(counts), counts))
    return stats


def peaks(stats):
    return [max(a + b for a, b in zip(x[1], y[1]))
            for x, y in zip(stats[::2], stats[1::2])]


def match(records, seed, draw):
    return [r for r in records if (int(r["seed"]), int(r["draw"])) == (seed, draw)]


def check(rows, saved, records, timing):
    from replay import counts
    from triple_replay import endpoints
    import numpy as np
    pool = ["".join(map(str, a)) for a in endpoints(counts(np.array(rows))[1])]
    pool_keys = {s: tuple(s.index(d) for d in s) for s in pool}
    # Compare partitions up to relabelling, with the first minimum as in Section 9.
    def pick(stats, n):
        return min(pool, key=lambda s: sum(b[0] for b in stats[s][:n // 128]))

    require(len(saved) == 7 and len(records) == 19, "missing layouts")
    require([(r["method"], r["layout"], r["fit_visits"]) for r in saved] ==
            [(r["rule"][4:], r["layout"], r["fit"]) for r in records
             if r["rule"].startswith("row_")], "layout cross-reference")
    orig = [tuple(sorted(row)) for row in rows]
    pairs, triples = subset_counts(rows, 2), subset_counts(rows, 3)
    layouts = {r["layout"] for r in records} | set(pool)
    for layout in layouts:
        require(all(layout.count(d) == 16 for d in "0123") and len(layout) == 64,
                "unbalanced assignment")
    reference = {s: batch_costs(rows, s) for s in layouts}
    lengths = (128, 512, 2048)
    for n in lengths:
        chosen = next(r["layout"] for r in saved if r["method"] == "pick" + str(n))
        require(chosen == pick(reference, n), "reference placement")
    sizes = []
    for mode in MODES:
        start = perf_counter_ns()
        blob = pack(rows, mode)
        middle = perf_counter_ns()
        result = unpack(blob, len(rows), mode)
        end = perf_counter_ns()
        timing[mode].append((middle - start, end - middle))
        sizes.append(len(blob))
        if mode in ("pair20", "sequence"):
            require(result == orig, "route sequence")
        step = 2048 if mode in ("multiset", "ef") else 128
        for i in range(0, len(rows), step):
            require(Counter(orig[i:i + step]) == Counter(result[i:i + step]), "histogram")
        require(pairs == subset_counts(result, 2), "pair table")
        require(triples == subset_counts(result, 3), "triple table")
        stats = {s: batch_costs(result, s) for s in layouts}
        changed_pick = [int(pool_keys[pick(reference, n)] != pool_keys[pick(stats, n)])
                        for n in lengths]
        require(changed_pick[-1] == 0, "full placement")
        if mode not in ("multiset", "ef"):
            require(not any(changed_pick), "prefix placement")
            require(reference == stats, "128-token totals")
        for r in records:
            s = r["layout"]
            visits = sum(b[0] for b in stats[s])
            # Score directly on restored routes by the occupancy pattern.
            p = t = 0
            for row in result:
                for a in Counter(s[i] for i in row).values():
                    p += (0, 0, 1, 3, 6)[a]
                    t += (0, 0, 0, 1, 4)[a]
            unit = 4 * len(rows) - p + t
            require([p, t, 4 * unit - t, unit, visits] ==
                    [int(r[k]) for k in ("pairs", "triples", "score_q4", "unit_score", "fit")],
                    "calibration score")
        if mode == "multiset":
            # Diagnostic only. Treating sorted ranks as chronological is wrong.
            canonical = result
            keys = [r["layout"] for r in saved]
            prefix = sum(reference[s][0][0] != stats[s][0][0] for s in keys)
            changed = sum(peaks(reference[s]) != peaks(stats[s]) for s in keys)
        if mode == "ef":
            require(canonical == result, "histogram order")
    require(sizes == [5120, 4935, 3504, 2489, 3648, 2615], "payload bytes")
    return [*sizes, len(pairs), len(triples), len(set(orig)), len(saved), len(records),
            prefix, changed, *changed_pick]


def main(path, times):
    timing = {m: [] for m in MODES}
    import numpy as np
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SHA, "unexpected supplement version")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        payload = archive.read("data.npz")
    with open("replay.csv", encoding="ascii", newline="") as f:
        saved = list(csv.DictReader(f))
    with open("triples.csv", encoding="ascii", newline="") as f:
        records = list(csv.DictReader(f))
    require(len(saved) == 84 and len(records) == 228, "record count")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["seed", "draw", *MODES, "nonzero_pairs", "nonzero_triples",
                  "nonzero_routes", "saved_rows", "all_rows", "changed_first128",
                  "changed_peak_vector", "changed_pick128",
                  "changed_pick512", "changed_pick2048"])
    with np.load(io.BytesIO(payload), allow_pickle=False) as data:
        for seed in (42, 43, 44):
            cube = data[f"top4-{seed}__routes"]
            require(cube.shape == (4, 2048, 4) and cube.dtype == np.uint8, "route array")
            for draw, rows in enumerate(cube.tolist()):
                out.writerow([seed, draw, *check(rows, match(saved, seed, draw),
                                                 match(records, seed, draw), timing)])
    if times:
        from statistics import median
        for mode, rows in timing.items():
            enc, dec = zip(*rows)
            print(mode, "per-log ns", rows, file=sys.stderr)
            print(mode, "median encode/decode elapsed ms", median(enc) / 1e6, median(dec) / 1e6,
                  file=sys.stderr)


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[2:] not in ([], ["--timings"]):
        raise SystemExit("usage: python -B packing_replay.py supplement.zip [--timings]")
    main(sys.argv[1], len(sys.argv) == 3)
