"""Offline codec checks. Pass --all for every 4-of-64 route."""
from collections import Counter
from itertools import permutations
from math import comb
from random import Random
import sys

from route_codec import K, MODES, pack, payload_bytes, rank, unpack, unrank


def require(condition):
    if not condition:
        raise ValueError("route packing check failed")


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("invalid input accepted")


def tests():
    low, high = (0, 1, 2, 3), (60, 61, 62, 63)
    require(rank(low) == 0 and rank(high) == K - 1 and K == 635376)
    require(all(rank(p) == 1 for p in permutations((0, 1, 2, 4))))
    require(pack([high, low]) == (K - 1).to_bytes(5, "little"))
    require(pack([low, high]) == ((K - 1) << 20).to_bytes(5, "little"))
    for row in [(), (0, 1, 2), (0, 1, 2, 3, 4), (0, 1, 2, 2), (-1, 0, 1, 2),
                (0, 1, 2, 64), (0, 1, 2, 3.0), (False, 1, 2, 3)]:
        reject(pack, [row])
    reject(unrank, -1)
    reject(unrank, K)
    reject(unpack, b"", -1)
    reject(pack, [low] * 4096)
    reject(pack, [], "invalid")
    reject(unpack, (1 << 20).to_bytes(3, "little"), 1)
    for u in (K, K << 20):
        reject(unpack, u.to_bytes(5, "little"), 2)
    for m in MODES:
        reject(unpack, bytes(4), 2, m)
        reject(unpack, bytes(6), 2, m)
        if m in ("ef", "ef128"):
            reject(unpack, bytes(5), 2, m)
            reject(unpack, (1 + (3 << 36)).to_bytes(5, "little"), 2, m)
            reject(unpack, (1 << 21).to_bytes(3, "little"), 1, m)
            reject(unpack, ((2 << 19) + (K - (1 << 19))).to_bytes(3, "little"), 1, m)
        elif m != "pair20":
            bound = K ** 2 if m == "sequence" else comb(K + 1, 2)
            reject(unpack, bound.to_bytes(5, "little"), 2, m)
    rng = Random(762)
    for n in (0, 1, 2, 3, 127, 128, 129, 257):
        # Force repetitions and both endpoints, including odd final lengths.
        xs = [rng.sample(range(64), 4) for _ in range(n)]
        if n >= 3:
            xs[:3] = high, high, low
        for m in MODES:
            buf = pack(xs, m)
            require(len(buf) == payload_bytes(n, m))
            ys = unpack(buf, n, m)
            step = {"multiset": max(1, n), "chunks128": 128, "ef": max(1, n), "ef128": 128}.get(m, 1)
            for i in range(0, n, step):
                require(Counter(tuple(sorted(x)) for x in xs[i:i + step]) ==
                        Counter(ys[i:i + step]))
            require(pack(ys, m) == buf)
    for sample in ([low] * 129, [high] * 129):
        require(unpack(pack(sample, "multiset"), 129, "multiset") == sample)
    # Same histogram, different first-block totals on a balanced layout.
    split = (0, 16, 32, 48)
    a, b = [low] * 128 + [split] * 128, [split] * 128 + [low] * 128
    require(pack(a, "multiset") == pack(b, "multiset"))
    require(pack(a, "chunks128") != pack(b, "chunks128"))
    require([sum(len({x // 16 for x in row}) for row in log[:128])
             for log in (a, b)] == [128, 512])
    require(pack(a, "ef") == pack(b, "ef") and pack(a, "ef128") != pack(b, "ef128"))
    # A valid codeword can change into another valid codeword.
    require(unpack(b"\x01\x00\x00", 1) != unpack(bytes(3), 1))
    require(2 ** 19 < K <= 2 ** 20)
    require(256 ** 4934 < K ** 2048 <= 256 ** 4935)
    require(256 ** 2488 < comb(K + 2047, 2048) <= 256 ** 2489)
    require(256 ** 218 < comb(K + 127, 128) <= 256 ** 219)
    require(payload_bytes(2576, "multiset") <= 3024 < payload_bytes(2577, "multiset"))
    sizes = [payload_bytes(2048, m) for m in MODES]
    require(sizes == [5120, 4935, 3504, 2489, 3648, 2615])
    print("2048 routes, payload bytes", dict(zip(MODES, sizes)))
    # Generic nonnegative histograms of known total, omitting consistency.
    for k, expected in [(2, 1048), (3, 4016), (4, 2489)]:
        total = comb(4, k) * 2048
        bins = comb(64, k)
        words = comb(total + bins - 1, min(total, bins - 1))
        require(256 ** (expected - 1) < words <= 256 ** expected)
        print("subset size", k, "dense uint32 / packed 12-bit / fixed-total bytes",
              4 * bins, (12 * bins + 7) // 8, expected)
    print("Boundary, repetition, prefix and rejection checks passed")


def receipts():
    import csv
    from pathlib import Path
    from statistics import median
    root = Path(__file__).resolve().parent
    with (root / "packing.csv").open(encoding="ascii", newline="") as f:
        fits = list(csv.DictReader(f))
    with (root / "packing_times.csv").open(encoding="ascii", newline="") as f:
        times = list(csv.DictReader(f))
    ids = [(str(seed), str(draw)) for seed in (42, 43, 44) for draw in range(4)]
    require([(r["seed"], r["draw"]) for r in fits] == ids)
    fields = ("saved_rows", "all_rows", "changed_first128", "changed_peak_vector",
              "changed_pick128", "changed_pick512", "changed_pick2048")
    totals = [sum(int(r[k]) for r in fits) for k in fields]
    require(totals == [84, 228, 83, 84, 12, 10, 0])
    print("Stored results", dict(zip(fields, totals)))
    require(len(times) == len(MODES) * len(ids))
    for m in MODES:
        require(all(int(r[m]) == payload_bytes(2048, m) for r in fits))
        data = [row for row in times if row["mode"] == m]
        require([(r["seed"], r["draw"]) for r in data] == ids)
        elapsed = [median(int(row[k]) for row in data) / 1e6
                   for k in ("encode_ns", "decode_ns")]
        print(m, "recorded median ms", *(f"{x:.2f}" for x in elapsed))


def exhaustive():
    # A direct listing in colex order, independent of binomial coefficients.
    index = 0
    for d in range(3, 64):
        for c in range(2, d):
            for b in range(1, c):
                for a in range(b):
                    row = (a, b, c, d)
                    require(rank(row) == index and unrank(index) == row)
                    index += 1
    require(index == K)
    print(index, "route indices checked")
    rng = Random(64)
    xs = [tuple(sorted(rng.sample(range(64), 4))) for _ in range(4095)]
    for m in MODES:
        decoded = unpack(pack(xs, m), len(xs), m)
        size = {"ef128": 128, "chunks128": 128, "ef": 4095, "multiset": 4095}.get(m, 1)
        for i in range(0, len(xs), size):
            require(Counter(xs[i:i + size]) == Counter(decoded[i:i + size]))
    print("All modes passed the 4095-token boundary")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--all"]):
        raise SystemExit("usage: python -B test_packing.py [--all]")
    tests()
    receipts()
    if sys.argv[1:]:
        exhaustive()
