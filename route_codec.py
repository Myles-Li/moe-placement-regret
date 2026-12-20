"""Fixed-size payloads for top-4 placement logs. See Appendix J.

The caller supplies the mode and token count. IDs are integers in [0,64).
Only the unordered set of IDs is retained within each token.
"""
from bisect import bisect_right
from math import comb

K = comb(64, 4)
LIMIT = 4095
MODES = ("pair20", "sequence", "chunks128", "multiset", "ef128", "ef")
_TABLES = [tuple(comb(i, j) for i in range(64)) for j in range(5)]


def rank(row):
    """Zero-based colex rank, independent of the order of the four IDs."""
    ids = tuple(row)
    if (len(ids) != 4 or any(type(x) is not int or not 0 <= x < 64 for x in ids)
            or len(set(ids)) != 4):
        raise ValueError("expected four distinct integer IDs from 0 through 63")
    a, b, c, d = sorted(ids)
    return a + _TABLES[2][b] + _TABLES[3][c] + _TABLES[4][d]


def unrank(u):
    if type(u) is not int or not 0 <= u < K:
        raise ValueError("unused route index")
    out = []
    for j in (4, 3, 2, 1):
        i = bisect_right(_TABLES[j], u) - 1
        out.append(i)
        u -= _TABLES[j][i]
    return tuple(reversed(out))


def _blocks(mode, n):
    if mode not in MODES or type(n) is not int or not 0 <= n <= LIMIT:
        raise ValueError("check the mode and token count (0 through 4095)")
    step = {"pair20": 2, "chunks128": 128, "ef128": 128}.get(mode, LIMIT)
    for start in range(0, n, step):
        k = min(n - start, step)
        if mode == "pair20":
            size = 1 << (20 * k)
        elif mode == "sequence":
            size = K ** k
        elif mode in ("ef", "ef128"):
            ell = (K // k).bit_length() - 1
            size = 1 << (k * ell + k + ((K - 1) >> ell))
        else:
            size = comb(K + k - 1, k)
        yield start, k, size, ((size - 1).bit_length() + 7) // 8


def payload_bytes(n, mode="pair20"):
    return sum(w for _, _, _, w in _blocks(mode, n))


def _multiset_rank(ranks):
    # Repeated indices become distinct by adding zero-based offsets.
    return sum(comb(r + i, i + 1) for i, r in enumerate(sorted(ranks)))


def _multiset_indices(u, k, size):
    out = [0] * k
    hi = K + k - 1
    c = size
    for j in range(k, 0, -1):
        if not u:
            break
        if k <= 128:
            # Find the greatest x < hi with C(x,j) <= u.
            lo = j - 1
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if comb(mid, j) <= u:
                    lo = mid
                else:
                    hi = mid
            hi = lo
            c = comb(hi, j)
        else:
            # On long logs, walk down Pascal's triangle with small divisors.
            # Initially c = C(hi, j). No approximation or division by zero.
            while c > u:
                c = c * (hi - j) // hi
                hi -= 1
        out[j - 1] = hi - (j - 1)
        u -= c
        if k > 128 and u:
            c = c * j // hi
            hi -= 1
    return out


def _ef_number(ranks):
    # Low parts in input rank order after sorting, then the high-part bitmap.
    k = len(ranks)
    ell = (K // k).bit_length() - 1
    mask = (1 << ell) - 1
    high = low = 0
    for i, r in enumerate(sorted(ranks)):
        low |= (r & mask) << (i * ell)
        high |= 1 << ((r >> ell) + i)
    return (high << (k * ell)) | low


def _ef_indices(u, k):
    ell = (K // k).bit_length() - 1
    mask = (1 << ell) - 1
    high = u >> (k * ell)
    if high.bit_count() != k:
        raise ValueError("wrong population in high bitmap")
    out = []
    for i in range(k):
        bit = high & -high
        h = bit.bit_length() - 1 - i
        high -= bit
        r = (h << ell) | ((u >> (ell * i)) & mask)
        if r >= K or (out and r < out[-1]):
            raise ValueError("noncanonical sorted ranks")
        out.append(r)
    return out


def pack(routes, mode="pair20"):
    """Encode up to 4095 rows. The payload has no header or integrity tag."""
    pieces = bytearray()
    for start, k, _, w in _blocks(mode, len(routes)):
        ranks = [rank(row) for row in routes[start:start + k]]
        if mode in ("pair20", "sequence"):
            base = (1 << 20) if mode == "pair20" else K
            u = 0
            for r in reversed(ranks):
                u = u * base + r
        elif mode in ("ef", "ef128"):
            u = _ef_number(ranks)
        else:
            u = _multiset_rank(ranks)
        pieces.extend(u.to_bytes(w, "little"))
    return bytes(pieces)


def unpack(blob, n, mode="pair20"):
    """Return increasing tuples. Histogram modes sort tokens by rank per block."""
    if type(blob) is not bytes or len(blob) != payload_bytes(n, mode):
        raise ValueError("wrong payload type or size")
    out = []
    pos = 0
    for _, k, size, w in _blocks(mode, n):
        u = int.from_bytes(blob[pos:pos + w], "little")
        pos += w
        if u >= size:
            raise ValueError("unused block index or nonzero padding")
        if mode in ("pair20", "sequence"):
            base = (1 << 20) if mode == "pair20" else K
            for _ in range(k):
                u, r = divmod(u, base)
                out.append(unrank(r))
        elif mode in ("ef", "ef128"):
            out.extend(unrank(r) for r in _ef_indices(u, k))
        else:
            out.extend(unrank(r) for r in _multiset_indices(u, k, size))
    return out
