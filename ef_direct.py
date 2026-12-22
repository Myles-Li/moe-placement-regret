"""A checked, standard-library path for repeated queries on fixed layouts."""
from itertools import combinations
from route_codec import K, _ef_indices


def costs(layout):
    """One byte per rank in increasing colex order. Rebuild after layout changes."""
    if (len(layout) != 64 or any(type(d) is not int or d not in range(4) for d in layout)
            or any(layout.count(d) != 16 for d in range(4))):
        raise ValueError("expected a balanced 64-expert assignment")
    masks = [1 << d for d in reversed(layout)]
    return bytes((a|b|c|d).bit_count() for a,b,c,d in combinations(masks,4))[::-1]


def indices(blob):
    if type(blob) is not bytes or len(blob) != 3648:
        raise ValueError("expected one 2048-token ef128 frame")
    for start in range(0,3648,228):
        block = int.from_bytes(blob[start:start+228],"little")
        if block >> 1819:
            raise ValueError("nonzero high padding")
        yield from _ef_indices(block,128)


def score(blob, table):
    """Use a trusted table from costs. No per-token ID recovery."""
    if type(table) is not bytes or len(table) != K:
        raise ValueError("expected a complete score table")
    return sum(map(table.__getitem__,indices(blob)))
