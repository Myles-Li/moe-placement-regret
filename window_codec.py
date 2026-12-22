"""Ordered 2048-token frames. Random access needs only a public mode and block number.

The payload excludes frame metadata, authentication and any I/O alignment.
The four IDs inside one token remain unordered. See Appendix K.
"""
from typing import NamedTuple
from route_codec import K, rank, unrank

A = K ** 128
WIDTH = (A - 1).bit_length()
SIZES = {"tight128": 4936, "joint128": 4935}
OVERLAP = (0, 3, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 3, 0)


class Plan(NamedTuple):
    offset: int
    core: int
    left: int
    right: int
    radix: int  # divider of the previous shared word


def _plan():
    offset, left, prev = 0, 1, 1
    for a, b in zip(OVERLAP, OVERLAP[1:]):
        core = 310 - a - b
        right = 1 + (A - 1) // (left * 256 ** core)
        yield Plan(offset, core, left, right, prev)
        prev, left = right, (256 ** b) // right
        offset += 310 - b
    if left != 1 or prev != 1 or offset != SIZES["joint128"]:
        raise RuntimeError("bad window plan")


PLAN = tuple(_plan())


def window(mode, i):
    """Return offset and length for one read relative to the frame start."""
    if type(i) is not int or not 0 <= i < 16 or mode not in ("tight128", "joint128"):
        raise ValueError("expected a valid mode and block number 0 through 15")
    if mode == "tight128":
        return WIDTH * i // 8, 309
    return PLAN[i].offset, 310


def _number(block):
    u = 0
    for row in reversed(block):
        u = u * K + rank(row)
    return u


def encode(rows, mode):
    window(mode, 0)
    if len(rows) != 2048:
        raise ValueError("expected exactly 16 full blocks of 128 rows")
    nums = [_number(rows[i:i+128]) for i in range(0, 2048, 128)]
    if mode == "tight128":
        return sum(x << (i * WIDTH) for i, x in enumerate(nums)).to_bytes(4936, "little")
    buf = bytearray()
    right = 0
    for i, (p, x) in enumerate(zip(PLAN, nums)):
        hi, core = divmod(x, 256 ** p.core)
        new_right, left = divmod(hi, p.left)
        buf.extend((right + p.radix * left).to_bytes(OVERLAP[i], "little"))
        buf.extend(core.to_bytes(p.core, "little"))
        right = new_right
    return bytes(buf)


def read_window(buf, mode, i):
    """Decode just the requested byte range. No reads outside buf."""
    _, size = window(mode, i)
    if type(buf) is not bytes or len(buf) != size:
        raise ValueError("wrong window size or type")
    if mode == "tight128":
        x = (int.from_bytes(buf, "little") >> (WIDTH * i % 8)) & ((1 << WIDTH) - 1)
    else:
        p = PLAN[i]
        a = OVERLAP[i]
        end = a + p.core
        left = int.from_bytes(buf[:a], "little") // p.radix
        core = int.from_bytes(buf[a:end], "little")
        carry, right = divmod(int.from_bytes(buf[end:], "little"), p.right)
        if left >= p.left or carry >= (PLAN[i+1].left if i < 15 else 1):
            raise ValueError("unused shared word")
        x = core + 256 ** p.core * (left + p.left * right)
    if x >= A:
        raise ValueError("unused ordered block index")
    out = []
    for _ in range(128):
        x, r = divmod(x, K)
        out.append(unrank(r))
    return out


def read_block(blob, mode, i):
    offset, size = window(mode, i)
    if type(blob) is not bytes or len(blob) != SIZES[mode]:
        raise ValueError("wrong frame size or type")
    return read_window(blob[offset:offset + size], mode, i)


def decode(blob, mode):
    return [row for i in range(16) for row in read_block(blob, mode, i)]
