"""No external inputs. Independent arithmetic and adversarial windows."""
import math
import random
from route_codec import K, pack, unpack, unrank
from window_codec import A, WIDTH, SIZES, PLAN, OVERLAP, window, encode, decode, read_block, read_window


def check(ok):
    if not ok:
        raise ValueError("failed test")


def rejects(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("accepted invalid input")


def number(rows):
    return sum(sum(math.comb(e, j) for j, e in enumerate(sorted(row), 1)) * K**i
               for i, row in enumerate(rows))


def independent(buf, rows, mode):
    # Compare the actual bytes to an independently assembled frame.
    u = [number(rows[j:j+128]) for j in range(0, len(rows), 128)]
    if mode == "tight128":
        check(int.from_bytes(buf, "little") == sum(x << (2468*i) for i, x in enumerate(u)))
        return
    R = [2873,126,1437,64,719,32,360,16,180,8,90,4,45,2,5746,1]
    L = [1,5839,2,45,4,91,8,182,16,364,32,728,64,1456,128,2919]
    check([p.right for p in PLAN] == R and [p.left for p in PLAN] == L)
    # Reverse scan of the byte stream, including both endpoint conditions.
    end = len(buf)
    right = 0
    for i in reversed(range(16)):
        a, b = OVERLAP[i:i+2]
        prev = R[i-1] if i else 1
        start = end - (310-b)
        check(window(mode, i) == (start, 310))
        left, right0 = divmod(int.from_bytes(buf[start:start+a], "little"), prev)
        core = int.from_bytes(buf[start+a:end], "little")
        base = 256**(end-start-a)
        check(prev*L[i] <= 256**a and base*L[i]*R[i] >= A)
        check(left < L[i] and core + base*(left+right*L[i]) == u[i])
        end, right = start, right0
    check(end == right == 0)


def main():
    rng = random.Random(2436)
    check((WIDTH, K) == (2468,635376))
    check(256**4934 < A**16 <= 256**4935)
    check(all(256**(n-1) < A**i <= 256**n for i,n in [(1,309),(2,617),(3,926)]))
    for i in range(1,16):
        width = lambda j: ((A**j-1).bit_length()+7)//8
        check(width(i)+width(16-i)==4936)
    # Rediscover one schedule by searching over widths 0..3. For equal
    # current width and total overlap, prefer the smallest preceding radix.
    states = {(0,0):(1,[0])}
    for i in range(16):
        nxt = {}
        for (a,total),(prev,path) in states.items():
            for b in range(0 if i==15 else 3,-1,-1):
                unit = 256**(310-a-b) * (256**a//prev)
                right = -(-A//unit)
                key = b,total+b
                if right<=256**b and (key not in nxt or right<nxt[key][0]):
                    nxt[key] = right,path+[b]
        states = nxt
    check(max(states)==(0,25))
    check(tuple(states[0,25][1])==OVERLAP)
    lo, hi = unrank(0), unrank(K-1)
    random_frame = [rng.sample(range(64), 4) for _ in range(2048)]
    for mode in SIZES:
        for rows in ([lo]*2048, [hi]*2048, [lo,hi]*1024, [hi]*128+[lo]*1920, random_frame):
            buf = encode(rows, mode)
            check(len(buf) == SIZES[mode])
            target = list(map(lambda x: tuple(sorted(x)), rows))
            check(target == decode(buf,mode))
            independent(buf,rows,mode)
            for i in rng.sample(range(16), 16):
                start,n = window(mode,i)
                part = buf[start:start+n]
                check(n == len(part))
                check(read_window(part,mode,i) == target[128*i:128*(i+1)])
                rejects(read_window, part[1:],mode,i)
                if mode == "tight128":
                    for digit in range(16):
                        alt = bytearray(part)
                        if i%2:
                            alt[0] = (alt[0] & 240) | digit
                        else:
                            alt[-1] = (alt[-1] & 15) | (digit << 4)
                        check(read_window(bytes(alt),mode,i) == target[128*i:128*(i+1)])
                else:
                    p = PLAN[i]
                    a = OVERLAP[i]
                    # Force the first out-of-range block number A.
                    high, core = divmod(A,256**p.core)
                    right,left = divmod(high,p.left)
                    bad = ((p.radix*left).to_bytes(a,"little") + core.to_bytes(p.core,"little")
                           + right.to_bytes(OVERLAP[i+1],"little"))
                    rejects(read_window,bad,mode,i)
                    if i and p.radix*p.left < 256**a:
                        bad = (p.radix*p.left).to_bytes(a,"little") + part[a:]
                        rejects(read_window,bad,mode,i)
                        prev = PLAN[i-1]
                        bad = buf[prev.offset:start] + bad[:a]
                        rejects(read_window,bad,mode,i-1)
        for bad in (-1,16,False,0.0):
            rejects(window,mode,bad)
        rejects(read_block,buf+b"x",mode,0)
        rejects(decode,buf[:-1],mode)
        rejects(decode,bytes([255])*len(buf),mode)
        for size in [0,127,128,2047,2049]:
            rejects(encode,[lo]*size,mode)
        for row in ([1,1,3,4],[1,2,3,64],[0,1,2],[True,2,3,4]):
            rejects(encode,[lo]*2047+[row],mode)
    rejects(window,"other",0)
    for i in (0,1):
        rejects(read_window,(A << (4*i)).to_bytes(309,"little"),"tight128",i)
    # A legal edit can go undetected. A shared word can change both neighbors.
    blank = bytearray(4935)
    blank[307:310] = (PLAN[0].right+1).to_bytes(3,"little")
    altered = decode(bytes(blank),"joint128")
    check(altered[:128] != [lo]*128 and altered[128:256] != [lo]*128)
    check(encode(altered,"joint128") == bytes(blank))
    # Sorting erases a within-block permutation, including a prefix decision.
    x = [lo,(0,16,32,48)]+[lo]*2046
    y = [x[1],x[0]]+x[2:]
    check(pack(x,"ef128") == pack(y,"ef128"))
    check(unpack(pack(x,"ef128"),2048,"ef128") != y)
    check(len({i//16 for i in x[0]}) == 1 and len({i//16 for i in y[0]}) == 4)
    for m in SIZES:
        check(encode(x,m) != encode(y,m))
    print("Ordered windows, exact capacities, invalid inputs and negative controls OK")


if __name__ == "__main__":
    main()
