"""Exact F4 checks using packed generator rows and finite incidence. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import product

F = range(4)
# Encode a + bw as a + 2b, with w^2 = w+1.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
def conj(x):
    return M[x][x]

def times(a, u):
    return tuple(M[a][x] for x in u)

def plus(u, v):
    return tuple(a ^ b for a,b in zip(u,v))

def points(d):
    for i in range(d):
        for tail in product(F, repeat=d-1-i):
            yield (0,)*i + (1,) + tail

def norm(u):
    return times(conj(next(x for x in u if x)), u)

def short():
    # Enumerate the full codebooks. Infinity is last.
    def word(t, u):
        a,b,c,d = u
        return tuple((c ^ M[s][a], d ^ M[conj(s) if t else s][b])
                     for s in range(3)) + ((a,b),)
    codes = [{word(t,u) for u in product(F,repeat=4)} for t in (0,1)]
    assert {tuple((x,conj(y)) for x,y in w) for w in codes[0]} == codes[1]
    pts = list(points(4))
    lines = set()
    for i,x in enumerate(pts):
        for y in pts[:i]:
            lines.add(frozenset([y]+[norm(plus(x,times(a,y))) for a in F]))
    assert len(lines) == 357
    totals = []
    for t,C in enumerate(codes):
        assert len(C) == 256
        assert min(4-w.count((0,0)) for w in C if any(x!=(0,0) for x in w)) == 3
        kernels = [{x for x in pts if word(t,x)[j]==(0,0)} for j in range(4)]
        assert all(K in lines for K in kernels)
        totals.append(sum(all(L & K for K in kernels) for L in lines))
    assert totals == [5,2]
    print("n=4  d=3  words=256  common transversals", *totals)

Z = (0,0)
def S(v, j):
    x,y = v
    for _ in range(j % 5):
        x,y = y, x ^ M[2][y]
    return x,y

def columns():
    for a in points(8):
        for j in (1,2,3):
            if a[:2] != a[2*j:2*j+2]:
                # S is symmetric.
                yield a, S(a[:2],j) + a[2:]
        copies = 2 if a[:2] != Z else 16*sum(
            a[2*j:2*j+2] == Z for j in (1,2,3))
        for _ in range(copies):
            yield a,a

def rows():
    # Two bit planes for each multiple of each generator row.
    planes = [[bytearray() for _ in range(2)] for _ in range(16)]
    n = 0
    for a,b in columns():
        if n%8==0:
            for lo,hi in planes:
                lo.append(0)
                hi.append(0)
        bit = 1 << (n%8)
        for (lo,hi),c in zip(planes,a+b):
            if c&1:
                lo[-1] |= bit
            if c&2:
                hi[-1] |= bit
        n += 1
    R = []
    for lo,hi in planes:
        x,y = int.from_bytes(lo,'little'), int.from_bytes(hi,'little')
        R.append(((0,0),(x,y),(y,x^y),(x^y,x)))
    return n,R

def minima(R):
    dist = Counter()
    supports = defaultdict(list)
    best = 10**9
    for u in points(8):
        x,y = 0,0
        for row,a in zip(R,u):
            l,h = row[a]
            x ^= l
            y ^= h
        mask = x | y
        wt = mask.bit_count()
        dist[wt] += 1
        if wt < best:
            best = wt
            supports.clear()
        if wt == best:
            supports[mask].append(u)
    print("pure projective weights", sorted(dist.items()))
    assert sum(dist.values()) == 21845
    return best,supports

def block(j, u):
    return (0,)*(2*j) + u + (0,)*(6-2*j)

def total(u, second):
    v = u[:2]
    for i in (1,2,3):
        x = u[2*i:2*i+2]
        v = plus(v, S(x,-i) if second else x)
    return v

def long():
    n,R = rows()
    d,A = minima(R[:8])
    e,B = minima(R[8:])
    assert (n,d,e) == (106480,78848,78848)
    # Every mixed support is a union. Equality with d needs two equal
    # minimum supports. Test them using every bit, without hashes as keys.
    shared = [(x,y) for mask in A.keys() & B.keys() for x in A[mask] for y in B[mask]]
    assert len(shared) == 15
    assert set(shared) == {(block(i,v),block(i,v)) for i in (1,2,3) for v in points(2)}
    # Verify the full minimum pattern on both sides directly.
    for second,table in enumerate((A,B)):
        pure = {v for vs in table.values() for v in vs}
        assert len(pure) == 230
        assert pure == {u for u in points(8) if total(u,second) != Z and
                        sum(u[i:i+2] != Z for i in (2,4,6)) <= 1}
    # Normalize the first anchor to I. On every other block the 16
    # values are forced by all anchor-plus-block tests, since the
    # anchor is bijective. Try *all* second anchor basis images.
    print(f"n={n}  d={d}  shared projective pairs={len(shared)}")
    for twist in (False,True):
        count = 0
        for a,b in product(product(F,repeat=2),repeat=2):
            def g(u):
                c,f = u
                if twist:
                    c,f = conj(c),conj(f)
                return plus(times(c,a),times(f,b))
            if len({g(u) for u in product(F,repeat=2)}) != 16:
                continue
            if all(total(x,False) != g(total(times(t,y),True))
                   for x,y in shared for t in (1,2,3)):
                count += 1
        print("twisted" if twist else "original", "normalized extensions", count)
        assert count == (0 if twist else 6)

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    short()
    long()
