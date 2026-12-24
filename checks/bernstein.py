"""Tensor Bernstein transforms, positive kernels, and 160-bit interval arithmetic.
All arguments are rational. This module is used by checks/kernel.py.
"""

from fractions import Fraction as Q
from pathlib import Path
from itertools import product, permutations
from math import comb, isqrt, lcm
from functools import lru_cache
from collections import Counter
import hashlib

if not __debug__:
    raise RuntimeError("assertions required")
base = Path(__file__).resolve().parent
R2 = Q(81, 50)


def pd(M, n):
    # Direct Schur elimination, with exact fractions.
    X = [[Q(a) for a in row] for row in M]
    assert len(X) == n and all(len(y) == n for y in X)
    assert X == [list(y) for y in zip(*X)]
    U = X
    while U:
        z = U[0][0]
        assert z > 0
        U = [[a - r[0] * b / z for a, b in zip(r[1:], U[0][1:])] for r in U[1:]]
    return X


A = [None] * 15


# Sparse polynomials in three variables. Zero coefficients are optional.
def plus(*parts):
    ans = {}
    for scale, P in parts:
        for t, c in P.items():
            ans[t] = ans.get(t, 0) + scale * c
    return {t: x for t, x in ans.items() if x}


def mul(P, H):
    ans = {}
    for (i, j, k), v in P.items():
        for (a, b, c), w in H.items():
            t = (i + a, j + b, k + c)
            ans[t] = ans.get(t, 0) + v * w
    return {t: x for t, x in ans.items() if x}


one = {(0, 0, 0): Q(1)}
X = {(1, 0, 0): Q(1)}
Y = {(0, 1, 0): Q(1)}
Z = {(0, 0, 1): Q(1)}


def harmonics(n, t, w, N):
    f = [one, t]
    for j in range(1, N):
        f.append(
            plus((Q(2 * j + n - 2, j + n - 2), mul(t, f[-1])), (-Q(j, j + n - 2), mul(w, f[-2])))
        )
    return f


LX = harmonics(3, X, one, 10)
LY = harmonics(3, Y, one, 10)
G7 = harmonics(7, Z, one, 14)
G6 = harmonics(
    6,
    plus((1, Z), (-1, mul(X, Y))),
    mul(plus((1, one), (-1, mul(X, X))), plus((1, one), (-1, mul(Y, Y)))),
    10,
)
DET = {(0, 0, 0): 1, (1, 1, 1): 2, (2, 0, 0): -1, (0, 2, 0): -1, (0, 0, 2): -1}


def block(m, i0=0, j0=0, n=None, k=None):
    n = n or len(m)
    k = k or len(m)
    return plus(*[(m[i0 + i][j0 + j], mul(LX[i], LY[j])) for i in range(n) for j in range(k)])


def triple(fam):
    H = plus(*[(1, mul(block(m), G6[i])) for i, m in enumerate(fam)])
    # Each monomial contributes all six permutations, with multiplicity.
    out = {}
    for tag, v in H.items():
        for t in permutations(tag):
            out[t] = out.get(t, 0) + v / 6
    for tag, v in out.items():
        assert max(tag) < len(fam) and all(out[t] == v for t in permutations(tag))
    return out


F = ()
off = (0, 4, 8, 11, 14)


def pair(s, t):
    # X and Y are the radial Legendre coordinates, Z is the cosine.
    n, m = off[s + 1] - off[s], off[t + 1] - off[t]
    out = plus(*[(1, mul(g, block(a, off[s], off[t], n, m))) for g, a in zip(G7, A)])
    # Specialize the full symmetric triple polynomial at (1,u,u).
    for (i, j, k), v in F[t].items():
        p = (0, 0, j + k)
        out[p] = out.get(p, 0) + v
    return out, (n - 1, m - 1, 20)


# Tensor Bernstein net by a direct change of basis on each axis.
@lru_cache(None)
def matrix(l, h, n):
    return tuple(
        tuple(
            sum(
                comb(j, k) * l ** (j - k) * (h - l) ** k * Q(comb(i, k), comb(n, k))
                for k in range(min(i, j) + 1)
            )
            for j in range(n + 1)
        )
        for i in range(n + 1)
    )


def net(P, box, degs):
    H = P
    for (l, r), n in zip(box, degs):
        U = matrix(l, r, n)
        K = {}
        for (i, j, k), a in H.items():
            assert i <= n
            for h in range(n + 1):
                t = (j, k, h)
                K[t] = K.get(t, 0) + U[h][i] * a
        H = K
    v = [H.get(t, Q(0)) for t in product(*(range(n + 1) for n in degs))]
    d = lcm(*(x.denominator for x in v))
    A = [x.numerator * (d // x.denominator) for x in v]
    # Direct polynomial evaluation at corners must agree.
    for i, j, k in product(range(2), repeat=3):
        n, m, h = degs
        a, b, c = box[0][i], box[1][j], box[2][k]
        assert Q(A[(i * n * (m + 1) + j * m) * (h + 1) + k * h], d) == sum(
            v * a**u * b**w * c**z for (u, w, z), v in P.items()
        )
    return A, d


def bisect(A, degs, axis):
    # At level i of the table, entries have scale 2^i.
    # Standardize to scale 2^n including both original endpoints.
    w = [d + 1 for d in degs]
    stride = (w[1] * w[2], w[2], 1)[axis]
    n = degs[axis]
    blocksize = stride * (n + 1)
    L = [0] * len(A)
    H = [0] * len(A)
    for start in range(0, len(A), blocksize):
        for j in range(start, start + stride):
            u = A[j : j + blocksize : stride]
            for i in range(n + 1):
                L[j + i * stride] = u[0] << (n - i)
                H[j + (n - i) * stride] = u[-1] << (n - i)
                u = [p + q for p, q in zip(u, u[1:])]
    return L, H


def dual(A, G):
    # G is nonnegative on the legal set. Find mu>=0 with A_i + mu G_i <= 0.
    assert len(A) == len(G)
    u, v = 0, 1
    for a, g in zip(A, G):
        if a > 0:
            if g >= 0:
                return False
            if a * v > u * (-g):
                u, v = a, -g
    return all(a * v + g * u <= 0 for a, g in zip(A, G))


def cover(label, box, degs, P, G, leaf, initial=None):
    trace = hashlib.sha256()
    p, d = net(P, initial or box, degs)
    g, e = net(G, initial or box, degs)
    assert d > 0 and e > 0
    count = Counter()
    max_depth = 0

    def walk(box, p, g, d, depth):
        nonlocal max_depth
        max_depth = max(depth, max_depth)
        verdict = leaf(box, p, d, g)
        if verdict:
            count[verdict] += 1
            trace.update((verdict + "\n").encode("ascii"))
            return
        assert depth < 80 and count["split"] < 100000, (label, box)
        j = max(range(3), key=lambda i: (box[i][1] - box[i][0]) * (1 if i == 2 else 2))
        trace.update(bytes([j]))
        count["split"] += 1
        l, r = box[j]
        mid = (l + r) / 2
        for sub, v, w in zip(((l, mid), (mid, r)), bisect(p, degs, j), bisect(g, degs, j)):
            child = box.copy()
            child[j] = sub
            walk(child, v, w, d << degs[j], depth + 1)

    walk(box, p, g, d, 0)
    total = sum(count.values())
    assert total == 2 * count["split"] + 1
    print(label, total, "max-depth", max_depth, dict(count), trace.hexdigest(), flush=True)
    return total


# Directed rational intervals [lo,hi]/2^160. We use no host floating point.
S = 1 << 160


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, a, b):
        assert type(a) is type(b) is int and a <= b
        self.lo = a
        self.hi = b

    def __add__(x, y):
        y = iv(y)
        return I(x.lo + y.lo, x.hi + y.hi)

    __radd__ = __add__

    def __neg__(x):
        return I(-x.hi, -x.lo)

    def __sub__(x, y):
        return x + (-iv(y))

    def __rsub__(x, y):
        return iv(y) + (-x)

    def __mul__(x, y):
        y = iv(y)
        p = (x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi)
        return I(min(p) // S, -(-max(p) // S))

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = iv(y)
        assert y.lo > 0
        return x * I(S * S // y.hi, -(-S * S // y.lo))

    def __pow__(x, n):
        assert type(n) is int and n >= 0
        if n == 0:
            return iv(1)
        if n == 1:
            return x
        z = x ** (n // 2)
        z = z * z
        return z * x if n % 2 else z

    def sqrt(x):
        assert x.lo >= 0
        return I(isqrt(x.lo * S), isqrt(x.hi * S) + 1)

    def atan(x):
        assert x.lo >= 0
        # Four half angles. Positive argument, no branch ambiguity.
        for _ in range(4):
            x = x / (1 + (1 + x * x).sqrt())
        assert 0 <= x.lo <= x.hi <= S // 8
        # 24 terms underestimate, 25 overestimate for every x here.
        power = x
        neg = -x * x
        v = iv(0)
        for j in range(24):
            v = v + power / (2 * j + 1)
            power = power * neg
        return I(16 * v.lo, 16 * (v + power / 49).hi)


def iv(x):
    if isinstance(x, I):
        return x
    assert type(x) in (int, Q)
    n = x.numerator * S
    d = x.denominator
    return I(n // d, -(-n // d))


PI = 16 * (iv(1) / 5).atan() - 4 * (iv(1) / 239).atan()
assert iv(Q("3.141592653589793238")).hi < PI.lo <= PI.hi < iv(Q("3.141592653589793239")).lo
assert (PI * PI).hi < iv(Q(987, 100)).lo
R = iv(R2).sqrt()
OMEGA = 8 * PI**2 / 15


def section(a2, y):
    assert y.lo > 0
    w = a2 - y * y
    assert w.lo > 0
    b = w.sqrt()
    K = [(b / y).atan()]
    for n in range(1, 4):
        K.append(((2 * n - 1) * a2 * K[-1] - y * b * w ** (n - 1)) / (2 * n))
    return K, b


def cap_volume(h, k, u):
    si = (1 - u * u).sqrt()
    assert si.lo > 0

    def arc(x, y):
        t = (y - u * x) / si
        K, b = section(iv(R2) - x * x, t)
        return R**7 * (x * b / (R * t)).atan() - x * sum(
            iv(R2) ** (3 - i) * z for i, z in enumerate(K)
        )

    return (arc(h, k) + arc(k, h)) * OMEGA / 7


def derivatives(h, k, u):
    p, q = u
    assert p.lo > 0 and q.hi < S
    si = (1 - p * p).sqrt()
    sj = (1 - q * q).sqrt()
    assert (h[0] - q * k[1]).lo > 0 and (k[0] - q * h[1]).lo > 0

    def dist(x, y):
        amin, amax = iv(R2) - x[1] ** 2, iv(R2) - x[0] ** 2
        l = (y[0] - q * x[1]) / sj
        r = (y[1] - p * x[0]) / si
        W = section(amax, l)[0][3]
        w = section(amin, r)[0][3] if (amin - r * r).lo > 0 else iv(0)
        return I((-OMEGA * W / 2).lo, (-OMEGA * w / 2).hi)

    def angular(x, y, z, c):
        w = iv(R2) - x * x - ((y - x * z) / c) ** 2
        assert w.lo > 0
        return OMEGA * w**3 * w.sqrt() / (7 * c)

    return dist(h, k), dist(k, h), I(angular(h[1], k[1], p, si).lo, angular(h[0], k[0], q, sj).hi)


def pair_leaf(degs, box, A, d, G):
    (a, b), (c, e), (p, q) = box
    if p > alpha(b, e):
        return "illegal"
    high = max(A)
    if high * 10**15 < -d:
        return "polynomial"
    if p == -1 or b * b + e * e - 2 * p * b * e >= 4 * (1 - p * p) * R2:
        if q > alpha(a, c) and dual(A, G):
            return "tangent"
        return False
    h = (iv(a / 2), iv(b / 2))
    k = (iv(c / 2), iv(e / 2))
    u = (iv(p), iv(q))
    corner = cap_volume(h[1], k[1], u[0])
    if high * S <= corner.lo * d:
        return "corner"
    center = cap_volume(*[(x + y) / 2 for x, y in (h, k, u)])
    slopes = derivatives(h, k, u)
    # Each grid displacement multiplies an interval enclosing the whole
    # derivative range. Take the lower endpoint of the affine coefficient.
    grids = []
    for (l, r), n, slope in zip(box, degs, slopes):
        grids.append([(slope * ((r - l) * Q(2 * i - n, 2 * n))).lo for i in range(n + 1)])
    B = [v * S - d * (center.lo + x + y + z) for v, (x, y, z) in zip(A, product(*grids))]
    assert len(B) == len(A)
    if max(B) <= 0:
        return "gradient"
    if q > alpha(a, c) and dual(B, G):
        return "legality"
    return False


def alpha(x, y):
    return (x * x + y * y - 4) / (2 * x * y)
