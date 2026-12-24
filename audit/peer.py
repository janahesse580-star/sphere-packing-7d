"""Independent pair verifier, entire continuous domain.
Rational Bernstein subdivision, Arb certified analytic volumes and first derivatives.
No upstream verifier routines or subdivision records are imported."""

from pathlib import Path
from flint import fmpq as F, fmpq_poly as Poly
from math import comb, lcm
import json, itertools, hashlib, collections

if not __debug__:
    raise RuntimeError
root = Path(__file__).resolve().parent
d = json.loads((root.parent / "cert/coeff.json").read_bytes())
fees = list(map(F, json.loads((root.parent / "cert/coeff.json").read_bytes())["price"]))
bump = F(json.loads((root.parent / "cert/coeff.json").read_bytes())["bump"])
assert bump >= 0
assert len(fees) == 3 and all(x >= 0 for x in fees)
A = [[[F(v) for v in r] for r in z] for z in d["A"]]
B = [[[[F(v) for v in r] for r in z] for z in fam] for fam in d["B"]]
assert len(A) == 15 and list(map(len, B)) == [11, 11, 7]
x = Poly([0, 1])


def orth(k, t, n):
    P = [Poly([1]), t]
    for i in range(1, k):
        P.append(((2 * i + n - 2) * t * P[-1] - i * P[-2]) / (i + n - 2))
    return P


L = orth(10, x, 3)
G = orth(14, x, 7)
assert all(q(1) == 1 for q in L + G)


def h(B):
    p = Poly([])
    for k, M in enumerate(B):
        for i, r in enumerate(M):
            for j, c in enumerate(r):
                # f(1,u,u): only the (u,u,1) sector survives for k>0.
                p += c * L[i] * L[j] * (1 - x * x) ** k
                if k == 0:
                    p += 2 * c * L[i]
    return p / 3


hs = list(map(h, B))


def bern(p, n, l, u):
    assert p.degree() <= n
    q = p(l + x * (u - l))
    return [sum(q[j] * comb(i, j) / comb(n, j) for j in range(i + 1)) for i in range(n + 1)]


def matrix(n):
    return [bern(L[i], n, -1, 1) for i in range(n + 1)]


r = [4, 4, 3, 3]
off = [0, 4, 8, 11]
bounds = [F(2), F(2005000, 10**6), F(107, 50), F(2355000, 10**6), F(2546000, 10**6)]
R2 = F(1620000, 10**6)
squares = [v * v for v in bounds]


def alpha(a, b):
    return (a * a + b * b - lower) / (2 * a * b)


def beta(a, b):
    return (a * a + b * b - upper) / (2 * a * b) if upper else F(-1)


def radial(s, i):
    p, q = bounds[s : s + 2]
    n = r[s] - 1
    vals = [p] * (n - i) + [q] * i
    return sum(vals) / n, sum(a * b for a, b in itertools.combinations(vals, 2)) / comb(n, 2)


def coefficients(s, t, lo, hi):
    U, V = matrix(r[s] - 1), matrix(r[t] - 1)
    cross = sum(hs[t:], Poly([]))
    if lo >= F(1, 2):
        cross += sum(F(n) * x for n, x in zip([142, 218, 412][t:], fees[t:])) * Poly(
            [F(-1, 2), F(1)]
        )
    else:
        assert hi <= F(1, 2)
    if t == 0:
        l = F(-1, 25)
        r0 = F(1, 20)
        if hi > l and lo < r0:
            assert l <= lo < hi <= r0
            cross += 142 * bump * (x - l) * (r0 - x)
        h = 500 * (x - l) * (r0 - x) if hi > l and lo < r0 else Poly([])
        v = [
            Poly([1]),
            x,
            (3 * x * x - 1) / 2,
            h,
            h * (20 * x - F(1, 10)),
            100 * (F(1, 100) - (x + F(1, 2)) ** 2)
            if lo >= -F(3, 5) and hi <= -F(2, 5)
            else Poly([]),
            400 * (F(1, 400) - (x + F(1, 20)) ** 2) if lo >= -F(1, 10) and hi <= 0 else Poly([]),
        ]
        Z = json.loads((root.parent / "cert/coeff.json").read_bytes())["spot"]
        for k, M in enumerate(Z):
            w = v + ([Poly([1])] if k == 0 else [])
            poly = sum(p * q * F(M[i][j]) for i, p in enumerate(w) for j, q in enumerate(w))
            if k == 0:
                poly -= F(M[7][7])
            cross += poly * (1 - x * x) ** k / 3
    tensor = []
    for i in range(r[s]):
        for j in range(r[t]):
            d, d2 = radial(s, i)
            e, e2 = radial(t, j)
            q = cross + Poly([slope * (d2 + e2) - offset, -4 * slope * d * e])
            for a, M in enumerate(A):
                q += G[a] * sum(
                    U[i0][i] * V[j0][j] * M[off[s] + i0][off[t] + j0]
                    for i0 in range(r[s])
                    for j0 in range(r[t])
                )
            tensor.append(bern(q, 20, lo, hi))
    den = lcm(*(int(z.q) for row in tensor for z in row))
    return tuple(tuple(int(c.p) * (den // int(c.q)) for c in row) for row in tensor), den


def halves(row):
    n = len(row) - 1
    a, b = [], []
    while len(row):
        power = len(row) - 1
        a.append(row[0] << power)
        b.append(row[-1] << power)
        row = [z + w for z, w in zip(row, row[1:])]
    return a, b[::-1]


def cut(T, n, m, axis):
    if axis == 2:
        ans = [halves(row) for row in T]
        return tuple(zip(*ans))
    s, k = (m, n) if axis == 0 else (1, m)
    a = [[None] * 21 for _ in T]
    b = [[None] * 21 for _ in T]
    for j in range(m if axis == 0 else n):
        start = j if axis == 0 else j * m
        indices = range(start, start + k * s, s)
        for u in range(21):
            l, h = halves([T[i][u] for i in indices])
            for i, L0, H0 in zip(indices, l, h):
                a[i][u] = L0
                b[i][u] = H0
    return a, b


from flint import arb, ctx

ctx.prec = 152
p2 = arb(F(1620000, 10**6))
R = p2.sqrt()
om = 8 * arb.pi() ** 2 / 15
scale_bits = 92
sc = 1 << scale_bits


def polytrig(a2, y):
    # K_{2j}=a^{2j} integral_0^phi sin(x)^{2j} dx; cos(phi)=y/a
    v = a2 - y * y
    assert v > 0 and y > 0
    t = v.sqrt()
    M0 = (t / y).atan()
    b = t * y
    M2 = (a2 * M0 - b) / 2
    M4 = (3 * a2 * M2 - b * v) / 4
    M6 = (5 * a2 * M4 - b * v * v) / 6
    return M0, M2, M4, M6, t


def arc(h, k, u, s):
    y = (k - u * h) / s
    M0, M2, M4, M6, t = polytrig(p2 - h * h, y)
    return R**7 * (h * t / (R * y)).atan() - h * (p2**3 * M0 + p2**2 * M2 + p2 * M4 + M6)


def lens(h, k, u):
    s = (1 - u * u).sqrt()
    return (arc(h, k, u, s) + arc(k, h, u, s)) * om / 7


def down(v):
    return int((v * sc).lower().floor().unique_fmpz())


def slopes(hlo, hhi, klo, khi, lo, hi, s0, s1):
    # - dV/dd_i = omega_5/2 times a section. Monotone in a^2 and -y.
    # u>=1/4 and u h_j < h_i in each box.
    ylo = (klo - hi * hhi) / s1
    yhi = (khi - lo * hlo) / s0
    A = p2 - hhi * hhi
    B = p2 - hlo * hlo
    lower = arb(0)
    if A - yhi * yhi > 0:
        lower = om * polytrig(A, yhi)[3] / 2
    upper = om * polytrig(B, ylo)[3] / 2
    return -upper, -lower


def dslope(h, k, u, s):
    w = p2 - h * h - ((k - u * h) / s) ** 2
    assert w > 0
    return om * w**3 * w.sqrt() / (7 * s)


def lagrange(limits, N, M, upper):
    # The squared gap between the two centers minus the interval's lower limit is nonnegative.
    # upper[i,j,k] is an integer dominating the target polynomial minus
    # the lens in the same scale and Bernstein coordinates as T.
    a, b, c, e, p, q = limits
    if q <= alpha(a, c):
        return False

    def mat(l, h, n):
        return [
            (
                l + (h - l) * i / n,
                l * l + 2 * l * (h - l) * i / n + (h - l) ** 2 * (i * (i - 1)) / (n * (n - 1)),
            )
            for i in range(n + 1)
        ]

    D = mat(a, b, N - 1)
    E = mat(c, e, M - 1)
    rows = []
    for h, H in D:
        for k, K in E:
            X = H + K - lower - 2 * h * k * p
            Y = (p - q) * h * k / 10
            rows.append((X, Y))
    # A small number of rational operations suffices for all columns.
    scale = lcm(*(int(t.q) for row in rows for t in row))
    Z = [(int(x * scale), int(y * scale)) for x, y in rows]
    X, Y = 0, 1
    for row, (g, v) in zip(upper, Z):
        for i, m in enumerate(row):
            if m <= 0:
                continue
            h = g + v * i
            if h >= 0:
                return False
            if X * (-h) < Y * m:
                X, Y = m, -h
    for row, (g, v) in zip(upper, Z):
        a, b = X * g, X * v
        if any(Y * m + a + b * i > 0 for i, m in enumerate(row)):
            return False
    return True


def lens_closes(limits, T, N, M, den):
    a, b, c, e, p, q = map(arb, limits)
    l, h = a / 2, b / 2
    i, j = c / 2, e / 2
    assert p > 0 and q < 1 and q * h < i and q * j < l
    s0, s1 = (1 - p * p).sqrt(), (1 - q * q).sqrt()
    corner = down(lens(h, j, p))
    if max(max(r) for r in T) <= ((corner * den) >> scale_bits):
        return "corner"
    center = down(lens((l + h) / 2, (i + j) / 2, (p + q) / 2))

    def contrib(size, degree, low, high):
        down_pos = down(low * size / (2 * degree))
        down_neg = down(-high * size / (2 * degree))
        return [
            ((max(0, 2 * z - degree) * down_pos + max(0, degree - 2 * z) * down_neg) * den)
            >> scale_bits
            for z in range(degree + 1)
        ]

    U = contrib(b - a, N - 1, *slopes(l, h, i, j, p, q, s0, s1))
    V = contrib(e - c, M - 1, *slopes(i, j, l, h, p, q, s0, s1))
    W = contrib(q - p, 20, dslope(h, j, p, s0), dslope(l, i, q, s1))
    center = (center * den) >> scale_bits
    bound = []
    for n, row in enumerate(T):
        r, s = divmod(n, M)
        v = center + U[r] + V[s]
        bound.append([k - v - t for k, t in zip(row, W)])
    if max(max(row) for row in bound) <= 0:
        return "gradient"
    if lagrange(limits, N, M, bound):
        return "legality"
    return False


def verify(s, t, k, coeff):
    assert bounds[1] <= F(401, 200) and bounds[2] <= F(107, 50) and bounds[3] <= F(471, 200)
    return [s, t, k, sum(part(s, t, k, coeff, i) for i in range(8 if t == 0 else 2))]


def part(s, t, k, coeff, positive):
    global lower, upper, offset, slope
    lower = squares[k]
    upper = squares[k + 1] if k < 4 else None
    offset, slope = coeff
    # Outermost radial ranges are enlarged to the rational basis anchor.
    a, b = bounds[s : s + 2]
    c, e = bounds[t : t + 2]
    lo, hi = beta(a, c), alpha(b, e)
    assert a * a + lower > e * e and c * c + lower > b * b and -1 <= lo < hi
    assert 0 < hi < 1 and (hi * b < 2 and hi * e < 2)
    E = (
        [F(-1)]
        + ([-F(3, 5), -F(2, 5), -F(1, 10), F(-1, 25), F(0), F(1, 20)] if t == 0 else [])
        + [F(1, 2), F(1)]
    )
    lo = max(lo, E[positive])
    hi = min(hi, E[positive + 1])
    if hi <= lo:
        return 0
    M, den = coefficients(s, t, lo, hi)
    step = [r[s] - 1, r[t] - 1, 20]
    stats = collections.Counter()
    seen = 0
    queue = [([a, b, c, e, lo, hi], M, 0, 0)]
    digest = hashlib.sha256()
    while queue:
        limits, T, power, depth = queue.pop()
        a, b, c, e, lo, hi = limits
        seen += 1
        if lo > alpha(b, e) or hi < beta(a, c):
            stats["illegal"] += 1
            digest.update(b"I")
            continue
        high = max(max(row) for row in T)
        if high * 10**15 < -(den << power):
            stats["polynomial"] += 1
            digest.update(b"P")
            continue
        if lo > -1 and b * b + e * e - 2 * lo * b * e < 4 * (1 - lo * lo) * R2:
            close = lens_closes(limits, T, r[s], r[t], den << power)
            if close:
                stats[close] += 1
                digest.update(close.encode())
                continue
        elif hi > alpha(a, c) and lagrange(limits, r[s], r[t], T):
            stats["tangent"] += 1
            digest.update(b"T")
            continue
        if seen % 25000 == 0:
            print(s, t, seen, depth, dict(stats), flush=True)
        if depth >= 90 or seen > 2000000:
            raise ValueError((s, t, seen, limits, high / (den << power)))
        width = [(b - a) * 2, (e - c) * 2, hi - lo]
        axis = max(range(3), key=width.__getitem__)
        stats["split" + str(axis)] += 1
        digest.update(bytes([axis]))
        i = axis * 2
        mid = (limits[i] + limits[i + 1]) / 2
        L, H = cut(T, r[s], r[t], axis)
        for child, idx in ((H, i), (L, i + 1)):
            ls = limits.copy()
            ls[idx] = mid
            queue.append((ls, child, power + step[axis], depth + 1))
    assert (
        seen
        == 2
        * (
            stats["illegal"]
            + stats["corner"]
            + stats["gradient"]
            + stats["tangent"]
            + stats["legality"]
            + stats["polynomial"]
        )
        - 1
    )
    row = [s, t, k, seen, dict(stats), digest.hexdigest()]
    print(row, flush=True)
    return seen
