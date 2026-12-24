"""Continuous, rational-only audit of all (T). Requires python-flint 0.9.0."""

from pathlib import Path
from flint import fmpq_mat
from collections import Counter
import runpy

from itertools import product, permutations
from math import comb
import hashlib
from flint import fmpq as F

_triple = runpy.run_path(str(Path(__file__).with_name("triple.py")))
cert = _triple["cert"]
a = _triple["a"]
b = _triple["b"]
c = _triple["c"]
abc = _triple["abc"]
one = _triple["one"]
orth = _triple["orth"]
deg = _triple["deg"]
shells = _triple["shells"]
det = _triple["det"]
U = _triple["U"]


def net(p, n, intervals):
    # Each index is an exponent at first, then a Bernstein index.
    B = fmpq_mat(
        [
            [F(comb(i, j), comb(n, j)) if i >= j else F(0) for j in range(n + 1)]
            for i in range(n + 1)
        ]
    )
    w = n + 1
    V = p.compose(*[l + (r - l) * x for (l, r), x in zip(intervals, abc)]).to_dict()
    A = fmpq_mat(w, w * w, [V.get(t, 0) for t in product(range(w), repeat=3)])
    for i in range(3):
        A = fmpq_mat(w, w * w, (B * A).transpose().entries())
    Z, den = A.numer_denom()
    row = list(map(int, Z.entries()))
    for i, j, k in product((0, n), repeat=3):
        assert F(row[(i * w + j) * w + k], den) == p(
            *[intervals[t][int(x == n)] for t, x in enumerate((i, j, k))]
        )
    return row, int(den)


def split(A, n, axis):
    w = n + 1
    D = w ** (2 - axis)
    left, right = [0] * len(A), [0] * len(A)
    for h in range(w**axis):
        offset = h * w * D
        for j in range(offset, offset + D):
            x = A[j : j + w * D : D]
            for i in range(n, -1, -1):
                left[j + (n - i) * D] = x[0] << i
                right[j + i * D] = x[-1] << i
                x = [u + v for u, v in zip(x, x[1:])]
    return left, right


def gramtest(A, G):
    # Seek m>=0 making each A_i + m G_i <= 0.
    # A and G have distinct positive common denominators, irrelevant here.
    x, y = 0, 1
    for i, a in enumerate(A):
        if a > 0:
            if G[i] >= 0:
                return False
            if x * (-G[i]) < a * y:
                x, y = a, -G[i]
    return all(a * y + x * g <= 0 for a, g in zip(A, G))


def improved(s, bounds):
    # E = sum cosines - 3/2. Use the direct moments of sum h_i^2.
    u = F(1, 2)
    l = [a - u for a, b in bounds]
    r = [b - u for a, b in bounds]
    pos = [max(x, F(0)) for x in l]
    neg = [max(-x, F(0)) for x in r]
    X = max(
        sum(pos), 2 * max(pos), 2 * min(pos) + [F(0), (F(2005000, 10**6) - 2) / 2, F(7, 100)][s]
    )
    E = sum(r)
    M = F(120000, 10**6) - max((sum(pos) + sum(neg)) / 2, X - E / 2)
    if M <= 0:
        return F(0)
    L = min(F(740000, 10**6), u + sum(max(abs(a), abs(b)) for a, b in zip(l, r)))
    Qt = min(F(6480000, 10**6), 6 + 2 * E)
    Y = max(X - E, sum(neg))
    beta = 1 + 2 * Y / Qt
    v = M - Y**2 / Qt
    if v <= 0:
        return F(0)
    scale = v / beta**2
    z = scale * (1 / Qt - F(1, 3) / L)
    p = scale / L
    # powers of z+p*sum h_i^2
    from math import factorial

    val = F(0)
    for n in range(7):
        c = F((-1) ** n * 60 * factorial(2 * n + 2), factorial(n) * factorial(n + 5))
        moment = F(0)
        for i in range(n + 1):
            for j in range(n - i + 1):
                for k in range(n - i - j + 1):
                    a = n - i - j - k
                    u1 = F(
                        factorial(n), factorial(i) * factorial(j) * factorial(k) * factorial(a)
                    )
                    u2 = F(
                        2 * factorial(2 * i) * factorial(2 * j) * factorial(2 * k),
                        factorial(2 * (i + j + k) + 2),
                    )
                    moment += u1 * u2 * z**a * p ** (n - a)
        val += c * moment
    assert val > 0
    return v**5 / beta**3 * val


def close(bounds, s, m, den, G, A):
    if max(G) < 0:
        return "infeasible"
    h = F(1, 2)
    d = sum(max(F(0), l - h, h - r) for l, r in bounds)
    # The sum of the three radial offsets is at least the sum of the
    # positive parts of u-1/2. Also at least .07 on shell 2.
    rem = F(120000, 10**6) - d / 2
    if s == 2:
        rem = min(rem, F(85000, 10**6), F(50000, 10**6) + sum(r - h for l, r in bounds) / 2)
    if rem <= 0:
        if m <= 0:
            return "zero"
        if gramtest(A, G):
            return "gram"
        return False
    if m >= 0:
        return False
    low = min(det(*t) for t in product(*bounds))
    if low <= 0:
        return False
    if F(m, den) ** 2 * low >= (F(987, 12000) * rem**5) ** 2:
        return "volume"
    if F(m, den) ** 2 * low >= (F(987, 12000) * improved(s, bounds)) ** 2:
        return "series"
    return False


def verify(s):
    fees = [F(v) for v in cert["price"]]
    assert min(fees) >= 0 and len(fees) == 3
    from itertools import combinations_with_replacement

    mid = F(1, 2)
    X = (
        [F(-1)]
        + ([-F(3, 5), -F(2, 5), -F(1, 10), F(-1, 25), F(0), F(1, 20)] if s == 0 else [])
        + [mid, U[s]]
    )
    roots = combinations_with_replacement(range(len(X) - 1), 3)
    return [
        s,
        sum(
            single(s, j, sum(fees[s:]), [(X[i], X[i + 1]) for i in dims])[1]
            for j, dims in enumerate(roots)
        ),
    ]


def single(s, j, fee, bounds):
    n = deg[s]
    mid = F(1, 2)
    u = F(1, 20)
    l = F(-1, 25)
    gamma = F(cert["bump"])
    assert gamma >= 0
    cost = one * 0
    for (a, b), x in zip(bounds, abc):
        if a >= mid:
            cost += fee * (x - mid)
        if s == 0 and a >= l and b <= u:
            cost += gamma * ((u - l) ** 2 / 4 - (x - (u + l) / 2) ** 2)
    t = shells[s] - cost
    if s == 0:
        # Distinct indices, ordered pairs around each anchor.
        profiles = []
        for (a, b), x in zip(bounds, abc):
            y = 20 * x - F(1, 10)
            h = 500 * (F(81, 40000) - (x - F(1, 200)) ** 2) if a >= l and b <= u else 0 * one
            f = (
                100 * (x + F(3, 5)) * (-F(2, 5) - x)
                if a >= -F(3, 5) and b <= -F(2, 5)
                else 0 * one
            )
            p = -400 * x * (x + F(1, 10)) if a >= -F(1, 10) and b <= 0 else 0 * one
            profiles.append([one, x, (3 * x**2 - 1) / 2, h, h * y, f, p])
        for i, j, k in permutations(range(3)):
            x, y, z = abc[i], abc[j], abc[k]
            f, g = profiles[i], profiles[j]
            for M, H in zip(cert["spot"], orth(6, z - x * y, (1 - x * x) * (1 - y * y), 6)):
                t += (
                    H
                    * sum(F(M[a][b]) * v * w for a, v in enumerate(f) for b, w in enumerate(g))
                    / 6
                )
    assert max(t.degrees()) <= n
    A, den = net(t, n, bounds)
    G, _ = net(det, n, bounds)
    stats = Counter()
    dmax = 0
    Q = [(bounds, A, G, 0)]
    seen = 0
    trace = hashlib.sha256()
    while Q:
        b, A, G, depth = Q.pop()
        seen += 1
        dmax = max(dmax, depth)
        if b[0][0] > b[1][1] or b[1][0] > b[2][1]:
            stats["order"] += 1
            trace.update(b"O")
            continue
        m = max(A)
        d = den << (depth * n)
        flag = close(b, s, m, d, G, A)
        if flag:
            stats[flag] += 1
            trace.update(flag.encode())
            continue
        if seen % 1000 == 0:
            print(s, seen, depth, dict(stats), flush=True)
        if depth >= 80 or seen >= 200000:
            raise ValueError((s, seen, b, depth, F(m, d)))
        axis = max(range(3), key=lambda i: (b[i][1] - b[i][0]) * (1 if i == 2 else 2))
        stats["split"] += 1
        trace.update(bytes([axis]))
        l, r = b[axis]
        mid = (l + r) / 2
        for interval, L, H in zip(((l, mid), (mid, r)), split(A, n, axis), split(G, n, axis)):
            box = b.copy()
            box[axis] = interval
            Q.append((box, L, H, depth + 1))
    assert seen == 2 * stats["split"] + 1 and seen == sum(stats.values())
    ans = [1000 * s + j, seen, dmax, dict(stats), trace.hexdigest()]
    print(ans, flush=True)
    return ans
