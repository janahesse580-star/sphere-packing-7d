"""Main proof. Rebuild all one-, two- and three-point tests from coeff.json."""

import hashlib, json
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial, lcm, isqrt

if not __debug__:
    raise RuntimeError("keep assertions enabled")
base = Path(__file__).resolve().parent


def unique(pairs):
    d = dict(pairs)
    assert len(d) == len(pairs)
    return d


def add(*p):
    p = [q if type(q) is list else [q] for q in p]
    w = [Q(0)] * max(map(len, p))
    for u in p:
        for i, x in enumerate(u):
            w[i] += x
    return w


def mul(*p):
    w = [Q(1)]
    for u in p:
        if not isinstance(u, list):
            w = [a * u for a in w]
            continue
        v = [Q(0)] * (len(w) + len(u) - 1)
        for i, a in enumerate(w):
            if a:
                for j, b in enumerate(u):
                    if b:
                        v[i + j] += a * b
        w = v
    return w


def compose(p, x):
    w = [Q(p[-1])]
    for y in reversed(p[:-1]):
        w = add(y, mul(w, x))
    return w


def Bernstein(p, positive=True):
    # complete [0,1]
    n = len(p) - 1
    q = [v / comb(n, j) for j, v in enumerate(p)]
    D = lcm(*(t.denominator for t in q))
    q = [int(t * D) for t in q]
    return subdiv([sum(q[j] * comb(i, j) for j in range(i + 1)) for i in range(n + 1)], positive)


def subdiv(b, positive=True):
    if not positive:
        b = [-v for v in b]
    depth = 0
    leaves = []

    def go(q, k):
        nonlocal depth
        n = len(q) - 1
        if min(q) > 0:
            depth = max(depth, len(k))
            leaves.append(k)
            return
        assert q[0] > 0 and q[-1] > 0 and len(k) < 70, ("sign failure", k)
        l = []
        h = []
        for i in range(n + 1):
            l.append(q[0] << (n - i))
            h.append(q[-1] << (n - i))
            q = [u + v for u, v in zip(q, q[1:])]
        go(l, k + "0")
        go(h[::-1], k + "1")

    go(b, "")
    return leaves


def halfline(p, t0, positive):
    # (1-x)^n p(t0+x/(1-x))
    row = compose(p, [t0, Q(1)])
    n = len(row) - 1
    v = [a / comb(n, j) for j, a in enumerate(row)]
    D = lcm(*(a.denominator for a in v))
    return subdiv([int(a * D) for a in v], positive)


def lagpoly(c, negative):
    # d=7 normalized L_j^(5/2)(2t), coefficient a_i/a_{i-1}=-4(j+1-i)/(i(2i+5)).
    p = [Q(0)] * len(c)
    for j, x in enumerate(c):
        a = x * (-1 if negative and j % 2 else 1)
        p[0] += a
        for i in range(1, j + 1):
            a *= Q(-4 * (j + 1 - i), i * (2 * i + 5))
            p[i] += a
    return p


def solve(A, z):
    M = [list(map(Q, r)) + [b] for r, b in zip(A, z)]
    n = len(M)
    assert n == len(z) and all(len(r) == n + 1 for r in M)
    for i in range(n):
        a = M[i][i]
        assert a > 0
        M[i] = [x / a for x in M[i]]
        for j in range(n):
            if j != i:
                M[j] = [x - M[j][i] * y for x, y in zip(M[j], M[i])]
    y = [r[-1] for r in M]
    assert all(sum(Q(a) * v for a, v in zip(r, y)) == b for r, b in zip(A, z))
    return sum(u * v for u, v in zip(y, z)) / 2


def at(k, n):
    return sum(Q((-1) ** i, (2 * i + 1) * k ** (2 * i + 1)) for i in range(n))


def lowerroot(x):
    d = 10**34
    return Q(isqrt((x.numerator * d * d) // x.denominator), d)


pi = Q("3.141592653589793238")
PI = pi + Q(1, 10**18)
assert pi < 16 * at(5, 20) - 4 * at(239, 9) < 16 * at(5, 21) - 4 * at(239, 8) < PI
q_radius = Q(1620000, 10**6)
r3 = Q(2355000, 10**6)
last = Q(2546000, 10**6)
excess = max(Q(0), q_radius - 1 - 4 / (12 - r3**2))
assert Q(16, 3) < r3**2 <= Q(61, 10) and 4 * q_radius <= last**2 and last <= Q(13, 5)
assert excess <= Q(1, 800) and 32 * last**6 / 5 < 2000
tail_loss = Q(2000 * 1999 * 1998, 12) * excess**5
R2 = q_radius
R = Q(isqrt((R2.numerator * 10**36) // R2.denominator), 10**18)
RR = R + Q(1, 10**18)
assert R * R <= R2 < RR * RR


def inputs(d, z):
    AA = [[sum(Q(A[i][j]) for A in d["As"]) for j in range(14)] for i in range(14)]
    B = [sum(Q(a) for r in L[0] for a in r) / 6 for L in d["Bs"]]
    B = [q + (2 * sum(o[:-1]) + o[-1]) / 6 for q, o in zip(B, d["u"])]
    B[0] += Q(d["spot"][0][7][7]) / 6
    h = [Q(2), Q(401, 200), Q(107, 50), r3, last]
    for i, n in enumerate([4, 4, 3, 3]):
        a, b = h[i : i + 2]
        x = [a, b - a]
        t = mul(Q(2) / (b - a), add(x, -(a + b) / 2))
        J = mul(Q(1, 2), x)
        S = mul(
            PI**3 / 6,
            compose(
                [Q(16, 35) * R2**3 * RR, -(R2**3), 0, R2**2, 0, -Q(3, 5) * R2, 0, Q(1, 7)], J
            ),
        )
        phi = [
            [Q(1)],
            t,
            mul(Q(1, 2), add(mul(3, t, t), -1)),
            mul(Q(1, 2), add(mul(5, t, t, t), mul(-3, t))),
        ][:n]

        o = [0, 4, 8, 11][i]
        D = add(
            S,
            sum(B[i:]),
            *[mul(z[o + j], u) for j, u in enumerate(phi)],
            *[
                mul(AA[o + j][o + k] / 2, u, v)
                for j, u in enumerate(phi)
                for k, v in enumerate(phi)
            ],
        )
        yield i, x, D


def make(a):
    d = {}
    d["spot"] = a["spot"]
    d["As"] = a["A"]
    d["Bs"] = a["B"]
    d["u"] = [list(map(Q, r)) for r in a["adjust"]]
    assert list(map(len, d["u"])) == [12, 12, 8]
    assert len(d["As"]) == 15
    for A in d["As"]:
        assert len(A) == 14 and all(len(r) == 14 for r in A)
        assert all(Q(A[i][j]) == Q(A[j][i]) for i in range(14) for j in range(i))
    return d


def pairs(cert):
    from runpy import run_path
    from itertools import combinations_with_replacement

    m = run_path(str(base / "bernstein.py"), run_name="validation")
    g = m["pair_leaf"].__globals__
    assert g["R2"] == R2
    assert m["cap_volume"].__globals__ is g and m["derivatives"].__globals__ is g
    d = make(cert)
    for j, mat in enumerate(d["As"]):
        m["A"][j] = m["pd"](mat, 14)
    assert m["pair"].__globals__["A"] == m["A"]
    B = [[m["pd"](v, n - i) for i, v in enumerate(f)] for n, f in zip([11, 11, 7], d["Bs"])]
    assert [len(f) for f in B] == [11, 11, 7] and len(d["Bs"]) == 3
    for f, u in zip(B, d["u"]):
        m["pd"]([r + [x] for r, x in zip(f[0], u[:-1])] + [u], len(u))
    print("AUGMENTED_ANCHOR_PASS")
    anchors = d["u"]
    t0, t1, t2 = map(m["triple"], B)
    F = (m["plus"]((1, t0), (1, t1), (1, t2)), m["plus"]((1, t1), (1, t2)), t2, {})
    assert m["off"] == (0, 4, 8, 11, 14)
    m["pair"].__globals__["F"] = F
    from itertools import product

    boxed = run_path(str(base / "series.py"), run_name="center")["boxed"]

    def triSimple(s, box, A, d, G):
        if box[0][0] > box[1][1] or box[1][0] > box[2][1]:
            return "order"
        if max(G) < 0:
            return "infeasible"
        a = max(A)
        t = Q(1, 2)
        H = Q(120000, 10**6) - sum(max(t - r, l - t, Q(0)) for l, r in box) / 2
        if s == 1:
            H = min(H, Q(85000, 10**6), Q(50000, 10**6) + sum(r - t for l, r in box) / 2)
        if H <= 0:
            if a <= 0:
                return "zero"
            if m["dual"](A, G):
                return "gram"
        elif a < 0:
            det_min = min(1 + 2 * x * y * z - x * x - y * y - z * z for x, y, z in product(*box))
            if det_min > 0 and Q(a, d) ** 2 * det_min >= (Q(987, 12000) * H**5) ** 2:
                return "volume"
        return False

    def leaf3(s, box, M, den, G):
        v = triSimple(int(s == 2), box, M, den, G)
        if v:
            return v
        if max(M) >= 0:
            return False
        # Remaining leaf may require perpendicular moment correction.
        low = min(1 + 2 * a * b * c - a * a - b * b - c * c for a, b, c in product(*box))
        if low <= 0:
            return False
        bound = boxed(s, box)
        if Q(max(M), den) ** 2 * low >= (Q(987, 12000) * bound) ** 2:
            return "centered"
        return False

    E = [Q(2), Q(107, 50), r3, last]
    E.insert(1, Q("2.005"))
    price = list(map(Q, cert["price"]))
    assert len(price) == 3 and min(price) >= 0
    assert E[1] <= Q(401, 200) and E[2] <= Q(107, 50) and E[3] <= Q(471, 200)
    print("PRICE", price)
    bump = Q(cert["bump"])
    assert bump >= 0
    left = Q(-1, 25)
    right = Q(1, 20)
    print("BUMP", bump)

    def par(u):
        return m["plus"]((-1, m["mul"](u, u)), (left + right, u), (-left * right, m["one"]))

    # R134: additional PSD kernels on the first layer.
    spot = [m["pd"](f, 7 + (i == 0)) for i, f in enumerate(cert["spot"])]
    assert len(spot) == 7
    print("LOCAL_HARMONICS_PASS")
    plus = m["plus"]
    mul = m["mul"]
    one = m["one"]

    def loc(x, lo, hi):
        on = lo >= left and hi <= right
        h = plus((500, par(x))) if on else {}

        def arch(l, r, t):
            if hi <= l or lo >= r:
                return {}
            assert l <= lo < hi <= r
            return plus((-t, mul(x, x)), (t * (l + r), x), (-t * l * r, one))

        return [
            one,
            x,
            plus((Q(3, 2), mul(x, x)), (-Q(1, 2), one)),
            h,
            plus((20, mul(x, h)), (-Q(1, 10), h)),
            arch(-Q(3, 5), -Q(2, 5), 100),
            arch(-Q(1, 10), 0, 400),
        ]

    def locpart(a, b, c, x, y):
        z = plus((1, c), (-1, mul(a, b)))
        v = mul(plus((1, one), (-1, mul(a, a))), plus((1, one), (-1, mul(b, b))))
        H = m["harmonics"](6, z, v, 6)
        F = []
        for k, M in enumerate(spot):
            W = plus(*[(M[i][j], mul(u, w)) for i, u in enumerate(x) for j, w in enumerate(y)])
            F.append((Q(1, 3), mul(H[k], W)))
        return plus(*F)

    def addlocal(box):
        p = [m["X"], m["Y"], m["Z"]]
        q = [loc(x, l, h) for x, (l, h) in zip(p, box)]
        f = plus(*[(1, locpart(p[i], p[i - 2], p[i - 1], q[i], q[i - 2])) for i in range(3)])
        assert all(max(idx) <= 9 for idx in f)
        return f

    def addpair(z, lo, hi):
        v = loc(z, lo, hi)
        q = locpart(z, z, one, v, v)
        return plus((1, q), *[(2 * spot[0][7][i] / 3, u) for i, u in enumerate(v)])

    # R088: applying the LP polynomial separately at each cutoff.
    for s, n in enumerate([10, 10, 6]):
        mx = 1 - 2 / E[s + 1] ** 2
        cost = sum(price[s:])
        cuts = (
            [Q(-1)]
            + ([-Q(3, 5), -Q(2, 5), -Q(1, 10), left, Q(0), right] if s == 0 else [])
            + [Q(1, 2), mx]
        )
        pieces = list(zip(cuts, cuts[1:]))
        for i, group in enumerate(combinations_with_replacement(pieces, 3)):
            box = list(group)
            v = plus((1, F[s]), (1, addlocal(box))) if s == 0 else F[s]
            for (lo, hi), axis in zip(box, [m["X"], m["Y"], m["Z"]]):
                if lo >= Q(1, 2):
                    v = m["plus"]((1, v), (-cost, axis), (cost / 2, m["one"]))
                if s == 0 and lo >= left and hi <= right:
                    v = m["plus"]((1, v), (-bump, par(axis)))
            m["cover"](
                "U" + str(s) + str(i).zfill(2),
                box,
                (n,) * 3,
                v,
                m["DET"],
                lambda *a: leaf3(s, *a),
            )
    print("JOINT_TRIPLES_PASS")

    print("new positive blocks", len(d["As"]))
    alpha = m["alpha"]
    plus = m["plus"]
    mul = m["mul"]
    one = m["one"]
    X = m["X"]
    Y = m["Y"]
    Z = m["Z"]
    cut = [a * a for a in E]

    def value(i, j, k):
        if k == 4:
            return Q(0), Q(0)
        return tuple(Q(v, 10**14) for v in cert["H"][str(min(i, j)) + str(max(i, j)) + str(k)])

    from itertools import product

    for i, j, k in product(range(4), repeat=3):
        a, b = value(i, j, k)
        c, d = value(j, k, i)
        e, f = value(k, i, j)
        assert a + c + e == 0 and b == d == f
    print("TRANSFER_CANCEL_PASS")
    res = []
    for s, t in combinations_with_replacement(range(4), 2):
        l, r = E[s : s + 2]
        a, b = E[t : t + 2]
        xs = plus(((r + l) / 2, one), ((r - l) / 2, X))
        ys = plus(((a + b) / 2, one), ((b - a) / 2, Y))
        s2 = plus((1, mul(xs, xs)), (1, mul(ys, ys)))
        w = plus((1, s2), (-2, mul(Z, mul(xs, ys))))
        P, degs = m["pair"](s, t)
        leg = [one, Z]
        for k0 in range(1, 10):
            leg.append(plus((Q(2 * k0 + 1, k0 + 1), mul(Z, leg[-1])), (Q(-k0, k0 + 1), leg[-2])))
        P = plus(
            (1, P), *[(2 * u / 3, p0) for block in anchors[t:] for u, p0 in zip(block[:-1], leg)]
        )
        degs = tuple(max(2, n) for n in degs)
        # W is the squared length opposite the distinguished center.
        for k in range(5):
            L = cut[k]

            def low(x, y):
                return (x * x + y * y - L) / (2 * x * y)

            def high(x, y):
                return (x * x + y * y - cut[k + 1]) / (2 * x * y) if k < 4 else Q(-1)

            p, q = high(l, a), low(r, b)
            assert 0 < q < 1 and (r * q < 2 and b * q < 2) and -1 <= p < q
            assert l * l + L > b * b and a * a + L > r * r
            c, h = value(s, t, k)
            V = plus((1, P), (-c, one), (-h, s2), (2 * h, w))
            assert all(all(i <= j for i, j in zip(powers, degs)) for powers in V)
            gap = plus((1, w), (-L, one))

            def leaf(box, M, d, G):
                (x, u), (y, v), (z, f) = box
                if f < high(x, y):
                    return "outside"
                return m["pair_leaf"](degs, box, M, d, G)

            m["pair_leaf"].__globals__["alpha"] = low
            fee = sum(
                (bound - 2) * amount for bound, amount in list(zip([144, 220, 414], price))[t:]
            )
            mid = Q(1, 2)
            breaks = (
                [p]
                + [
                    z
                    for z in (
                        [-Q(3, 5), -Q(2, 5), -Q(1, 10), left, Q(0), right, mid]
                        if t == 0
                        else [mid]
                    )
                    if p < z < q
                ]
                + [q]
            )
            for idx, (lo, hi) in enumerate(zip(breaks, breaks[1:])):
                assert hi > lo
                V0 = V if hi <= mid else plus((1, V), (fee, Z), (-fee * mid, one))
                if t == 0 and lo >= left and hi <= right:
                    V0 = plus((1, V0), (142 * bump, par(Z)))
                if t == 0:
                    V0 = plus((1, V0), (1, addpair(Z, lo, hi)))
                    assert all(all(i <= j for i, j in zip(powers, degs)) for powers in V0)
                initial = [(Q(-1), Q(1)), (Q(-1), Q(1)), (lo, hi)]
                physical = [(l, r), (a, b), (lo, hi)]
                print("checking", s, t, k, idx, flush=True)
                res.append(
                    m["cover"](
                        "P" + str(s) + str(t) + str(k) + str(idx),
                        physical,
                        degs,
                        V0,
                        gap,
                        leaf,
                        initial,
                    )
                )
    print("ALL_PAIR_PASS", sum(res))


def verify(a, quiet=False):
    d = make(a)
    T = Q(a["T"])
    c = list(map(Q, a["c"]))
    z = list(map(Q, a["z"]))
    theta = Q(a["theta"])
    goal = Q(a["goal"])
    assert T > 0 and len(c) % 2 == 0 and len(z) == 14
    assert goal == Q(63274791, 200000000) and T == 7 and len(c) == 24
    Y = solve(d["As"][0], z)
    assert theta - Y > Q(1, 10**11)
    P = lagpoly(c, False)
    Ph = lagpoly(c, True)
    X = [halfline(P, T * R2, False), halfline(Ph, Q(0), True)]
    assert Ph[0] > 0
    if not quiet:
        print(
            "theta margin",
            float(theta - Y),
            "degree",
            len(c) - 1,
            "half-line leaves",
            [len(x) for x in X],
        )
    n = 70
    for i, x, D in inputs(d, z):
        t = mul(T / 4, x, x)
        assert len(t) == 3 and min(t) >= 0
        t1 = sum(t)
        assert t1 < n + 2
        err = sum(abs(w) for w in D) * t1 ** (n + 1) / factorial(n + 1) / (1 - t1 / (n + 2))
        assert err < Q(1, 10**17)
        e = compose([Q(1, factorial(j)) for j in range(n + 1)], t)
        g = add(mul(D, e), compose(P, t), err)
        tree = Bernstein(g, False)
        if not quiet:
            print(
                "D",
                i,
                "exp err",
                float(err),
                "leaves",
                len(tree),
                "maxdepth",
                max(map(len, tree)),
            )
        X.append(tree)
    V = 16 * pi**3 / 105
    Vp = 16 * PI**3 / 105
    Gh = lowerroot((4 * pi / T) ** 7) * Ph[0]
    g0 = P[0]
    F = Q(2805474856, 10**13)
    rho = goal / Vp
    linear = V * R**7 - theta - g0 - tail_loss
    assert linear > 0 and Gh > 0
    margin = linear * rho + rho**2 * Gh - (1 - F)
    if not quiet:
        print("g0", g0, "ghat0 >", float(Gh), "goal", goal, "margin", float(margin))
    assert margin > Q(811, 10**12)
    if not quiet:
        print("FOURIER_CORRECTION_PASS")
    return X


if __name__ == "__main__":
    raw = (base.parent / "cert/coeff.json").read_bytes()
    assert (
        hashlib.sha256(raw).hexdigest()
        == "f8269455327c54f80f914bdf265f6a18c3e0342df1b7020ef98971beb92e23b8"
    )
    cert = json.loads(raw, object_pairs_hook=unique)
    branches = verify(cert)
    assert branches == json.loads((base.parent / "cert/univariate.json").read_bytes())
    pairs(cert)
    print("R140_PASS")
