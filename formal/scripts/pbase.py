"""Exact candidate data for (P), adapted from checks/kernel.py and checks/bernstein.py."""

import json
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[2]
base = root / "checks"
out = root / "tmp" / "ptree"
out.mkdir(parents=True, exist_ok=True)
cert = json.loads((base.parent / "cert" / "coeff.json").read_text(encoding="utf8"))
orig = run_path(str(base / "kernel.py"))
make = orig["make"]
R2 = Q(81, 50)
r3 = Q(471, 200)
last = Q(1273, 500)
bias = 2**94
factor = 2**80


def pack(A, d):
    x = [bias - ((-a * factor) // d) for a in A]
    assert 0 < min(x) <= max(x) < 2**96
    return int.from_bytes(b"".join(w.to_bytes(16, "little") for w in x), "little")


def pairs(cert):
    from itertools import combinations_with_replacement
    from runpy import run_path

    m = run_path(str(base / "bernstein.py"), run_name="validation")
    g = m["pair_leaf"].__globals__
    assert g["R2"] == R2
    assert m["cap_volume"].__globals__ is g and m["derivatives"].__globals__ is g
    d = make(cert)
    for j, mat in enumerate(d["As"]):
        m["A"][j] = m["pd"](mat, 14)
    assert m["pair"].__globals__["A"] == m["A"]
    B = [
        [m["pd"](v, n - i) for i, v in enumerate(f)]
        for n, f in zip([11, 11, 7], d["Bs"])
    ]
    assert [len(f) for f in B] == [11, 11, 7] and len(d["Bs"]) == 3
    for f, u in zip(B, d["u"]):
        m["pd"]([r + [x] for r, x in zip(f[0], u[:-1])] + [u], len(u))
    print("AUGMENTED_ANCHOR_PASS")
    anchors = d["u"]
    t0, t1, t2 = map(m["triple"], B)
    F = (m["plus"]((1, t0), (1, t1), (1, t2)), m["plus"]((1, t1), (1, t2)), t2, {})
    assert m["off"] == (0, 4, 8, 11, 14)
    m["pair"].__globals__["F"] = F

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
        return m["plus"](
            (-1, m["mul"](u, u)), (left + right, u), (-left * right, m["one"])
        )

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
            W = plus(
                *[
                    (M[i][j], mul(u, w))
                    for i, u in enumerate(x)
                    for j, w in enumerate(y)
                ]
            )
            F.append((Q(1, 3), mul(H[k], W)))
        return plus(*F)

    def addpair(z, lo, hi):
        v = loc(z, lo, hi)
        q = locpart(z, z, one, v, v)
        return plus((1, q), *[(2 * spot[0][7][i] / 3, u) for i, u in enumerate(v)])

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
        return tuple(
            Q(v, 10**14) for v in cert["H"][str(min(i, j)) + str(max(i, j)) + str(k)]
        )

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
            leg.append(
                plus(
                    (Q(2 * k0 + 1, k0 + 1), mul(Z, leg[-1])), (Q(-k0, k0 + 1), leg[-2])
                )
            )
        P = plus(
            (1, P),
            *[
                (2 * u / 3, p0)
                for block in anchors[t:]
                for u, p0 in zip(block[:-1], leg)
            ],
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

            fee = sum(
                (bound - 2) * amount
                for bound, amount in list(zip([144, 220, 414], price))[t:]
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
                    assert all(
                        all(i <= j for i, j in zip(powers, degs)) for powers in V0
                    )
                initial = [(Q(-1), Q(1)), (Q(-1), Q(1)), (lo, hi)]
                physical = [(l, r), (a, b), (lo, hi)]

                mm = pack(*m["net"](V0, initial, degs))
                gg = pack(*m["net"](gap, initial, degs))
                code = f"{s}{t}{k}{idx}"
                data = dict(
                    code=code,
                    degs=degs,
                    mm=hex(mm),
                    gg=hex(gg),
                    box=[[str(u), str(v)] for u, v in physical],
                )
                (out / (code + ".net")).write_text(json.dumps(data), encoding="utf8")
                print(code, flush=True)
                res.append(code)
    (out / "names.json").write_text(json.dumps(res), encoding="utf8")
    print("count", len(res))


if __name__ == "__main__":
    pairs(cert)
