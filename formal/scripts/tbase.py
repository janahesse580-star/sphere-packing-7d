"""Generate untrusted top-level Bernstein data from the exact alternate verification."""

import runpy
from itertools import combinations_with_replacement, permutations
from math import lcm
from pathlib import Path

from flint import fmpq as F

p = Path(__file__).resolve().parents[2]
route = p
ct = runpy.run_path(str(route / "audit" / "cubic.py"))
u = ct["u"]
one = u["one"]
abc = u["abc"]
orth = u["orth"]
cert = u["cert"]
deg = u["deg"]
det = u["det"]
U = u["U"]
net = u["net"]
shells = u["shells"]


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
            h = (
                500 * (F(81, 40000) - (x - F(1, 200)) ** 2)
                if a >= l and b <= u
                else 0 * one
            )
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
            for M, H in zip(
                cert["spot"], orth(6, z - x * y, (1 - x * x) * (1 - y * y), 6)
            ):
                t += (
                    H
                    * sum(
                        F(M[a][b]) * v * w
                        for a, v in enumerate(f)
                        for b, w in enumerate(g)
                    )
                    / 6
                )
    assert max(t.degrees()) <= n
    return t


def spans(s):
    X = (
        [F(-1)]
        + ([-F(3, 5), -F(2, 5), -F(1, 10), -F(1, 25), F(0), F(1, 20)] if s == 0 else [])
        + [F(1, 2), U[s]]
    )
    return list(zip(X, X[1:]))


def top(s, r, w=128, e=80, bias=94):
    intervals = spans(s)
    ids = list(combinations_with_replacement(range(len(intervals)), 3))[r]
    bounds = [intervals[i] for i in ids]
    idx = [j if s == 0 else j * 7 for j in ids]
    poly = single(s, r, sum(map(F, cert["price"][s:])), bounds)

    def pack(poly):
        a, d = net(poly, deg[s], bounds)
        v = [(1 << bias) - ((-x << e) // d) for x in a]
        assert 0 < min(v) <= max(v) < (1 << (w - 2))
        return int.from_bytes(
            b"".join(int(x).to_bytes(w // 8, "little") for x in v), "little"
        )

    return idx, bounds, pack(poly), pack(det)


def span(t):
    l, r = t
    d = lcm(int(l.q), int(r.q))
    return (int(l * d), int(r * d), d)
