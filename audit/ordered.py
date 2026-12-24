"""Independent ordered sum vs unordered local kernel, including collapsed projections."""

from itertools import combinations, product
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError
p = Path(__file__).resolve().parent.parent


def polynomial(k, t, v):
    # C_k^2, divided by binomial(k+3,3)
    return sum(
        F((-1) ** i * factorial(k - i + 1), factorial(i) * factorial(k - 2 * i))
        * (2 * t) ** (k - 2 * i)
        * v**i
        for i in range(k // 2 + 1)
    ) * F(6, (k + 1) * (k + 2) * (k + 3))


def vec(x):
    h = max(0, F(81, 80) - 500 * (x - F(1, 200)) ** 2)
    return (
        1,
        x,
        (3 * x * x - 1) / 2,
        h,
        h * (20 * x - F(1, 10)),
        max(0, 1 - 100 * (x + F(1, 2)) ** 2),
        max(0, 1 - 400 * (x + F(1, 20)) ** 2),
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def calc(L, spot):
    assert all(len(a) == 7 and dot(a, a) == 1 for a in L)
    m = len(L)
    g = [[dot(a, b) for b in L] for a in L]
    assert all(g[i][j] <= F(1, 2) for i, j in combinations(range(m), 2))
    M = spot
    v = M[0][7][:7]
    r = M[0][7][7]
    u = range(m)

    def pair(i, j):
        t = g[i][j]
        f = vec(t)
        return (
            2 * dot(v, f)
            + sum(
                (1 - t * t) ** k * sum(f[l] * dot(f, Q[l]) for l in range(7))
                for k, Q in enumerate(M)
            )
        ) / 3

    def term(a, b, c):
        x, y = vec(a), vec(b)
        h = c - a * b
        t = h
        H = [1, h]
        for k in range(1, 6):
            H.append(((2 * k + 4) * h * H[-1] - k * (1 - a * a) * (1 - b * b) * H[-2]) / (k + 4))
        return sum(u * sum(x[i] * dot(y, Q[i]) for i in range(7)) for u, Q in zip(H, M))

    D = m * r / 6
    P = sum(pair(i, j) for i, j in combinations(u, 2))
    T = F(0)
    for i, j, k in combinations(u, 3):
        a, b, c = g[i][j], g[i][k], g[j][k]
        T += (term(a, b, c) + term(b, c, a) + term(c, a, b)) / 3
    ordered = F(0)
    for i in u:
        N = [j for j in u if j != i]
        y = {j: tuple(a - g[i][j] * b for a, b in zip(L[j], L[i])) for j in N}
        for k, Q in enumerate(M):
            X = {j: vec(g[i][j]) for j in N}
            if k == 0:
                X = {j: w + (0,) for j, w in X.items()}
                X[i] = (0, 0, 0, 0, 0, 0, 0, 1)
            a = F(0)
            for j, l in product(X, repeat=2):
                Y = polynomial(k, dot(y[j], y[l]), dot(y[j], y[j]) * dot(y[l], y[l])) if k else 1
                a += Y * sum(x * dot(z, X[l]) for x, z in zip(X[j], Q))
            assert a >= 0
            ordered += a
    assert ordered == 6 * (D + P + T)
    print(m, float(D), float(P), float(T), float(ordered / 6), "ok")


def demo(spot):
    axes = [tuple(F(int(i == j) * s) for j in range(7)) for i in range(7) for s in (1, -1)]
    for i in [0, 1, 2, 3, 6, 14]:
        calc(axes[:i], spot)
    # Include a direction with dot products -1/2 and +1/2.
    calc(axes[:8] + [tuple(F(1, 2) for j in range(4)) + (0, 0, 0)], spot)
    for n in [4, 20, 21, 22, 39, 40, 41, 49, 50, 51, 100]:
        # rational orthogonal rotations. Include an exact antipode and several small, nonzero dot products.
        c = F(n * n - 1, n * n + 1)
        s = F(2 * n, n * n + 1)
        q = [(c, s, 0, 0, 0, 0, 0), (-c, -s, 0, 0, 0, 0, 0), axes[2], axes[4], axes[6]]
        calc(q, spot)


if __name__ == "__main__":
    M = [
        [[F(v) for v in r] for r in B]
        for B in json.loads((p / "cert/coeff.json").read_bytes())["spot"]
    ]
    demo(M)
    print("ORDERED_LOCAL_PASS")
