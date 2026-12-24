"""Independent analytic integration, eliminating slack first, without exponential moments.
Uses python-flint 0.9.0. All comparisons are rigorous."""

from flint import fmpq as Q, fmpq_mat, arb, arb_poly, ctx
from math import factorial, comb, prod

if not __debug__:
    raise RuntimeError()
ctx.prec = 200
node = [
    3496,
    31439,
    87168,
    170371,
    280583,
    417189,
    579423,
    766379,
    977011,
    1210141,
    1464466,
    1738563,
    2030899,
    2339840,
    2663657,
    3000540,
    3348605,
    3705905,
    4070442,
    4440178,
    4813044,
    5186956,
    5559822,
    5929558,
    6294095,
    6651395,
    6999460,
    7336343,
    7660160,
    7969101,
    8261437,
    8535534,
    8789859,
    9022989,
    9233621,
    9420577,
    9582811,
    9719417,
    9829629,
    9912832,
    9968561,
    9996504,
]
D = [Q(8, 5), Q(3, 5), Q(4, 15), Q(1, 10)]


def weights():
    # M_k follows from integrating the power (t^2+u^2)^k over the square by divergence.
    X = [Q(m, 10**7) for m in node]
    N = len(X)
    M = [sum(Q(comb(k, j), 2 * j + 1) for j in range(k + 1)) / (2**k * (k + 1)) for k in range(N)]
    mat = fmpq_mat([[x**k for x in X] for k in range(N)])
    b = fmpq_mat([[m] for m in M])
    y = mat.solve(b)
    assert mat * y == b and min(y.entries()) > 0 and all(0 < x < 1 for x in X)
    return X, y.entries()


def bound(e, n):
    W = Q(17, 105)
    a = 1 - e / W
    b = (W - e) / (W + D[-1])
    B = prod(1 + W / t for t in D)
    s = 0
    for k in range(n + 1):
        j = n + 1 - k
        c = Q(comb(2 * j, j), 4**j * (2 * j - 1))
        s += (k + 1) * b**k * B * a**j * c / comb(j + 5, 5) / (1 - a)
    s += 2 * (n + 2) * b ** (n + 1) / (1 - b) ** 2
    return s


def cheb(e):
    q = Q(7, 2)
    w = Q(4, 35)
    r = (q + 1 / q) / 42
    assert 2 * (w - r) > e
    for d in D:
        for t in (w - r, w + r):
            assert 16 * (t - e) ** 2 < 9 * (t + d) ** 2
    return 84 * q ** (-len(node)) / (1 - 1 / q)


def integrate(W, e, n, err):
    # Table indexed by free slack degree and then by horizontal degree.
    # A[j][i] x^i y^j/(i! j!). Process variables in order 5 down to 1.
    p = [(W - e) / (W + t) for t in D] + [1 - e / W]
    f = [arb(factorial(i)) for i in range(n + 7)]
    g = [arb(1)]
    for m in range(1, n + 1):
        g.append(g[-1] * (2 * m - 1) / (2 * m))
    inv = arb_poly(g)
    sq = [g[0]] + [g[m] - g[m - 1] for m in range(1, n + 1)]
    C = [[f[i] * sq[i] for i in range(n + 1)]]
    for r in range(5):
        a = arb(p[4 - r])
        if r:
            for j, line in enumerate(C):
                h = arb_poly([x / f[i] for i, x in enumerate(line)])
                h = inv * h
                C[j] = [h[i] * f[i] for i in range(len(line))]
        # D[j,i]=C[j,i]+a D[j-1,i+1] gives monomials with slack degree j+r+1.
        T = []
        for j in range(n + 1):
            l = C[j] if j < len(C) else [arb(0)] * (n + 1 - j)
            if j:
                T.append([x + a * y for x, y in zip(l, T[-1][1:])])
            else:
                T.append(l)
        C = T
    s = sum(C[j][0] / f[j + 5] for j in range(n + 1))
    return arb(Q(315, 2) * prod(p)) * (s + arb(0, arb(err / 120)))


def run(e, n, goal):
    assert Q(0) < e <= Q(1, 25)
    X, Y = weights()
    error = bound(e, n)
    outer = cheb(e)
    print(
        "rule",
        len(X),
        "Chebyshev error",
        arb(outer),
        "relative simplex error",
        arb(error),
        flush=True,
    )
    v = arb(0)
    for i, (x, y) in enumerate(zip(X, Y)):
        w = Q(1, 15) + 2 * x / 21
        m = integrate(w, e, n, error)
        v += arb(y) * m / 2
        if i % 10 == 0:
            print("node", i, m, flush=True)
    v += arb(0, arb(outer))
    print("integral", v, "goal", goal)
    assert v > arb(goal)
    print("REVERSE_PASS")


if __name__ == "__main__":
    run(Q(1, 50), 116, Q(2805474856, 10**13))
