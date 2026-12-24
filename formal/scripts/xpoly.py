"""Exact polynomials for the cone recursion. Only a source of witnesses."""

from flint import fmpq as F
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

x = Poly([0, 1])
off = [3402, 1302, 602, 252, 42, -98]
end = 483
c = (F(12, 7) - F(81, 50)) * 2100
q = (F(37, 21) - F(81, 50)) * 2100
target = F(2805474856, 10**13)


def L(p, i):
    return p + (x + off[i]) * p.derivative() * F(2, 7 - i)


def pre(g, i):
    k = 7 - i
    v = [F(0)] * (g.degree() + 2)
    for j in reversed(range(len(v) - 1)):
        v[j] = (k * g[j] - F(2 * (j + 1) * off[i], 1) * v[j + 1]) / (k + 2 * j)
    return Poly(v[:-1])


def down(p):
    for i in range(5):
        p = pre(p, i)
    return p


def cheb(n):
    a = Poly([1])
    b = 2 * x / end - 1
    for _ in range(n):
        a, b = b, 2 * (2 * x / end - 1) * b - a
    return a


def propose(n):
    A = [Poly([1])] + [cheb(j) for j in range(n - 4, n + 1)]
    B = list(map(down, A))
    D = Mat([[B[i][j] for i in range(1, 6)] for j in range(5)]).solve(
        Mat([[-B[0][j]] for j in range(5)])
    )
    y = [F(1)] + [D[j, 0] for j in range(5)]
    p = sum(a * b for a, b in zip(A, y))
    return p, sum(map(abs, y[1:])), y


def integral(p):
    return p.integral()(1)


def test(n):
    p0, eps, y = propose(n)
    p = [p0 / (1 + 2 * eps)]
    for i in range(6):
        p.append(pre(p[-1], i))
        assert L(p[-1], i) == p[-2]
    assert all(p[i][0] == 0 for i in range(1, 6))
    g = c + (q - c) * x**2
    f = integral(p[6](g))
    w = p[6].derivative()(g) * 2100
    I = integral((1 - x * x) * w)
    J = integral(x * x * w)
    print(
        n,
        "eps",
        float(str(eps))
        if eps == 0
        else float(eps.numerator) / float(eps.denominator)
        if eps.denominator.bit_length() < 990
        else int((eps * 10**40).floor()) * 1e-40,
        "slack",
        int(((f - target) * 10**22).floor()) * 1e-22,
        "q slope",
        int((J * 10**12).floor()) / 1e12,
        "ratio",
        int((I / J * 10**7).floor()) / 1e7,
        "bits",
        p[6].denom().bit_length(),
        flush=True,
    )
    return p
