"""Rational Lagrange series for triple volume. Exact at a regular tetrahedron."""

from fractions import Fraction as Q
from math import comb, factorial as fac
from functools import lru_cache

if not __debug__:
    raise RuntimeError


@lru_cache(None)
def coeff(n):
    return Q(60 * comb(2 * n + 3, n), (2 * n + 3) * (n + 4) * (n + 5))


@lru_cache(None)
def mom(n):
    # E (sum x_i^2)^n in the uniform simplex
    a = [fac(2 * i) // fac(i) for i in range(n + 1)]
    return Q(
        2
        * fac(n)
        * sum(a[i] * a[j] * a[n - i - j] for i in range(n + 1) for j in range(n + 1 - i)),
        fac(2 * n + 2),
    )


@lru_cache(None)
def centered(n):
    return sum(comb(n, k) * mom(k) * Q(-1, 3) ** (n - k) for k in range(n + 1))


def avg(n, q, L):
    return sum(Q(comb(n, k), 1) * centered(k) / (q ** (n - k) * L**k) for k in range(n + 1))


def terms(a, b, q, L, N):
    assert 0 < a <= Q(120000, 10**6) and b >= 1 and q > Q(5) and L >= Q(1, 2)
    for n in range(N + 1):
        yield coeff(n) * (-a / b**2) ** n * avg(n, q, L)


def boxed(s, box, N=6):
    assert N % 2 == 0 and N >= 0
    u = Q(1, 2)
    pp = [max(l - u, Q(0)) for l, r in box]
    mm = [max(u - r, Q(0)) for l, r in box]
    E = sum(r - u for l, r in box)
    X = max(sum(pp), 2 * max(pp), [Q(0), (Q(2005000, 10**6) - 2) / 2, Q(7, 100)][s] + 2 * min(pp))
    M = min(Q(120000, 10**6) - (sum(pp) + sum(mm)) / 2, Q(120000, 10**6) + E / 2 - X)
    if M <= 0:
        return Q(0)
    Y = max(sum(mm), X - E)
    L = min(Q(740000, 10**6), u + sum(max(u - l, r - u) for l, r in box))
    q = 6 + 2 * min(Q(240000, 10**6), E)
    A = M - Y**2 / q
    if A <= 0:
        return Q(0)
    b = 1 + 2 * Y / q
    return A**5 / b**3 * sum(terms(A, b, q, L, N))
