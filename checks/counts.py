"""Gegenbauer LP bounds by exact coefficient triangularization in dimension seven."""

from fractions import Fraction as F
from itertools import zip_longest

if not __debug__:
    raise RuntimeError()
cases = [
    ("2.005", 1, [-54523, -2916], 144),
    ("2.14", 0, [-77269, -39350, 8536], 220),
    ("2.355", 1, [-64192, -22814, 22405], 414),
]


def add(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=0)]


def scale(c, p):
    return [c * t for t in p]


def mul(p, a):
    return add([0] + p, scale(-a, p))


def check(length, flag, roots, N):
    h = F(length)
    s = 1 - 2 / h**2
    P = [-s, F(1)]
    if flag:
        P = mul(P, -1)
    for a in roots:
        x = F(a, 100000)
        P = mul(mul(P, x), x)
    v = [[F(1)], [F(0), F(1)]]
    for j in range(1, len(P) - 1):
        v.append(scale(F(1, j + 5), add([F(0)] + scale(2 * j + 5, v[-1]), scale(-j, v[-2]))))
    rem = P.copy()
    c = [F(0)] * len(v)
    for j in reversed(range(len(v))):
        c[j] = rem[j] / v[j][j]
        rem = add(rem, scale(-c[j], v[j]))
    assert not any(rem) and min(c) > 0
    assert all(sum(t) == 1 for t in v)
    b = sum(P) / c[0]
    print(length, "s", s, "coefficients", list(map(str, c)))
    print("LP", b, "in", N, N + 1)
    assert N <= b < N + 1


if __name__ == "__main__":
    for a in cases:
        check(*a)
    print("DIRECTION_COUNTS_PASS")
