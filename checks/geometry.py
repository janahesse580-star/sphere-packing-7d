"""Rational constants in the flag lemma and the eight-coset construction."""

from fractions import Fraction as Q
from itertools import permutations
from math import prod

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def lattice():
    words = {tuple((i & j).bit_count() % 2 for i in range(1, 8)) for j in range(8)}
    assert len(words) == 8
    for u in words:
        for v in words:
            diff = tuple(i ^ j for i, j in zip(u, v))
            assert diff in words and sum(diff) == 4 * (u != v)
    M = [
        [2, 0, 0, 0, 0, 0, 0],
        [-1, 0, -1, 0, -1, 0, -1],
        [-1, 0, 1, 0, 1, 0, -1],
        [0, -1, -1, 0, 0, -1, 1],
        [-1, 0, 1, 0, -1, 0, 1],
        [0, 1, -1, -1, 1, 0, 0],
        [0, 0, 0, 2, 0, 0, 0],
    ]
    for i, v in enumerate(M):
        assert tuple(t % 2 for t in v) in words
        for j, u in enumerate(M):
            s = sum(a * b for a, b in zip(u, v))
            assert s == (
                4
                if i == j
                else -2
                if tuple(sorted((i + 1, j + 1)))
                in [(1, 2), (1, 3), (3, 4), (1, 5), (5, 6), (6, 7)]
                else 0
            )

    def sign(p):
        return (-1) ** sum(p[i] > p[j] for j in range(7) for i in range(j))

    det = sum(sign(p) * prod(M[i][j] for i, j in enumerate(p)) for p in permutations(range(7)))
    assert abs(det) == 16 == 2**7 // len(words)
    print("E7_COVOLUME_PASS", abs(det))


def flags():
    b = Q(5, 3)
    c = Q(12, 7)
    a = Q(7, 4)
    q = Q(37, 21)
    h = Q(9, 5)

    def g2(t):
        return (2 - t) ** 2 / (t * (t - b))

    assert 4 - 4 / q == Q(64, 37) and 4 - 4 / (4 - 4 / q) == Q(27, 16)
    assert 4 - 4 / h == Q(16, 9)
    assert h * b + 8 - 6 * h > 0 and (2 - b) ** 2 / ((4 - b) * (h - b)) == Q(5, 14)
    assert g2(h) == Q(1, 6) and g2(q) == Q(25, 74)
    # sin^2(pi/8)=(2-sqrt(2))/4; sin^2(3 pi/16)=(2-sqrt(2-sqrt(2)))/4.
    assert 0 < 2 - 4 * g2(h) and (2 - 4 * g2(h)) ** 2 < 2
    assert (
        0 < 2 - 4 * g2(q) and 2 - (2 - 4 * g2(q)) ** 2 > 0 and (2 - (2 - 4 * g2(q)) ** 2) ** 2 > 2
    )
    assert (Q(64, 37) - b) / (h - b) == Q(35, 74) < Q(1, 2)
    assert (a - b) * (q - a) == Q(1, 1008) and 2 * a > b + q
    for z in (c, Q(16, 9)):
        assert (z - Q(27, 16)) * (h - z) > Q(11, 250) ** 2
    assert 2 * Q(11, 250) * (h - q) > Q(3, 1008)
    assert (4 - b) ** 2 < 8 and (4 - b) + 8 / (4 - b) - 4 == q
    assert (2 - Q(27, 16)) ** 2 / (4 - Q(27, 16)) == Q(25, 592)
    assert Q(25, 592) * Q("0.21") ** 2 / Q("1.79") > Q(4, 125) ** 2
    assert min(t * (1 - t) for t in (Q(1, 6), Q(9, 14))) == Q(5, 36)
    assert (Q("1.79") - Q(27, 16)) ** 2 * Q(5, 36) > Q(4, 125) ** 2
    assert (q - b) / 2 == Q(1, 21)
    x = Q(44, 25)
    D = 1 / (2 - x) + 1 / (2 * x) + 1 / (2 * (x - b))
    r, s = Q("1.8619"), Q("0.1722")
    assert x + 1 / D == Q(33748, 18125) > r
    assert 1 / (D**2 * g2(x)) == Q(29218112, 985546875) < s * s

    def poly(z):
        t = r - s * z
        return t + (b + (t - b) * (1 - z * z) - c) / 2 - q

    def dp(z):
        return -3 * s / 2 - (r - b) * z + 3 * s * z * z / 2

    l, u, m = Q("0.4"), Q("0.65"), Q("0.589")
    assert l * l < Q(1, 6)
    assert 3 * s * l > r - b
    assert -Q("0.3125") < dp(l) < dp(u) < -Q("0.21")
    assert poly(l) > Q("0.3125") * (m - l)
    assert min(poly(u), a - q) > Q("0.21") * (m - u)
    assert Q("0.3125") * Q(4, 125) == Q("0.21") / 21 == Q(1, 100)
    assert 0 < 5 - 8 * m * m and (5 - 8 * m * m) ** 2 < 5
    print("AREA_CONSTANTS_PASS")


if __name__ == "__main__":
    lattice()
    flags()
    U = Q(63274791, 200000000)
    ref = Q(15925610996361199181, 50000000000000000000)
    assert ref - U == Q(106913246361199181, 50000000000000000000)
    assert U == Q("0.316373955")
    print("GEOMETRY_PASS")
