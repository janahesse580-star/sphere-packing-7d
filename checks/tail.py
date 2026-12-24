"""Small loss for triples meeting the last shell, rational arithmetic."""

from fractions import Fraction as Q
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError


def prove():
    # H is the squared lower endpoint of the outer slice.
    ranges = [Q(16, 3), Q(61, 10)]
    assert Q(32, 5) * Q(13, 5) ** 6 < 2000
    for H in ranges:
        a = 2 / (12 - H)
        b = Q(1, 2) - a
        assert Q(3, 10) <= a <= Q(34, 100) and Q(16, 100) <= b
        assert H * a * a + 16 * a * b + 4 * b * b == 1 + 4 / (12 - H)
    assert Q(1, 800) < Q(1, 20) * Q(16, 100) ** 2
    A = [Q(16, 3), Q(61, 10) + Q(1, 20)]
    B = [Q(4), Q(81, 20)]
    cc = []
    for x, y, z in product(A, B, B):
        # Each cosine increasing in the two radial squared lengths, decreasing in the third.
        assert min(x + z - y, y + z - x) > 0
        v = (x + y - z) ** 2 / (4 * x * y)
        assert x + y - z > 0 and Q(1, 2) ** 2 < v < Q(2, 3) ** 2
    for x, y, z in product(B, repeat=3):
        assert min(x + z - y, y + z - x) > 0
        v = (x + y - z) ** 2 / (4 * x * y)
        assert x + y - z > 0 and Q(48, 100) ** 2 < v < Q(52, 100) ** 2
    for u, v, w in product([Q(1, 2), Q(2, 3)], [Q(1, 2), Q(2, 3)], [Q(48, 100), Q(52, 100)]):
        cc.append(1 + 2 * u * v * w - u * u - v * v - w * w)
    assert min(cc) > Q(1, 4)
    l = 4 * Q(3, 10) * (4 * Q(16, 100)) ** 2
    loss = Q(987, 100) / (120 * Q(1, 2) * l)
    assert loss < Q(1, 2)
    print("det >=", min(cc), "prefactor <=", loss)
    for q, t, h in [("1.62", "2.355", "2.546")]:
        r = Q(q)
        T = Q(t) ** 2
        assert ranges[0] <= T <= ranges[1] and 4 * r <= Q(h) ** 2 <= Q(13, 5) ** 2
        d = max(Q(), r - 1 - 4 / (12 - T))
        assert d <= Q(1, 800)
        e = comb(2000, 3) * d**5 / 2
        assert d == Q(2929, 12907950) and e < Q(4005, 10**13)
        print(q, t, h, "epsilon", d, "total loss", e, float(e))
    print("OUTER_LOSS_PASS")


if __name__ == "__main__":
    prove()
