"""Verify the three scalar bounds by spherical integration against a Rodrigues basis."""

from flint import fmpq as Q, fmpq_poly as poly

if not __debug__:
    raise RuntimeError()
t = poly([0, 1])


def integral(a):
    return sum(2 * a[i] / (i + 1) for i in range(0, a.degree() + 1, 2))


cases = [
    (Q(401, 200), (t + 1) * ((t + Q(54523, 100000)) * (t + Q(729, 25000))) ** 2, 145),
    (Q(107, 50), ((t + Q(77269, 100000)) * (t + Q(787, 2000)) * (t - Q(1067, 12500))) ** 2, 221),
    (
        Q(471, 200),
        (t + 1) * ((t + Q(4012, 6250)) * (t + Q(11407, 50000)) * (t - Q(4481, 20000))) ** 2,
        415,
    ),
]
for h, b, limit in cases:
    f = (t - 1 + 2 / h**2) * b
    p = f
    for j in range(f.degree() + 1):
        a = integral((1 - t**2) ** (j + 2) * p)
        assert a > 0
        if j == 0:
            q = f(1) * integral((1 - t**2) ** 2) / a
            print(h, q, limit)
            assert q < limit
        p = p.derivative()
print("RODRIGUES_PASS")
