"""Third T proof. Does not use the Lagrange series or its moment recurrence."""

from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError
u = runpy.run_path(str(Path(__file__).with_name("triples.py")))
from flint import fmpq as Q


def cubic(s, box):
    # Uniform X, E, Y bounds for this rectangular box
    theta = Q(1, 2)
    hi = [b - theta for a, b in box]
    lo = [a - theta for a, b in box]
    h = sum(hi)
    e = [max(Q(0), a) for a in lo]
    t = sum(max(Q(0), -b) for b in hi)
    x = max(2 * max(e), sum(e), [Q(0), (Q(2005000, 10**6) - 2) / 2, Q(7, 100)][s] + 2 * min(e))
    cap = min(Q(120000, 10**6) - (sum(e) + t) / 2, Q(120000, 10**6) + h / 2 - x)
    if cap <= 0:
        return Q(0)
    L = theta + sum(max(abs(a), abs(b)) for a, b in zip(hi, lo))
    q = 6 + 2 * h
    y = max(t, x - h)
    assert L >= theta and q > 5
    a = cap - y * y / q
    if a <= 0:
        return Q(0)
    b = 1 + 2 * y / q
    # Square before integrating, integrating through all of [0, a/b].
    # E(T quadratic loss)=T^2*(1/q+1/(6L)).
    e1 = 1 / q + 1 / (6 * L)
    e2 = e1**2 + 1 / (60 * L**2)
    # Integral of 30 s^2[(1-s)^2-2(1-s)s^2 z+s^4 z^2] on [0,1].
    z = a / b**2
    u = z * (1 / q + Q(2, 3) / L)
    assert 0 < u <= Q(1, 3)
    e3 = 1 / q**3 + 1 / (2 * q**2 * L) + Q(2, 15) / (q * L**2) + Q(29, 1890) / L**3
    # J(x) subtracts the part after the first zero. On a terminal interval
    # x*t^2+t-1 >= x-(1+2x)*(1-t) >= 0. Integrate its square.
    r = u / (1 + 2 * u)
    c = (10 - 5 * r + r * r) / (1 + 2 * u)
    assert c > 5
    value = a**5 / b**3 * (1 - 2 * z * e1 + Q(30, 7) * z * z * e2 - c * z**3 * e3)
    assert value > 0
    return value


if __name__ == "__main__":
    u["close"].__globals__["improved"] = cubic
    assert u["verify"].__globals__["close"].__globals__["improved"] is cubic
    print("Only integrated degree-three bound, no series. Label series means degree-three here.")
    print("NO_SERIES_PASS", sum(u["verify"](j)[1] for j in (0, 1, 2)))
