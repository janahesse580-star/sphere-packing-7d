"""Five-variable exterior kernel lower bound, using only Python's standard library. Run without -O."""

from fractions import Fraction as Q
from math import prod, comb, factorial, lcm

if not __debug__:
    raise RuntimeError("proof assertions required")
D = (Q(8, 5), Q(3, 5), Q(4, 15), Q(1, 10))
S = 10**23


def H(w, e, N, J):
    assert Q(1, 15) <= w <= Q(1, 5)
    # p_i exact, scaled by a common denominator
    p = [(w - e) / (w + h) for h in D] + [1 - e / w]
    d = lcm(*(v.denominator for v in p))
    ps = [int(v * d) for v in p]
    assert min(ps) > 0 and max(ps) * 9 <= 8 * d and max(ps[:4]) * 3 <= 2 * d
    # M[k,j] is E[(d*Z_i)^j (4d)^k A_{i,k}(Z)] with independent exponentials
    n = N + J + 1
    M = [[0] * (n + 1 - k) for k in range(N + 1)]
    M[0][0] = 1
    C = [comb(2 * i, i) for i in range(n + 1)]
    for i, a in enumerate(ps):
        for row in M:
            for j in range(1, len(row)):
                row[j] += j * a * row[j - 1]
        if i == 4:
            break
        for k in range(N, 0, -1):
            for j in range(len(M[k])):
                M[k][j] += sum(C[l] * M[k - l][j + l] for l in range(1, k + 1))
    # Taylor sqrt with negative remainder majorized by geometric series.
    # Fifth variable is the radial slack. No inverse square root for it.
    coef = [1] + [-C[j] // (2 * j - 1) for j in range(1, J + 2)]
    assert all(C[j] % (2 * j - 1) == 0 for j in range(1, J + 2))
    coef[-1] *= 9
    den = [factorial(5 + j) * (4 * d) ** j for j in range(n + 1)]
    table = [0] * (n + 1)
    for k in range(N + 1):
        for j, e in enumerate(coef):
            table[k + j] += M[k][j] * e
    h = sum(t * (den[n] // den[i]) for i, t in enumerate(table))
    return Q(315 * prod(ps) * h, 2 * d**5 * den[n])


# Fixed rational nodes. Only positivity and exact moments matter.
nodes = [
    3949,
    20797,
    51061,
    94664,
    151491,
    221389,
    304169,
    399608,
    507448,
    627400,
    759140,
    902312,
    1056531,
    1221381,
    1396417,
    1581168,
    1775136,
    1977797,
    2188605,
    2406993,
    2632371,
    2864131,
    3101650,
    3344286,
    3591385,
    3842282,
    4096300,
    4352754,
    4610953,
    4870201,
    5129799,
    5389047,
    5647246,
    5903700,
    6157718,
    6408615,
    6655714,
    6898350,
    7135869,
    7367629,
    7593007,
    7811395,
    8022203,
    8224864,
    8418832,
    8603583,
    8778619,
    8943469,
    9097688,
    9240860,
    9372600,
    9492552,
    9600392,
    9695831,
    9778611,
    9848509,
    9905336,
    9948939,
    9979203,
    9996051,
]


def rule(nodes):
    xs = [Q(i, 10000000) for i in nodes]
    n = len(xs)
    M = [
        sum(Q(comb(k, j), 2**k * (2 * j + 1) * (2 * (k - j) + 1)) for j in range(k + 1))
        for k in range(n)
    ]
    assert len(set(xs)) == n and min(xs) > 0 and max(xs) < 1
    ws = []
    for x in xs:
        poly = [Q(1)]
        for y in xs:
            if x != y:
                poly = [(a - y * b) / (x - y) for a, b in zip([0] + poly, poly + [0])]
        ws.append(sum(a * b for a, b in zip(poly, M)))
    assert min(ws) > 0
    for k, m in enumerate(M):
        assert sum(w * x**k for w, x in zip(ws, xs)) == m
    return xs, ws


def shape():
    # positivity of second derivative, uniform bound on log-slope of first derivative
    a = Q(8, 9) + Q(3, 4) + Q(4, 7) + Q(1, 3) - Q(1, 2)
    assert a > 2 and a * a - a > Q(15, 8)
    assert 4 + Q(5, 8) / a < Q(9, 2)
    ratio = (Q(17, 105) - Q(1, 25)) / (Q(4, 35) - Q(1, 25))
    assert ratio**9 < 100
    assert 9**2 * Q(8, 27) < 5**2
    return a, ratio


def run(e=Q(1, 50), N=32, J=70):
    from decimal import Decimal, getcontext
    from pathlib import Path
    import json

    getcontext().prec = 40
    assert Q(17, 945) <= e <= Q(1, 25)
    print("a,ratio", shape(), flush=True)
    xs, ws = rule(nodes)
    c = Q(4, 35)
    rad = Q(47, 500)
    # complex disk includes the evaluation interval. Check real diameter endpoints.
    assert 2 * (c - rad) > e
    for d in D:
        for v in (c - rad, c + rad):
            assert 16 * (v - e) ** 2 < 9 * (v + d) ** 2
    ratio = Q(1, 21) / rad
    remainder = 42 * ratio ** len(nodes) / (1 - ratio)
    assert 315 * 2 * 16 <= 42 * 2 * 120
    print("q", e + Q(8, 5), "N", N, "J", J, "remainder <", float(remainder) + 1.0e-19)
    cert = []
    for x, w in zip(xs, ws):
        W = Q(1, 15) + Q(2, 21) * x
        y = H(W, e, N, J)
        assert y > 0
        cert.append([int(x * 10000000), str(w), y * S // 1, w * y * S // 1])
    tot = sum(a[3] for a in cert)
    lower = Q(tot, 2 * S) - remainder
    ans = lower * 10**15 // 1
    print(
        "sum",
        tot,
        "F >",
        Decimal(lower.numerator) / lower.denominator,
        "rounded down",
        ans,
        flush=True,
    )
    assert Q(ans, 10**15) < lower and ans > 0
    result = dict(e=str(e), N=N, J=J, lower=str(lower), S=S, F=ans, den=10**15, rows=cert)
    assert result == json.loads(
        (Path(__file__).resolve().parents[1] / "cert/exterior.json").read_bytes()
    )
    assert lower > Q(2805474856, 10**13)
    print("EXTERIOR_EXACT_PASS")


if __name__ == "__main__":
    run(Q(1, 50), 38, 90)
