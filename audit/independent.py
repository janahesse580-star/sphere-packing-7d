"""Second verification. No code imported from the first route. CPython and python-flint."""

from pathlib import Path
from flint import fmpq as Q, fmpq_poly as P, fmpq_mat as Mat, arb, ctx
import json, hashlib

if not __debug__:
    raise RuntimeError
ctx.prec = 256
base = Path(__file__).resolve().parent.parent


def read(file, h):
    u = (base / file).read_bytes()
    assert hashlib.sha256(u).hexdigest() == h
    return json.loads(u)


cert = read("cert/coeff.json", "f8269455327c54f80f914bdf265f6a18c3e0342df1b7020ef98971beb92e23b8")
theta = Q(cert["theta"])
goal = Q(cert["goal"])
z = list(map(Q, cert["z"]))
c = list(map(Q, cert["c"]))
T = Q(cert["T"])
assert T == 7 and len(c) == 24 and len(z) == 14


def m(M):
    return Mat([[Q(q) for q in row] for row in M])


A = list(map(m, cert["A"]))
B = [[m(t) for t in G] for G in cert["B"]]
assert [len(f) for f in B] == [11, 11, 7]
for f in B:
    for j, a in enumerate(f):
        n = len(f) - j
        assert a.nrows() == a.ncols() == n and a == a.transpose()
        for k in range(1, n + 1):
            assert Mat([row[:k] for row in a.tolist()[:k]]).det() > 0
BNEW = B
offsets = [list(map(Q, w)) for w in cert["adjust"]]
assert len(offsets) == 3
BA = []
for f, t in zip(B, offsets):
    M = f[0].tolist()
    assert len(M) + 1 == len(t)
    J = Mat([row + [a] for row, a in zip(M, t)] + [t])
    assert J == J.transpose() and J.det() > 0
    BA.append(J)
print("POSITIVE_AUGMENTED_PASS")
spots = list(map(m, cert["spot"]))
assert len(spots) == 7
for k, Z in enumerate(spots):
    assert Z.nrows() == Z.ncols() == (8 if not k else 7) and Z == Z.transpose()
    for j in range(1, Z.ncols() + 1):
        assert Mat([r[:j] for r in Z.tolist()[:j]]).det() > 0
print("SECOND_LOCAL_HARMONICS_PASS")
assert len(A) == 15
for a in A:
    assert a.nrows() == a.ncols() == 14
    assert a == a.transpose()
    for i in range(1, 15):
        assert Mat([r[:i] for r in a.tolist()[:i]]).det() > 0
J = [list(map(Q, r)) + [v] for r, v in zip(A[0].tolist(), z)] + [z + [2 * theta - Q(2, 10**10)]]
for j in range(1, 16):
    assert Mat([t[:j] for t in J[:j]]).det() > 0
print("modified block positive definite, theta reduced by 1e-10")
x = P([0, 1])
# Standard Laguerre recurrence at argument 2x, with alpha=5/2.
L = [P([1]), P([Q(7, 2), -2])]
while len(L) < len(c):
    j = len(L) - 1
    L.append(((2 * j + Q(7, 2) - 2 * x) * L[-1] - (j + Q(5, 2)) * L[-2]) / (j + 1))


def build(sig):
    return sum(v * sig**j * L[j] / L[j](0) for j, v in enumerate(c))


g, gh = build(1), build(-1)


def check(p, start):
    assert p(start) > 0
    seq = [p, p.derivative()]
    while seq[-1].degree() > 0:
        _, r = divmod(seq[-2], seq[-1])
        assert r
        seq.append(-r / abs(r[r.degree()]))

    def changes(v):
        f = [q > 0 for q in v if q]
        return sum(a != b for a, b in zip(f, f[1:]))

    a = changes([q(start) for q in seq])
    b = changes([q[q.degree()] for q in seq])
    assert a == b
    print("ray", start, "Sturm", a, b, "roots", a - b)


check(-g, T * Q(8, 5))
check(gh, 0)
# Physical radial variable y. h(y)=g(7y^2/4)*exp(-7y^2/4).
# Normalized k-th derivative is H_k(y)*exp(-7y^2/4).
u = T * x * x / 4
H = [g(u)]
K = 18
for j in range(K):
    H.append((H[-1].derivative() - u.derivative() * H[-1]) / (j + 1))


def absolute(p, r):
    return sum(abs(q) * r**i for i, q in enumerate(p.coeffs()))


def arbpoly(q, r):
    t = arb(0)
    for a in reversed(q.coeffs()):
        t = t * r + arb(a)
    return t


q_radius = Q(1620000, 10**6)
r3 = Q(2355000, 10**6)
last = Q(2546000, 10**6)
excess = max(Q(0), q_radius - 1 - 4 / (12 - r3**2))
assert Q(16, 3) < r3**2 <= Q(61, 10) and 4 * q_radius <= last**2 and last <= Q(13, 5)
assert excess <= Q(1, 800) and 32 * last**6 / 5 < 2000
tail_loss = Q(2000 * 1999 * 1998, 12) * excess**5
edges = [Q(2), Q(2005000, 10**6), Q(107, 50), r3, last]
from math import isqrt

rhi = Q(isqrt(int(q_radius * 10**52)) + 1, 10**26)
assert rhi**2 > q_radius and 2 * rhi < edges[-1]
piPlus = Q(3141592653589793238462643384, 10**27)
assert arb(piPlus) > arb.pi()
l = rhi - x / 2
S = piPlus**3 / 6 * (2 * rhi**3 * l**4 - Q(12, 5) * rhi**2 * l**5 + rhi * l**6 - l**7 / 7)
for k, (a, b, off, n) in enumerate(zip(edges, edges[1:], [0, 4, 8, 11], [4, 4, 3, 3])):
    w = 2 * (x - a) / (b - a) - 1
    leg = [P([1]), w]
    while len(leg) < n:
        i = len(leg)
        leg.append(((2 * i - 1) * w * leg[-1] - (i - 1) * leg[-2]) / i)
    h = S + sum(q * z[i + off] for i, q in enumerate(leg))
    for U in A:
        h += (
            sum(U[i + off, j + off] * p * q for i, p in enumerate(leg) for j, q in enumerate(leg))
            / 2
        )
    for Y in BA[k:]:
        ones = Mat([[1] * Y.ncols()])
        h += (ones * Y * ones.transpose())[0, 0] / 6
    if k == 0:
        h += spots[0][7, 7] / 6
    assert 0 <= h.degree() <= 7
    D = [h]
    for i in range(K):
        D.append(D[-1].derivative() / (i + 1))
    # Polynomial extension is nonnegative beyond the cap endpoint
    # e^(-u)<=e^(-u(a)); D_K vanishes.
    M = arb(absolute(H[K], b)) * (-arb(u(a))).exp()
    assert not D[K]

    def prove(l, r, depth=0):
        mid = (l + r) / 2
        radius = arb((r - l) / 2)
        v = (-arb(u(mid))).exp()
        e = M
        for j in range(K - 1, 0, -1):
            e = e * radius + abs(arb(H[j](mid)) * v + arb(D[j](mid)))
        upper = e * radius + arb(H[0](mid)) * v + arb(h(mid))
        if upper < arb(-1) / 10**12:
            return 1, depth
        assert depth < 45, (k, l, r, upper)
        p, d = prove(l, mid, depth + 1)
        q, f = prove(mid, r, depth + 1)
        return p + q, max(d, f)

    print("shell", k, "Taylor-18 leaves, depth", prove(a, b), "D+g < -1e-12")
V = arb.pi() ** arb(Q(7, 2)) / arb(Q(9, 2)).gamma()
R = arb(q_radius).sqrt()
f = arb(Q(2805474856, 10**13))
MNEW = A
A = V * R**7 - arb(theta) - arb(g(0)) - arb(tail_loss)
B = (4 * arb.pi() / 7) ** arb(Q(7, 2)) * arb(gh(0))
assert A > 0 and B > 0
root = ((A * A + 4 * B * (1 - f)).sqrt() - A) / (2 * B)
print("positive root times V", root * V)
assert root * V < arb(goal) and goal == Q(63274791, 200000000)
from runpy import run_path
from itertools import combinations_with_replacement

p = run_path(str(base / "audit/peer.py"), run_name="alt")
trip = run_path(str(base / "audit/triples.py"), run_name="altt")
assert trip["cert"]["Bs"] == cert["B"]
print("independent triple count", sum(trip["verify"](j)[1] for j in (0, 1, 2)))
assert p["hs"] == [p["h"]([a.tolist() for a in f]) for f in BNEW]
for i, w in enumerate(offsets):
    p["hs"][i] += sum(2 * t * g for t, g in zip(w[:-1], p["L"])) / 3
assert p["coefficients"].__globals__["hs"] == p["hs"]
assert p["A"] == [r.tolist() for r in MNEW]
assert p["coefficients"].__globals__["A"] == [r.tolist() for r in MNEW]


def readH(i, j, k):
    if k == 4:
        return [Q(0), Q(0)]
    label = "%d%d%d" % (min(i, j), max(i, j), k)
    return [Q(v, 100000000000000) for v in cert["H"][label]]


for i, j, k in combinations_with_replacement(range(4), 3):
    # Expand all three H in independent edge squares and collect coefficients.
    B = [Q(0)] * 4
    sides = (i, j, k)
    for r in range(3):
        m = (r + 1) % 3
        n = (r + 2) % 3
        a, h = readH(sides[m], sides[n], sides[r])
        B[3] += a
        B[r] -= 2 * h
        B[m] += h
        B[n] += h
    assert not any(B)
print("SECOND_CANCELLATION_PASS")
print(
    "independent pair count",
    sum(
        p["verify"](i, j, k, readH(i, j, k))[3]
        for i, j in combinations_with_replacement(range(4), 2)
        for k in range(5)
    ),
)
print("SECOND_R140_PASS")
