"""Three-point polynomial constructed independently from normalized harmonics."""

from flint import fmpq as F, fmpq_mpoly_ctx
from pathlib import Path
from itertools import permutations
import json

if not __debug__:
    raise RuntimeError
root = Path(__file__).resolve().parent
cert = json.loads((root.parent / "cert/coeff.json").read_bytes())
cert["Bs"] = cert["B"]
cert["degs"] = [10, 10, 6]
ctx = fmpq_mpoly_ctx.get(("a", "b", "c"))
a, b, c = abc = ctx.gens()
one = 1 + a * 0


def orth(n, t, r2, k):
    # r^k C_k^{(n-2)/2}(t/r) / C_k^{(n-2)/2}(1) in homogeneous form
    v = [one, t]
    while len(v) <= k:
        j = len(v) - 1
        v.append(((2 * j + n - 2) * t * v[-1] - j * r2 * v[-2]) / F(j + n - 2))
    return v


deg = cert["degs"]
assert deg == [10, 10, 6]


def symmetrized(q):
    f = sum(q.compose(*perm) for perm in permutations(abc)) / F(6)
    assert f.compose(b, a, c) == f and f.compose(a, c, b) == f
    return f


def build(B, n):
    assert len(B) == n + 1
    V = orth(6, c - a * b, (1 - a * a) * (1 - b * b), n)
    L = orth(3, a, one, n)
    K = orth(3, b, one, n)
    H = 0
    for k, W in enumerate(B):
        assert len(W) == n + 1 - k and all(len(row) == len(W) for row in W)
        H += V[k] * sum(F(v) * L[i] * K[j] for i, row in enumerate(W) for j, v in enumerate(row))
    ans = symmetrized(H)
    assert max(ans.degrees()) <= n
    return ans


p0, p1, p2 = map(build, cert["Bs"], deg)
shells = [p0 + p1 + p2, p1 + p2, p2]
det = 1 + 2 * a * b * c - a * a - b * b - c * c
U = [1 - 2 / F(2005000, 10**6) ** 2, 1 - 2 / F(107, 50) ** 2, 1 - 2 / F(2355000, 10**6) ** 2]
