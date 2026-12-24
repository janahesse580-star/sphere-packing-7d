"""Propose double-cap certificates using a positive radial series and affine minorants."""

import collections
import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from flint import fmpq as F
from pbase import bias as B
from pbase import factor as S
from pbase import out

Q = F(81, 50)
PI = F(3141592653589793238, 10**18)
E = [F(2), F(401, 200), F(107, 50), F(471, 200), F(1273, 500)]


@lru_cache(maxsize=None)
def table(d):
    N = prod(n + 1 for n in d)
    ones = ((1 << (N * 128)) - 1) // ((1 << 128) - 1)
    low = ones * ((1 << 126) - 1)
    hi = ones * (1 << 126)
    masks = []
    for i, n in enumerate(d):
        k = 128 * prod(a + 1 for a in d[i + 1 :])
        mask = ((1 << (N * 128)) - 1) // ((1 << (k * (n + 1))) - 1) * ((1 << k) - 1)
        masks.append((k, mask))
    return N, ones, low, hi, masks, tuple(product(*(range(n + 1) for n in d)))


def cut(d, x, axis):
    N, ones, mask, h, m, _ = table(d)
    k, plane = m[axis]
    n = d[axis]
    L = x & plane
    H = x & (plane << (k * n))
    for i in range(1, n + 1):
        x = ((x + (x >> k) + ones) >> 1) & mask
        L |= (x & plane) << (k * i)
        H |= x & (plane << ((n - i) * k))
    return L, H


def fields(d, x):
    v = x.to_bytes(16 * table(d)[0], "little")
    return [int.from_bytes(v[i : i + 16], "little") for i in range(0, len(v), 16)]


def below(d, x, v):
    N, ones, low, hi, _, _ = table(d)
    return not ((x + low - ones * v) & hi)


def dual(ms, gs, vs):
    a, c = 0, 1
    for m, g, v in zip(ms, gs, vs):
        if m > v:
            if g >= B:
                return None
            if (m - v) * c > a * (B - g):
                a, c = m - v, B - g
    if not a:
        return [1, 0]
    u, w = 1, 0
    for m, g, v in zip(ms, gs, vs):
        if g > B and (v - m) * w < u * (g - B):
            u, w = v - m, g - B
    if a * w > u * c:
        return None
    for i in range(29):
        den = 2**i
        num = (a * den + c - 1) // c
        if num * w <= u * den and num <= 2**28:
            return [den, num]
    for i in (2**24, 2**28):
        z = Fraction(a, c).limit_denominator(i)
        num, den = z.numerator, z.denominator
        if num <= 2**28 and num * w <= u * den and num * c >= a * den:
            return [den, num]
    raise RuntimeError((a, c, u, w))


def W(d, e, u):
    return Q - (d * d + e * e - 2 * u * d * e) / (4 * (1 - u * u))


def fl(x):
    return int(x.floor())


def sector(h, w, n):
    A = Q - h * h
    c = F(8, 105) * PI**2 / Q * h * w**4
    # independent positive lower multiplier, checked by a square
    z = c * c * w / A
    lo = isqrt(fl(z * S * S))
    mult = F(lo, S)
    y = w / A
    r = w / Q
    D = t = F(1)
    J = F(0)
    a = F(1, 9)
    g = F(1)
    e = F(0)
    for i in range(1, n + 1):
        t = t * y * (2 * i - 1) / (2 * i)
        D = D * r + t
        J = J * r + i * t
        a += D / (2 * i + 9)
        g += D
        e += J / (2 * i + 9)
    return mult * a, mult * (Q / (h * A) * a + 2 * h / A * e), mult * g / (2 * w), lo


def candidates(d, bounds, ms, gs):
    (a, h), (c, k), (p, q) = bounds
    if p <= -1 or q >= 1 or max(h, k) ** 2 >= 4 * Q:
        return
    if q * max(h, k) >= 2:
        return
    vertices = [(x, y, z, W(x, y, z)) for x, y, z in product(*bounds)]
    if min(v[3] for v in vertices) <= 0:
        return
    x, y, u = [(l + r) / 2 for l, r in bounds]
    w = W(x, y, u)
    l0 = (x - u * y) / (2 * (1 - u * u))
    r0 = (y - u * x) / (2 * (1 - u * u))
    grid = table(d)[-1]
    for n in (0, 2, 5, 10, 18, 30, 48, 72):
        A, X, G, lo = sector(x / 2, w, n)
        H, Y, T, hi = sector(y / 2, w, n)
        D = G + T
        U = X / 2 - D * l0
        V = Y / 2 - D * r0
        Z = D * 2 * l0 * r0
        # Use nonnegative slopes in reversed distance indices, forward angle.
        sx = max(0, fl(-S * U * (h - a) / d[0]))
        sy = max(0, fl(-S * V * (k - c) / d[1]))
        sz = max(0, fl(S * Z * (q - p) / d[2]))
        slopes = [sx, sy, sz]
        intercept = B + min(
            fl(S * (A + H + X * (l - x) / 2 + Y * (r - y) / 2 + D * (w0 - w)))
            - (0 if l == h else sx * d[0])
            - (0 if r == k else sy * d[1])
            - (0 if z == p else sz * d[2])
            for l, r, z, w0 in vertices
        )
        if not (
            0 <= intercept and intercept + sum(g * f for g, f in zip(d, slopes)) < 2**96
        ):
            continue

        def line(i, j, r):
            return intercept + sx * (d[0] - i) + sy * (d[1] - j) + sz * r

        ok = True
        for ix in [0, d[2], len(ms) - 1, len(ms) - 1 - d[2]]:
            if gs[ix] >= B and ms[ix] > line(*grid[ix]):
                ok = False
                break
        if ok:
            ans = dual(ms, gs, [line(*c) for c in grid])
            if ans:
                yield ["A", n, lo, hi, intercept, sx, sy, sz, *ans]
                return
        # stop if the next terms are immaterial
        if n >= 10 and max(w / (Q - (x / 2) ** 2), w / (Q - (y / 2) ** 2)) ** n < F(
            1, 10**13
        ):
            return


def decide(code, d, box, M, G):
    k = int(code[2])
    if below(d, M, B):
        return ["Z"]
    if below(d, G, B - 1):
        return ["I"]
    (a, h), (c, r), (p, q) = box
    if k < 4 and a * a + c * c - 2 * q * a * c > E[k + 1] ** 2:
        return ["O"]
    m = fields(d, M)
    g = fields(d, G)
    u = dual(m, g, [B] * len(m))
    if u:
        return ["D", *u]
    return next(candidates(d, box, m, g), None)


def root(code):
    t = time.perf_counter()
    vals = json.loads((out / (code + ".net")).read_text())
    d = tuple(vals["degs"])
    M, G = [int(vals[k], 16) for k in ["mm", "gg"]]
    box = [tuple(F(u) for u in h) for h in vals["box"]]
    stats = collections.Counter()

    def walk(box, M, G, dep):
        stats["maxdepth"] = max(dep, stats["maxdepth"])
        v = decide(code, d, box, M, G)
        if v:
            stats[v[0] + (str(v[1]) if v[0] == "A" else "")] += 1
            return v
        if dep > 68 or stats["split"] > 40000:
            raise ArithmeticError((code, stats, box, max(fields(d, M)) - B))
        axis = max(
            range(3), key=lambda i: (box[i][1] - box[i][0]) * (1 if i == 2 else 2)
        )
        l, h = box[axis]
        mid = (l + h) / 2
        stats["split"] += 1
        result = [axis]
        for interval, m, g in zip(
            ((l, mid), (mid, h)), cut(d, M, axis), cut(d, G, axis)
        ):
            b = box.copy()
            b[axis] = interval
            result.append(walk(b, m, g, dep + 1))
        return result

    plan = walk(box, M, G, 0)
    val = dict(code=code, stats=dict(stats), tree=plan)
    (out / (code + ".json")).write_text(
        json.dumps(val, separators=(",", ":")), encoding="utf8"
    )
    print(code, round(time.perf_counter() - t, 2), dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    agg = collections.Counter()
    for code in sys.argv[1:] or json.loads((out / "names.json").read_text()):
        agg.update(root(code))
    print("total", dict(agg))
