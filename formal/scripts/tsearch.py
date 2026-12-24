"""Untrusted generator of finite subdivisions for the triple inequality.

The verifier replays all branches from the verified top-level data. This file
does not supply assumptions to Lean. Every comparison is in the kernel.
"""

import collections
import json
import sys
import time
from fractions import Fraction
from functools import lru_cache
from itertools import product

import tbase as t
import twords

B = 2**94
S = 2**80
F = t.F
half = F(1, 2)
R = F(3, 25)
C = F(987, 12000)
cubic = t.ct["cubic"]
out = t.p / "tmp" / "ttree"
out.mkdir(parents=True, exist_ok=True)


@lru_cache(maxsize=None)
def table(n):
    N = (n + 1) ** 3
    ones = ((1 << (N * 128)) - 1) // ((1 << 128) - 1)
    low = ones * ((1 << 126) - 1)
    hi = ones * (1 << 126)
    masks = []
    for i in range(3):
        k = 128 * (n + 1) ** (2 - i)
        mask = ((1 << (128 * N)) - 1) // ((1 << (k * (n + 1))) - 1) * ((1 << k) - 1)
        masks.append((k, mask))
    return N, ones, low, hi, masks


def cut(n, x, axis):
    N, ones, mask, h, m = table(n)
    k, plane = m[axis]
    L = x & plane
    H = x & (plane << (k * n))
    for i in range(1, n + 1):
        x = ((x + (x >> k) + ones) >> 1) & mask
        L |= (x & plane) << (k * i)
        H |= x & (plane << ((n - i) * k))
    return L, H


def fields(n, x):
    v = x.to_bytes(16 * table(n)[0], "little")
    return [int.from_bytes(v[i : i + 16], "little") for i in range(0, len(v), 16)]


def below(n, x, v):
    N, ones, low, hi, _ = table(n)
    return not ((x + low - ones * v) & hi)


def dual(n, M, G):
    ms, gs = fields(n, M), fields(n, G)
    a, b = 0, 1
    for m, g in zip(ms, gs):
        if m > B:
            if g >= B:
                return None
            if (m - B) * b > a * (B - g):
                a, b = m - B, B - g
    u, v = 1, 0
    for m, g in zip(ms, gs):
        if g > B and (B - m) * v < u * (g - B):
            u, v = B - m, g - B
    if a * v > u * b:
        return None
    # Choose a small integer pair inside the feasible interval.
    for i in range(29):
        den = 2**i
        num = (a * den + b - 1) // b
        if num * v <= u * den and num.bit_length() <= 28:
            assert max(ms) < 2**96 and max(gs) < 2**96
            assert below(n, M * den + G * num, (den + num) * B)
            return ["D", den, num]
    for i in (2**24, 2**27):
        z = Fraction(a, b).limit_denominator(i)
        num, den = z.numerator, z.denominator
        if num.bit_length() <= 28 and num * v <= u * den and num * b >= a * den:
            assert (
                max(ms) < 2**96
                and max(gs) < 2**96
                and below(n, M * den + G * num, (den + num) * B)
            )
            return ["D", den, num]
    raise ArithmeticError((a, b, u, v))


def env(s, box):
    gaps = [max(F(0), l - half) for l, r in box]
    below = sum(max(F(0), half - r) for l, r in box)
    h = sum(r - half for l, r in box)
    x = max(sum(gaps), 2 * max(gaps), 2 * min(gaps) + [0, F(1, 400), F(7, 100)][s])
    M = min(R - (sum(gaps) + below) / 2, R + h / 2 - x)
    Y = max(below, x - h)
    q = 6 + 2 * h
    if M <= 0:
        return M, True
    assert q > 0
    return M, M * q <= Y * Y


def decide(n, s, box, M, G):
    if box[0][0] > box[1][1]:
        return ["X"]
    if box[1][0] > box[2][1]:
        return ["Y"]
    if below(n, G, B - 1):
        return ["I"]
    A, zero = env(s, box)
    if zero:
        if below(n, M, B):
            return ["Z"]
        return dual(n, M, G)
    if not below(n, M, B - 1):
        return None
    d = min(t.det(*p) for p in product(*box))
    if d <= 0:
        return None
    v = B - max(fields(n, M))
    lhs = F(v, S) ** 2 * d
    if lhs >= (C * A**5) ** 2:
        return ["V", v]
    if lhs >= (C * cubic(s, box)) ** 2:
        return ["F", v]
    return None


def root(s, r, i, j, k):
    name = f"{s}{i}{j}{k}"
    start = time.perf_counter()
    idx, box, M, G = t.top(s, r)
    n = t.deg[s]
    stats = collections.Counter()
    stats["maxdepth"] = 0

    def loop(box, M, G, depth):
        stats["maxdepth"] = max(depth, stats["maxdepth"])
        a = decide(n, s, box, M, G)
        if a is not None:
            stats[a[0]] += 1
            return a
        if depth >= 86 or stats["split"] > 100000:
            raise RuntimeError((name, stats, box))
        axis = max(
            range(3), key=lambda q: (box[q][1] - box[q][0]) * (1 if q == 2 else 2)
        )
        l, h = box[axis]
        mid = (l + h) / 2
        stats["split"] += 1
        result = [axis]
        for interval, m, g in zip(
            ((l, mid), (mid, h)), cut(n, M, axis), cut(n, G, axis)
        ):
            b = box.copy()
            b[axis] = interval
            result.append(loop(b, m, g, depth + 1))
        return result

    plan = loop(box, M, G, 0)
    info = dict(name=name, stats=dict(stats), tree=plan)
    (out / (name + ".json")).write_text(
        json.dumps(info, separators=(",", ":")), encoding="utf8"
    )
    print(name, round(time.perf_counter() - start, 3), dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    st = collections.Counter()
    sel = set(map(int, sys.argv[1:]))
    for index, params in enumerate(twords.samples()):
        if not sel or index in sel:
            st.update(root(*params))
    print("sum", dict(st))
