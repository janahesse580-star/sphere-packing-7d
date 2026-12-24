"""Produce integer inputs and proposed Bareiss certificates, independently checked by kernel reduction."""

import json
from fractions import Fraction as Q
from pathlib import Path

root = Path(__file__).resolve().parents[2]
d = json.loads((root / "cert" / "coeff.json").read_text())
folder = root / "formal" / "SpherePacking7"
scale = 10**17


def integer(x):
    x = Q(x) * scale
    assert x.denominator == 1
    return x.numerator


def aug(A, u):
    return [[u[-1]] + u[:-1]] + [[u[i]] + r for i, r in enumerate(A)]


def data():
    for i, m in enumerate(d["A"]):
        if not i:
            m = aug(m, d["z"] + [2 * Q(d["theta"])])
        yield "A" + str(i), m
    for k, group in enumerate(d["B"]):
        for i, m in enumerate(group):
            if not i:
                m = aug(m, d["adjust"][k])
            yield "B" + str(k) + "_" + str(i), m
    for i, m in enumerate(d["spot"]):
        if not i:
            m = aug([r[:-1] for r in m[:-1]], m[-1])
            assert all(
                a[0] == b for a, b in zip(m[1:], [r[-1] for r in d["spot"][0][:-1]])
            )
        yield "M" + str(i), m


def chain(A):
    d = 1
    while A:
        assert A == list(map(list, zip(*A))) and A[0][0] > 0

        def div(z, d=d):
            assert z % d == 0
            return z // d

        B = [
            [div(A[0][0] * a - r[0] * b) for a, b in zip(r[1:], A[0][1:])]
            for r in A[1:]
        ]
        yield A, d
        d = A[0][0]
        A = B


def pack(A):
    v = [x for row in A for x in row]
    bits = max(abs(x).bit_length() for x in v) + 1
    code = sum((a + (1 << (bits - 1))) << (i * bits) for i, a in enumerate(v))
    return f"packed {len(A)} {bits} 0x{code:x}"


def vec(A):
    return "![" + ",\n    ".join("![" + ", ".join(map(str, r)) + "]" for r in A) + "]"


def matrix(name, m, lit=True):
    blocks = list(chain([[integer(x) for x in row] for row in m]))
    n = len(m)
    r = ""
    pds = []
    for k, (A, d) in enumerate(blocks):
        a = name if k == 0 else name + f"_s{k}"
        b = name + f"_s{k + 1}" if k < n - 1 else "(fun _ _ => 0)"
        r += (
            ("" if not k else "private ")
            + f"def {a} : ZMat {n - k} :=\n  "
            + (vec(A) if (lit and not k) else pack(A))
            + "\n\n"
        )
        pds.append(
            f"private theorem {a}_step : Step {a} {d} {b} := by decide +kernel\n"
        )
    r += "\n".join(pds)
    r += (
        f"\ntheorem {name}_pd : PD {name} :=\n  "
        + "".join(
            f"lift {name}" + (f"_s{k}" if k else "") + "_step (" for k in range(n)
        )
        + "empty _"
        + ")" * n
        + "\n\n"
    )
    return r


def mk(name, items, lit=True):
    out = """module

public import SpherePacking7.Schur

/-! R140 integer data in units of 10⁻¹⁷. The optional augmentation is moved
to index zero. Each pivot has a separate exact Schur equality. -/

@[expose] public section
namespace SpherePacking7.R140
open Schur

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

"""
    for nm, items1 in items:
        out += matrix(nm, items1, lit)
    out += "end SpherePacking7.R140\n"
    (folder / (name + ".lean")).write_text(out, encoding="utf8", newline="\n")
    print(name, len(out))


if __name__ == "__main__":
    items = list(data())
    for i in range(0, 15, 3):
        mk("R140A" + str(i // 3), items[i : i + 3])
    for k in range(3):
        mk("R140B" + str(k), [(n, v) for n, v in items if n.startswith("B" + str(k))])
    mk("R140M", items[-7:])
