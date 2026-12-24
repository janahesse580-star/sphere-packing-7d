import itertools
import json
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

root = Path(__file__).resolve().parents[2]
folder = root / "formal" / "SpherePacking7"
d = json.loads((root / "cert/coeff.json").read_bytes())
c = list(map(Q, d["c"]))


def rows():
    for j in range(24):
        p = [Q(1)]
        for i in range(1, j + 1):
            p += [p[-1] * Q(-4 * (j + 1 - i), i * (2 * i + 5))]
        yield p


L = list(rows())
D = lcm(*(v.denominator for l in L for v in l))
cd = 10**16
assert all(cd * t == (cd * t).numerator for t in c)


def coef(dual):
    return [
        int(
            D
            * cd
            * sum(
                c[j] * (-1 if dual and j % 2 else 1) * p[i]
                for j, p in enumerate(L)
                if i < len(p)
            )
        )
        for i in range(24)
    ]


def mkRows():
    h = """module

public import SpherePacking7.IntPoly

/-! R140 polynomial inputs. Integer recurrence and summation equalities
are checked in the kernel independently of how the rows were obtained. -/

@[expose] public section
namespace SpherePacking7.Spectral
open IntPoly

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

"""
    h += "def denL : ℤ := " + str(D) + "\ndef denC : ℤ := 10^16\n\n"
    h += (
        "def cInt : ℕ → ℤ\n"
        + "".join(f"  | {k} => {int(x * cd)}\n" for k, x in enumerate(c))
        + "  | _ => 0\n\n"
    )
    h += (
        "def rowL : ℕ → Coeff\n"
        + "".join(
            f"  | {k} => " + str([int(x * D) for x in r]) + "\n"
            for k, r in enumerate(L)
        )
        + "  | _ => []\n\n"
    )
    h += (
        "def plain : Coeff := "
        + str(coef(False))
        + "\n\ndef dual : Coeff := "
        + str(coef(True))
        + "\n\n"
    )
    h += """def signed (q : Bool) (k : ℕ) : ℤ := if q then (-1)^k * cInt k else cInt k

def combined (q : Bool) : ℕ → Coeff
  | 0 => []
  | n+1 => IntPoly.add (combined q n) (IntPoly.scale (signed q n) (rowL n))

theorem certified_recurrence : ∀ i : Fin 23,
    IntPoly.scale (2*(i.val:ℤ)+7) (rowL (i.val+1)) =
      comb i.val (rowL i.val) (rowL (i.val-1)) := by decide +kernel

theorem certified_plain : combined false 24 = plain := by decide +kernel
theorem certified_dual : combined true 24 = dual := by decide +kernel

end SpherePacking7.Spectral
"""
    (folder / "LagData.lean").write_text(h, encoding="utf8", newline="\n")


def subdiv(poly, start):
    def co(l, b, h):
        row = []
        for x in reversed(poly):
            row = [x * h ** len(row)] + [b * t for t in row]
            for i in range(len(row) - 1):
                row[i] += l * row[i + 1] // b
        return row

    def go(l, b, h, dep=0):
        row = co(l, b, h)
        if min(itertools.accumulate(row)) > 0:
            return [(l, b, h)]
        assert dep < 60
        return go(l * 2, b, h * 2, dep + 1) + go(l * 2 + b, b, h * 2, dep + 1)

    assert min(co(64, 1, 1)) > 0
    den = start.denominator
    return go(start.numerator, 64 * den - start.numerator, den)


def signproof(tag, seq, start, source):
    leaves = subdiv(seq, start)
    den = max(z for _, _, z in leaves)
    leaves = [(l * (den // z), w * (den // z)) for l, w, z in leaves]
    first = leaves[0][0]
    last = 64 * den
    chunks = [leaves[k : k + 5] for k in range(0, len(leaves), 5)]
    out = """module

public import SpherePacking7.Strips
public import SpherePacking7.LagData

/-! Exact sign on a closed half-line. Small strips share their endpoints.
On [64,∞) all the translated coefficients are strictly positive. -/

@[expose] public section
namespace SpherePacking7.Spectral
open IntPoly
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

"""
    out += f"def cert{tag} := {source}\n\n"
    for k, li in enumerate(chunks):
        l = li[0][0]
        h = sum(li[-1])
        widths = [w for _, w in li]
        out += f"private theorem part{k} : Good cert{tag} {den} {l} {h} :=\n  verify (by decide) {widths} (by decide +kernel)\n\n"
    out += (
        f"private theorem bounded : Good cert{tag} {den} {first} {last} :=\n  "
        + "".join(f"join part{j} (" for j in range(len(chunks) - 1))
        + f"part{len(chunks) - 1}"
        + ")" * (len(chunks) - 1)
        + "\n\n"
    )
    out += f"""theorem sign{tag} (x : ℝ) (hx : {start} ≤ x) : 0 < value cert{tag} x := by
  rcases le_total x 64 with h|h
  · apply bounded
    · push_cast
      linarith
    · push_cast
      linarith
  · exact ray (a:=64) (by decide +kernel) (by decide +kernel) x (by push_cast; exact h)

end SpherePacking7.Spectral
"""
    (folder / f"Sign{tag}.lean").write_text(out, encoding="utf8", newline="\n")
    print(tag, len(leaves), len(chunks), den)


if __name__ == "__main__":
    mkRows()
    signproof(
        "Plain", [-x for x in coef(False)], Q(567, 50), "IntPoly.scale (-1) plain"
    )
    signproof("Dual", coef(True), Q(0), "dual")
