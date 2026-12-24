"""Generate the exact coefficient lists. The Lean file proves the identities independently."""

import sys
from fractions import Fraction as F
from pathlib import Path

src = Path(__file__).resolve()
root = src.parents[2]
sys.path.insert(0, str(root))
from checks.counts import add, cases, mul, scale

out = """module

public import SpherePacking7.CodeBound

/-! Four exact polynomial certificates. Generated coefficients are untrusted
inputs. Expansion, positivity, signs and integer cutoffs are all proved here. -/

@[expose] public noncomputable section

open Set
open scoped Classical
namespace SpherePacking7
open Harmonic

namespace Code

"""
for l, (length, flag, roots, N) in enumerate(cases + [("2.546", 1, cases[2][2], 1066)]):
    m = "₁₂₃₄"[l]
    s = 1 - 2 / F(length) ** 2
    p = [-s, F(1)]
    if flag:
        p = mul(p, -1)
    for r in roots:
        p = mul(mul(p, F(r, 100000)), F(r, 100000))
    v = [[F(1)], [F(0), F(1)]]
    for j in range(1, len(p) - 1):
        v.append(
            scale(F(1, j + 5), add([F(0)] + scale(2 * j + 5, v[-1]), scale(-j, v[-2])))
        )
    rem = p.copy()
    c = [None] * len(v)
    for j in reversed(range(len(v))):
        c[j] = rem[j] / v[j][j]
        rem = add(rem, scale(-c[j], v[j]))
    assert not any(rem) and min(c) > 0 and int(sum(p) / c[0]) == N
    f = f"(u - (1 - 2/E{m}^2))"
    if flag:
        f += " * (1+u)"
    for r in roots:
        f += " * (u - (" + str(r) + ":ℝ)/100000)^2"
    terms = " +\n      ".join(f"({c[j]}:ℝ) * P 7 {j} u" for j in range(1, len(c)))
    pos = f"(positive_P 1).scale (show (0:ℝ) ≤ {c[1]} by norm_num)"
    for j in range(2, len(c)):
        pos = f"({pos}).add\n    ((positive_P {j}).scale (show (0:ℝ) ≤ {c[j]} by norm_num))"
    sign = "(sub_nonpos.mpr hi)"
    if flag:
        sign = f"(mul_nonpos_of_nonpos_of_nonneg {sign} (by linarith : 0 ≤ 1+u))"
    for r in roots:
        sign = f"(mul_nonpos_of_nonpos_of_nonneg {sign}\n      (sq_nonneg _))"
    out += f"""def poly{m} (u : ℝ) := {f}

set_option maxHeartbeats 3500000 in
theorem pos{m} : Positive (fun u => poly{m} u - ({c[0]}:ℝ)) := by
  have he : (fun u => poly{m} u - ({c[0]}:ℝ)) =
      (fun u => {terms}) := by
    funext u
    norm_num [poly{m}, E{m}, P, gegen, c, d]
    ring
  rw [he]
  exact {pos}

theorem sign{m} (u : ℝ) (lo : -1 ≤ u) (hi : u ≤ 1 - 2/E{m}^2) : poly{m} u ≤ 0 :=
  {sign}

theorem count{m} {{X : Set Space}} (hX : IsPacking X) {{x : Space}} (hx : x ∈ X) :
    (near hX x E{m}).card ≤ {N} :=
  count (c:={c[0]}) (f:=poly{m}) (by norm_num [E{m}, E₄]) (by norm_num)
    pos{m} sign{m} (by norm_num [poly{m}, E{m}]) hX hx

"""
out = out.replace("sign₂ (u : ℝ) (lo", "sign₂ (u : ℝ) (_lo").replace(
    "norm_num [E₄, E₄]", "exact le_rfl"
)
out += """end Code

theorem nb_card {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (nb hX x).card ≤ 2000 :=
  (Code.count₄ hX hx).trans (by decide)

end SpherePacking7
"""
(root / "formal" / "SpherePacking7" / "Counts.lean").write_text(
    out, encoding="utf-8", newline="\n"
)
