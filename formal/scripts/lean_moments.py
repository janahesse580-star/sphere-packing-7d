from collections import defaultdict
from fractions import Fraction as F
from math import comb
from pathlib import Path

root = Path(__file__).resolve().parents[2]
target = root / "formal" / "SpherePacking7" / "TriMoments.lean"
r = {(2, 0): 2, (0, 2): 2, (1, 1): 2, (1, 0): -2, (0, 1): -2, (0, 0): F(2, 3)}


def mul(p, q):
    w = defaultdict(F)
    for (i, j), a in p.items():
        for (k, t), b in q.items():
            w[i + k, j + t] += a * b
    return w


def num(a):
    return "(" + str(a) + ")"


def xp(p):
    return (
        "("
        + " + ".join(
            num(a) + (f"*x^{i}" if i else "") for i, a in sorted(p.items()) if a
        )
        + ")"
    )


def terms(p):
    return [(num(a) if type(a) != str else a, i) for i, a in sorted(p.items()) if a]


def expr(p, t):
    return " +\n    ".join(a + f"*{t}^{i}" for a, i in terms(p))


def step(p):
    v = [f"((h.pow {i}).const_mul {a})" for a, i in terms(p)]
    l = v[0]
    for t in v[1:]:
        l = "(" + l + ".add\n      " + t + ")"
    return l


s = """module

public import SpherePacking7.CubicIntegral

/-! Exact simplex moments through order three. The displayed antiderivatives
are checked by differentiation, including all normalizations. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Real

set_option maxHeartbeats 2400000

def deviationSq (x y z : ℝ) := (x-1/3)^2 + (y-1/3)^2 + (z-1/3)^2

theorem tri_const (a : ℝ) : tri 1 (fun _ _ _ => a) = a/2 := by
  simp only [tri,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,integral_id]
  simp
  ring

"""
p = {(0, 0): F(1)}
for k, ans in enumerate(["1/6", "2/45", "29/1890"], 1):
    p = mul(p, r)
    rows = defaultdict(dict)
    out = defaultdict(F)
    for (i, j), v in p.items():
        u = v / (j + 1)
        rows[j + 1][i] = u
        for h in range(j + 2):
            out[i + h + 1] += u * comb(j + 1, h) * (-1) ** h / (i + h + 1)
    assert sum(out.values()) == F(ans) / 2
    inner = {i: xp(a) for i, a in rows.items()}
    s += f"""private def row{k} (x y : ℝ) :=
    {expr(inner, "y")}

private def total{k} (x : ℝ) :=
    {expr(out, "x")}

private theorem row{k}_deriv (x y : ℝ) :
    HasDerivAt (row{k} x) ((deviationSq x y (1-x-y))^{k}) y := by
  have h := hasDerivAt_id' y
  unfold row{k} deviationSq
  convert {step(inner)} using 1
  norm_num
  ring

private theorem total{k}_deriv (x : ℝ) :
    HasDerivAt total{k} (row{k} x (1-x) - row{k} x 0) x := by
  have h := hasDerivAt_id' x
  unfold row{k} total{k}
  convert {step(out)} using 1
  norm_num
  ring

theorem moment{k} : 2 * tri 1 (fun x y z => (deviationSq x y z)^{k}) = {ans} := by
  have hi (x : ℝ) : (∫ y in (0:ℝ)..1-x, deviationSq x y (1-x-y)^{k}) =
      row{k} x (1-x) - row{k} x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => row{k}_deriv x y)
      ((by unfold deviationSq;fun_prop : Continuous (fun y : ℝ => deviationSq x y (1-x-y)^{k})).intervalIntegrable _ _)
  unfold tri
  simp_rw [hi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => total{k}_deriv x)
    ((by unfold row{k};fun_prop : Continuous (fun x : ℝ => row{k} x (1-x) - row{k} x 0)).intervalIntegrable _ _)]
  norm_num [total{k}]

"""
s += "end SpherePacking7.Triple\n"
target.write_text(s, encoding="utf8", newline="\n")
