module

public import SpherePacking7.LensRadial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A weighted arithmetic-geometric mean inequality for the supporting planes, proved directly by log concavity. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

variable {x a b z : ℝ} {n j : ℕ}

theorem log_support (hz : 0 < z) (ha : 0 < a) :
    z * (log a - log z) ≤ a - z := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hz)) hz.le
  rwa [log_div ha.ne' hz.ne',mul_sub z (a/z),mul_div_cancel₀ _ hz.ne',mul_one] at h

theorem mean (hj : j ≤ n) (hz : 0 < z) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b)
    (h : z^(2*n+9) ≤ x^2*a^4*b^(2*j)) :
    1 + (2*n+9:ℝ)/2 * (z-1) - 2*(a-1) - j*(b-1) ≤ x := by
  have hm := Real.log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at hm
  push_cast at hm
  have h₁ := log_support hz (show (0:ℝ) < 1 by norm_num)
  rw [log_one] at h₁
  have hw : 0 ≤ 3+2*((n:ℝ)-j) := by
    have he : (j:ℝ) ≤ n := by exact_mod_cast hj
    linarith
  have hu := mul_le_mul_of_nonneg_left hm hz.le
  have hc := mul_le_mul_of_nonneg_left (log_support hz hb) (Nat.cast_nonneg (α:=ℝ) j)
  have hd := mul_le_mul_of_nonneg_left h₁ hw
  linarith only [hu,hc,hd,log_support hz ha,log_support hz hx]

end SpherePacking7.Lens
