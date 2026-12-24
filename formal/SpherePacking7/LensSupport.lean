module

public import SpherePacking7.LensMoment

/-! An affine lower estimate valid at all positive residual widths. The multiplier may be rounded down, even if the affine approximation changes sign. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def weighted (h w : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), moment (w/Q) (w/chord h) j / (2*j+9:ℝ)
def rise (t v : ℝ) (n : ℕ) :=
  Q/(t*chord t) * polynomial t v n + 2*t/chord t * weighted t v n
def climb (t v : ℝ) (n : ℕ) := blockSum (v/Q) (v/chord t) n / (2*v)
def approximation (t v h w : ℝ) (n : ℕ) :=
  polynomial t v n + rise t v n*(h-t) + climb t v n*(w-v)

variable {h t w v c : ℝ}

theorem approximation_eq (t v h w : ℝ) (n : ℕ) (hv : 0 < v) :
    approximation t v h w n = ∑ j ∈ Finset.range (n+1), dterm t v h w j / (2*j+9:ℝ) := by
  unfold approximation rise climb polynomial weighted blockSum
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : 0 < 2*(j:ℝ)+9 := by positivity
  unfold dterm
  field_simp
  ring

theorem climb_nonneg (rt : InRange t) (hv : 0 < v) (n : ℕ) :
    0 ≤ climb t v n := by
  unfold climb blockSum
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    diag_nonneg (div_nonneg hv.le Q_pos.le) (div_nonneg hv.le rt.chord_pos.le) _)
    (by positivity)

theorem polynomial_nonneg (rh : InRange h) (hw : 0 < w) (n : ℕ) :
    0 ≤ polynomial h w n := by
  unfold polynomial
  exact Finset.sum_nonneg fun _ _ => div_nonneg
    (diag_nonneg (div_nonneg hw.le Q_pos.le) (div_nonneg hw.le rh.chord_pos.le) _)
    (by positivity)

theorem affine_lower (rt : InRange t) (rh : InRange h) (hv : 0 < v) (hw : 0 < w)
    (n : ℕ) :
    unitCost t v * approximation t v h w n ≤ unitCost h w * polynomial h w n := by
  rw [approximation_eq t v h w n hv,polynomial,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (diagonal_support rt rh hv hw i) (by positivity)

theorem affine_rounded (rt : InRange t) (rh : InRange h) (hv : 0 < v) (hw : 0 < w)
    (hc : 0 ≤ c) (he : c ≤ unitCost t v) (n : ℕ) :
    c * approximation t v h w n ≤ unitCost h w * polynomial h w n := by
  rcases le_total 0 (approximation t v h w n) with ha|ha
  · exact (mul_le_mul_of_nonneg_right he ha).trans (affine_lower rt rh hv hw n)
  · exact (mul_nonpos_of_nonneg_of_nonpos hc ha).trans
      (mul_nonneg (unitCost_pos rh hw).le (polynomial_nonneg rh hw n))

def lowerSquare (t v : ℝ) :=
  (8*Comparison.piLo^2/105/Q*t*v^4)^2 * v / chord t

theorem lowerSquare_le (rt : InRange t) (hv : 0 < v) :
    lowerSquare t v ≤ unitCost t v ^ 2 := by
  have hπ : 0 ≤ Comparison.piLo := by unfold Comparison.piLo; positivity
  have hp := rt.pos
  have ha := rt.chord_pos
  have hq := Q_pos
  calc
    _ ≤ (8*π^2/105/Q*t*v^4)^2 * v / chord t := by
      unfold lowerSquare
      gcongr
      exact Comparison.pi_bounds.1
    _ = _ := by
      unfold unitCost amp omega5
      rw [mul_pow (_ * (√v)^9),mul_pow (_ / _),← pow_mul (√v) 9,
        mul_comm (9:ℕ),pow_mul,sq_sqrt hv.le,div_pow t,mul_pow (7*Q),sq_sqrt ha.le]
      ring

theorem rounded_le (rt : InRange t) (hv : 0 < v) (he : c^2 ≤ lowerSquare t v) :
    c ≤ unitCost t v :=
  le_of_sq_le_sq (he.trans (lowerSquare_le rt hv)) (unitCost_pos rt hv).le

end SpherePacking7.Lens
