module

public import SpherePacking7.LensBinomial

/-! Homogeneous diagonals of the product series and a finite triangle bound for the radial integrand. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def diag (x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => x * diag x y n + central (n+1) * y^(n+1)

def blockSum (x y : ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), diag x y j

variable {x y h z : ℝ}

theorem diag_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) : 0 ≤ diag x y n := by
  induction n with
  | zero => rw [diag];norm_num
  | succ n ih =>
    rw [diag]
    have := central_pos (n+1)
    positivity

theorem diag_hom (x y v : ℝ) (n : ℕ) :
    diag (v*x) (v*y) n = v^n * diag x y n := by
  induction n with
  | zero => simp [diag]
  | succ n ih =>
    rw [diag,ih,diag,mul_pow,pow_succ v]
    ring

theorem block_identity (x y : ℝ) (n : ℕ) :
    (1-x)*blockSum x y n = invSum y n - x*diag x y n := by
  induction n with
  | zero => simp [blockSum,invSum,diag,central]
  | succ n ih =>
    have hh : blockSum x y (n+1) = blockSum x y n + diag x y (n+1) := Finset.sum_range_succ _ _
    have he : invSum y (n+1) = invSum y n + central (n+1)*y^(n+1) := Finset.sum_range_succ _ _
    rw [hh,he,mul_add,ih,diag]
    ring

theorem block_le (hz : 0 ≤ z) (ha : 0 < chord h) (hw : 0 ≤ strip h z) (n : ℕ) :
    z * (h^2+z^2) * blockSum (strip h z/Q) (strip h z/chord h) n ≤ Q*√(chord h) := by
  let w := strip h z
  have he : h^2 + z^2 = Q * (1-w/Q) := by
    have hh := Q_pos
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hh.ne']
    unfold w strip chord;ring
  rw [he,show z * (Q*(1-w/Q)) * blockSum (w/Q) (w/chord h) n =
    Q * (z*((1-w/Q)*blockSum (w/Q) (w/chord h) n)) by ring,block_identity]
  have ht := diag_nonneg (div_nonneg hw Q_pos.le) (div_nonneg hw ha.le) n
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg (div_nonneg hw Q_pos.le) ht)) hz).trans
    (invSum_le ha hz (sub_nonneg.mp hw) n)) Q_pos.le

def amp (h : ℝ) := h / (7*Q*√(chord h))
def integrand (h z : ℝ) (j : ℕ) :=
  amp h * z * (√(strip h z))^7 * diag (strip h z/Q) (strip h z/chord h) j

theorem approximate (hh : 0 < h) (hz : 0 ≤ z) (ha : 0 < chord h)
    (hw : 0 ≤ strip h z) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), integrand h z j ≤ image h z := by
  have hl := block_le hz ha hw n
  have hp := Q_pos
  have he : 0 < h^2+z^2 := by positivity
  have hr := sqrt_pos.mpr ha
  unfold integrand amp image
  rw [← Finset.mul_sum]
  change h/(7*Q*√(chord h))*z*(√(strip h z))^7*blockSum _ _ n ≤ _
  have ht := mul_le_mul_of_nonneg_left hl (pow_nonneg (sqrt_nonneg (strip h z)) 7)
  field_simp
  linarith only [ht]

end SpherePacking7.Lens
