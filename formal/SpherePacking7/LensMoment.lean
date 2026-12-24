module

public import SpherePacking7.LensMonomial

/-! The two diagonals needed to sum the supporting planes. The second diagonal weights a monomial by its power of the inverse chord. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def moment (x y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => x * moment x y n + (n+1:ℝ) * central (n+1) * y^(n+1)

def mix (x y : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), f j * x^(n-j) * y^j

theorem mix_step (x y : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    mix x y f (n+1) = x * mix x y f n + f (n+1)*y^(n+1) := by
  rw [mix,mix,Finset.sum_range_succ _ (n+1),Finset.mul_sum,Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [show n+1-j=n-j+1 by omega,pow_succ]; ring

theorem diag_eq (x y : ℝ) (n : ℕ) : diag x y n = mix x y central n := by
  induction n with
  | zero => simp [diag,mix,central]
  | succ n ih => rw [diag,mix_step,ih]

theorem moment_eq (x y : ℝ) (n : ℕ) :
    moment x y n = mix x y (fun j => j*central j) n := by
  induction n with
  | zero => simp [moment,mix]
  | succ n ih => rw [moment,mix_step,ih,Nat.cast_succ]

def coef (h w : ℝ) (n j : ℕ) := central j * component h w (n-j) j

theorem sum_coef (h w : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), coef h w n j = unitCost h w * diag (w/Q) (w/chord h) n := by
  rw [diag_eq,mix,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coef component
  ring

theorem sum_weight (h w : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), (j:ℝ) * coef h w n j =
      unitCost h w * moment (w/Q) (w/chord h) n := by
  rw [moment_eq,mix,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coef component
  ring

def dterm (t v h w : ℝ) (n : ℕ) :=
  let D := diag (v/Q) (v/chord t) n
  let J := moment (v/Q) (v/chord t) n
  D + (2*n+9)/2 * D * (w/v-1) + (Q/(t*chord t)*D + 2*t/chord t*J)*(h-t)

theorem diagonal_plane (t v h w : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), coef t v n j * plane t v h w n j =
      unitCost t v * dterm t v h w n := by
  let K := 1 + (2*n+9:ℝ)/2*(w/v-1) + Q/(t*chord t)*(h-t)
  let L := 2*t/chord t*(h-t)
  calc
    _ = ∑ j ∈ Finset.range (n+1), (coef t v n j * K + (j:ℝ) * coef t v n j * L) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold plane slopeTerm K L
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,sum_coef,sum_weight]
      unfold K L dterm
      ring

theorem diagonal_support {t v h w : ℝ} (rt : InRange t) (rh : InRange h)
    (hv : 0 < v) (hw : 0 < w) (n : ℕ) :
    unitCost t v * dterm t v h w n ≤ unitCost h w * diag (w/Q) (w/chord h) n := by
  rw [← diagonal_plane,← sum_coef]
  apply Finset.sum_le_sum
  intro j hj
  have hx := Finset.mem_range.mp hj
  have H := component_support rt rh hv hw (n-j) j
  rw [Nat.sub_add_cancel (by omega : j ≤ n)] at H
  rw [coef,mul_assoc,coef]
  exact mul_le_mul_of_nonneg_left H (central_pos j).le

end SpherePacking7.Lens
