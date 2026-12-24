module

public import SpherePacking7.OuterGram

/-! Any triple touching the outer shell pays at most ε⁵/2. The empty, rank deficient and all three possible outer-index cases are included. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

open Comparison

theorem outer_constant :
    π^2/120 ≤ (2*wa*(2*wb)*(2*wb))*4/2 := by
  have h := pow_le_pow_left₀ pi_nonneg pi_bounds.2 2
  norm_num [piHi,wa,wb,E₃] at h ⊢
  linarith

theorem outer_first {x i j k : Space} (h : Separated x i j k)
    (hl : E₃ ≤ dist x i) : cap₃ x i j k ≤ epsTail^5/2 := by
  have hp := epsTail_interval.1
  rcases (region x i j k).eq_empty_or_nonempty with hem|⟨z,hz⟩
  · change volume.real (region x i j k) ≤ _
    rw [hem,measureReal_empty]
    positivity
  have hg := short_gram (short_edges h hl hz)
  have hk : 4 ≤ √(gram₃ (i-x) (j-x) (k-x)) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact hg)
  have hvol := weighted_volume wa_pos wb_pos wb_pos hp.le
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hg) (moment_floor h hl)
  have hw : 0 < 2*wa*(2*wb)*(2*wb) := by
    have := wa_pos
    have := wb_pos
    positivity
  apply (mul_le_mul_iff_right₀ (mul_pos hw (by norm_num : (0:ℝ) < 4))).mp
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hw.le)
    (show 0 ≤ cap₃ x i j k from measureReal_nonneg)) (hvol.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right outer_constant (pow_nonneg hp.le 5)]

theorem cap₃_swap₁ (x i j k : Space) : cap₃ x i j k = cap₃ x j i k := by
  unfold cap₃
  rw [inter_left_comm]

theorem cap₃_swap₂ (x i j k : Space) : cap₃ x i j k = cap₃ x i k j := by
  unfold cap₃
  rw [inter_comm (cap x j)]

theorem outer {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X)
    (i : Space) (hi : i ∈ nb hX x) (j : Space) (hj : j ∈ nb hX x)
    (k : Space) (hk : k ∈ nb hX x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : E₃ ≤ dist x i ∨ E₃ ≤ dist x j ∨ E₃ ≤ dist x k) :
    cap₃ x i j k ≤ epsTail^5/2 := by
  rcases h with h|h|h
  · exact outer_first (separated hX hx hi hj hk hij hik hjk) h
  · rw [cap₃_swap₁]
    exact outer_first (separated hX hx hj hi hk hij.symm hjk hik) h
  · rw [cap₃_swap₂,cap₃_swap₁]
    exact outer_first (separated hX hx hk hi hj hik.symm hjk.symm hij) h

end SpherePacking7.Triple
