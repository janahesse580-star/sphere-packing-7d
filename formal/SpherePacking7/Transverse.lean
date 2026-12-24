module

public import SpherePacking7.IntegratedProfile

/-! Orthogonal decomposition and an upper bound for the Gram form on the plane where the three coefficients sum to zero. The dual estimate is obtained from a square, without inverting G. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def width (u v w : Space) := 1/2 + spread ⟪u,v⟫ ⟪u,w⟫ ⟪v,w⟫

def sumVec (u v w : Space) (a b c : ℝ) := a • u + b • v + c • w

def norm3 (a b c : ℝ) := a^2+b^2+c^2

variable {u v w : Space} {a b c L : ℝ}

theorem cross_bound (d a b c : ℝ) :
    2*d*a*b ≤ |d| * norm3 a b c := by
  have h : 2*|a*b| ≤ norm3 a b c := by
    rw [abs_mul,norm3]
    nlinarith [sq_nonneg (|a|-|b|),sq_abs a,sq_abs b,sq_nonneg c]
  have ht := mul_le_mul_of_nonneg_left h (abs_nonneg d)
  have hu := le_abs_self (d*(a*b))
  rw [abs_mul] at hu
  linarith

theorem sumVec_sq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (a b c : ℝ) :
    ‖sumVec u v w a b c‖^2 = norm3 a b c +
      2*⟪u,v⟫*a*b + 2*⟪u,w⟫*a*c + 2*⟪v,w⟫*b*c := by
  rw [sumVec,norm_add_sq_real,norm_add_sq_real,inner_add_left]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,hu,hv,hw,Real.norm_eq_abs,
    mul_one,sq_abs,norm3]
  ring

theorem plane_gram (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hL : width u v w ≤ L) (hs : a+b+c = 0) : ‖sumVec u v w a b c‖^2 ≤ L * norm3 a b c := by
  have h₁ := cross_bound (⟪u,v⟫-1/2) a b c
  have h₂ := cross_bound (⟪u,w⟫-1/2) a c b
  have h₃ := cross_bound (⟪v,w⟫-1/2) b c a
  have h₄ := congrArg (fun t : ℝ => t^2) hs
  rw [sumVec_sq hu hv hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (by unfold norm3;positivity))
  unfold width spread
  unfold norm3 at *
  linarith

theorem plane_dual (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hp : 0 < L) (hL : width u v w ≤ L) (z : Space) (hz : ⟪z,u+v+w⟫ = 0) :
    (1/L)*norm3 ⟪z,u⟫ ⟪z,v⟫ ⟪z,w⟫ ≤ ‖z‖^2 := by
  rw [inner_add_right,inner_add_right] at hz
  let V := sumVec u v w ⟪z,u⟫ ⟪z,v⟫ ⟪z,w⟫
  have hV : ‖V‖^2 ≤ L*norm3 ⟪z,u⟫ ⟪z,v⟫ ⟪z,w⟫ := plane_gram hu hv hw hL hz
  have he : ⟪z,V⟫ = norm3 ⟪z,u⟫ ⟪z,v⟫ ⟪z,w⟫ := by
    simp only [V,sumVec,inner_add_right,real_inner_smul_right,norm3,pow_two]
  have hs := sq_nonneg ‖L • z - V‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos hp,he] at hs
  rw [one_div,inv_mul_le_iff₀ hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

def orth (y s : Space) := y - (⟪y,s⟫/‖s‖^2) • s

theorem orth_zero (y s : Space) (hs : 0 < ‖s‖^2) : ⟪orth y s,s⟫ = 0 := by
  rw [orth,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hs.ne',sub_self]

theorem orth_sq (y s : Space) (hs : 0 < ‖s‖^2) :
    ‖orth y s‖^2 + ⟪y,s⟫^2/‖s‖^2 = ‖y‖^2 := by
  rw [orth,norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  have h : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg _) (fun he => by rw [← he] at hs;norm_num at hs)
  field_simp
  ring

theorem transverse (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hp : 0 < L) (hL : width u v w ≤ L) (hs : 0 < ‖u+v+w‖^2) (y : Space) :
    ⟪y,u+v+w⟫^2/‖u+v+w‖^2 +
      (1/L)*norm3 ⟪orth y (u+v+w),u⟫ ⟪orth y (u+v+w),v⟫ ⟪orth y (u+v+w),w⟫ ≤ ‖y‖^2 := by
  linarith only [plane_dual hu hv hw hp hL _ (orth_zero y _ hs),orth_sq y _ hs]

theorem gram_sum (u v w : Space) : gram₃ (u+v+w) u v = gram₃ u v w := by
  simp only [gram₃,det₃,norm_add_sq_real,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm]
  ring

end SpherePacking7.Triple
