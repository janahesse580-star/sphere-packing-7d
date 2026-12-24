module

public import SpherePacking7.SlackIntegral

/-! The volume factors of two and three consecutive cuts, including their singular cases. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Slice

open Real

variable {n : ℕ}

def gram₂ (u v : E n) := ‖u‖^2 * ‖v‖^2 - ⟪v,u⟫^2

def det₃ (x y z a b c : ℝ) :=
  x*y*z + 2*a*b*c - x*c^2 - y*b^2 - z*a^2

def gram₃ (u v w : E n) :=
  det₃ (‖u‖^2) (‖v‖^2) (‖w‖^2) ⟪v,u⟫ ⟪w,u⟫ ⟪w,v⟫

def reduce (u v : E (n+1)) := residue (unit u) v

theorem gram₂_step {u : E (n+1)} (hu : u ≠ 0) (v : E (n+1)) :
    gram₂ u v = ‖u‖^2 * ‖reduce u v‖^2 := by
  have hp := norm_pos_iff.mpr hu
  rw [gram₂,reduce,residue_sq (norm_unit hu),unit,real_inner_smul_right]
  field_simp

theorem gram₃_step {u : E (n+1)} (hu : u ≠ 0) (v w : E (n+1)) :
    gram₃ u v w = ‖u‖^2 * gram₂ (reduce u v) (reduce u w) := by
  have hp := norm_pos_iff.mpr hu
  rw [gram₃,det₃,gram₂,reduce,reduce,residue_sq (norm_unit hu),residue_sq (norm_unit hu),
    residue_inner (norm_unit hu)]
  simp only [unit,real_inner_smul_right]
  field_simp
  ring

theorem gram₃_scale (u v w : E n) (a b c : ℝ) :
    gram₃ (a • u) (b • v) (c • w) = (a*b*c)^2 * gram₃ u v w := by
  simp only [gram₃,det₃,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem gram₂_nonneg (u v : E (n+1)) : 0 ≤ gram₂ u v := by
  by_cases hu : u = 0
  · simp [gram₂,hu]
  rw [gram₂_step hu]
  positivity

theorem gram₃_nonneg (u v w : E (n+2)) : 0 ≤ gram₃ u v w := by
  by_cases hu : u = 0
  · simp [gram₃,det₃,hu]
  rw [gram₃_step hu]
  exact mul_nonneg (sq_nonneg _) (gram₂_nonneg _ _)

theorem gram₂_split {u v : E (n+1)} (h : 0 < gram₂ u v) :
    u ≠ 0 ∧ reduce u v ≠ 0 ∧ √(gram₂ u v) = ‖u‖ * ‖reduce u v‖ := by
  have hu : u ≠ 0 := by intro hu; simp [hu,gram₂] at h
  rw [gram₂_step hu] at h ⊢
  refine ⟨hu,fun he => ?_,?_⟩
  · simp [he] at h
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem gram₃_split {u v w : E (n+1)} (h : 0 < gram₃ u v w) :
    u ≠ 0 ∧ 0 < gram₂ (reduce u v) (reduce u w) ∧
      √(gram₃ u v w) = ‖u‖ * √(gram₂ (reduce u v) (reduce u w)) := by
  have hu : u ≠ 0 := by intro hu; simp [hu,gram₃,det₃] at h
  rw [gram₃_step hu] at h ⊢
  refine ⟨hu,pos_of_mul_pos_right h (sq_nonneg _),?_⟩
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end SpherePacking7.Slice
