module

public import SpherePacking7.XPoly

/-! A dyadic cover for a nonnegativity proof on the whole interval. No floating point comparisons enter the checker. -/

@[expose] public section

namespace SpherePacking7.Exterior

open IntPoly Set MeasureTheory
open scoped Classical


inductive Cover where
  | leaf
  | fork (l r : Cover)

def pass (p : Coeff) : Cover → ℤ → ℤ → Bool
  | .leaf,a,d => decide (0 ≤ low (affine a 483 d p))
  | .fork l r,a,d => pass p l (2*a) (2*d) && pass p r (2*a+483) (2*d)

theorem pass_ok {p : Coeff} {t : Cover} {a d : ℤ} (h : pass p t a d) (hd : 0 < d)
    {z : ℝ} (hl : (a:ℝ) ≤ d*z) (hu : (d:ℝ)*z ≤ a+483) : 0 ≤ value p z := by
  induction t generalizing a d with
  | leaf =>
    rw [pass,decide_eq_true_eq] at h
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    let y : ℝ := (d*z-a)/483
    have h₁ : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) (by norm_num)
    have h₂ : y ≤ 1 := (div_le_one (by norm_num : (0:ℝ) < 483)).mpr (by linarith)
    have he : ((a:ℝ)+(483:ℤ)*y)/d = z := by unfold y;push_cast;field_simp;ring
    have ht : (0:ℝ) ≤ low (affine a 483 d p) := by exact_mod_cast h
    have hv := ht.trans (low_le _ h₁ h₂)
    rw [value_affine _ _ _ hd,he] at hv
    exact nonneg_of_mul_nonneg_right hv (by positivity)
  | fork l r il ir =>
    rw [pass,Bool.and_eq_true] at h
    rcases le_total (2*d*z:ℝ) (2*a+483) with he|he
    · apply il h.1 (by omega) <;> push_cast <;> linarith
    · apply ir h.2 (by omega) <;> push_cast <;> linarith

def verify (p : Coeff) (t : Cover) := pass p t 0 1

theorem verify_ok {p : Coeff} {t : Cover} (h : verify p t) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 483) :
    0 ≤ value p z :=
  pass_ok h (by decide) (by simpa using hz.1) (by simpa using hz.2)

def residual (p : Poly) := add [p.den] (scale (-1) p.coeff)

theorem residual_ok {p : Poly} {t : Cover} (hd : 0 < p.den) (h : verify (residual p) t)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 483) : p.eval z ≤ 1 := by
  have hv := verify_ok h hz
  simp only [residual,value_add,value,value_scale,Int.cast_natCast,Int.cast_neg,
    Int.cast_one,mul_zero,add_zero,neg_one_mul] at hv
  exact (div_le_one (by exact_mod_cast hd : (0:ℝ) < p.den)).mpr (by linarith)

theorem eval_zero {p : Poly} (h : p.coeff.headD 0 = 0) : p.eval 0 = 0 := by
  unfold Poly.eval
  generalize p.coeff = s at h ⊢
  cases s with
  | nil => simp [value]
  | cons a s =>
    change a = 0 at h
    simp [value,h]

end SpherePacking7.Exterior
