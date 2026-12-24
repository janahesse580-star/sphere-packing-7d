module

public import SpherePacking7.LensMean

/-! An affine majorant of a fourth root. It controls the mixed radial and angular dependence of every term of the finite lower polynomial. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def slope (t : ℝ) := Q / (2*t*chord t)
def tangent (t h : ℝ) := 1-slope t*(h-t)

variable {t h : ℝ}

theorem tangent_step (ht : 1 ≤ t) (ha : 0 < chord t) (hh : h ≤ R) :
    slope t * (h-t) ≤ 3/8 := by
  have ht' : 0 < t := by linarith
  have hR : 5/4 ≤ R := by
    apply (sq_le_sq₀ (by norm_num) R_pos.le).mp
    rw [R_sq];norm_num [Q]
  have hp : 0 < R+t := by linarith
  have hu : 0 < slope t := by unfold slope; have := Q_pos; positivity
  have hv : chord t = (R-t)*(R+t) := by unfold chord; rw [← R_sq];ring
  have hq : 0 < R-t := (mul_pos_iff_of_pos_right hp).mp (hv ▸ ha)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hh le_rfl) hu.le).trans ?_
  rw [slope,hv]
  have hx : 9/4 ≤ t*(R+t) := by nlinarith
  field_simp
  unfold Q
  linarith

theorem tangent_pos (ht : 1 ≤ t) (ha : 0 < chord t) (hh : h ≤ R) :
    0 < tangent t h := by unfold tangent; linarith [tangent_step ht ha hh]

theorem quadratic_slack (ht : 1 ≤ t) (ha : 0 < chord t) (hl : 1 ≤ h) :
    Q * (2*h+t) / t ≤ h^2 * chord t * (slope t)^2 * (297/64) := by
  have ht' : 0 < t := by linarith
  have hh : 0 < h := by linarith
  have h₁ : t^2 * chord t ≤ 31/50 := by
    unfold chord Q
    have h₂ : 1 ≤ t^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ t^2-31/50 by linarith)]
  have h₂ : 2*h+t ≤ 3*h^2*t := by
    have a : h^2 ≤ h^2*t := le_mul_of_one_le_right (sq_nonneg _) ht
    have b : t ≤ h^2*t := le_mul_of_one_le_left ht'.le (by nlinarith)
    nlinarith
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ t*chord t by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 3*h^2 by positivity)
  have hq := Q_pos
  unfold slope
  field_simp
  unfold Q
  nlinarith only [h₃,h₄,sq_nonneg h]

theorem tangent_four (ht : 1 ≤ t) (ha : 0 < chord t) (hl : 1 ≤ h) (hh : h ≤ R) :
    t^2*chord h ≤ h^2*chord t*(tangent t h)^4 := by
  have ht' : 0 < t := by linarith
  have hx := tangent_step ht ha hh
  let z := slope t*(h-t)
  have hs : (297:ℝ)/64 ≤ 6-4*z+z^2 := by
    have : z ≤ 3/8 := hx
    nlinarith [sq_nonneg (z-3/8)]
  have he : t^2 * chord h =
      h^2 * chord t * (1-4*z) + (h-t)^2 * (Q*(2*h+t)/t) := by
    unfold z slope
    field_simp
    unfold chord
    ring
  rw [he]
  calc
    _ ≤ h^2*chord t*(1-4*z) +
        (h-t)^2 * (h^2 * chord t * (slope t)^2 * (6-4*z+z^2)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((quadratic_slack ht ha hl).trans (mul_le_mul_of_nonneg_left hs (by positivity)))
        (sq_nonneg _))
    _ = _ := by unfold z tangent;ring

end SpherePacking7.Lens
