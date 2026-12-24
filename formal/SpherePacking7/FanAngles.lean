module

public import SpherePacking7.FanBeta

/-! Two elementary supporting lines for angular sums. The rational upper endpoint for sin (π / 5) is proved by radicals. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Real

def gapAt (t : ℝ) := t^3-t-4*arctan t
def gapD (t : ℝ) := 3*t^2-1-4*(1/(1+t^2))

theorem gapAt_deriv (t : ℝ) : HasDerivAt gapAt (gapD t) t := by
  have h := (((hasDerivAt_id' t).pow 3).sub (hasDerivAt_id' t)).sub
    ((hasDerivAt_arctan t).const_mul 4)
  simpa [gapAt,gapD] using! h

theorem gapD_eq (t : ℝ) : gapD t * (1+t^2) = (t^2-1)*(3*t^2+5) := by
  have h : 0 < 1+t^2 := by positivity
  unfold gapD
  field_simp
  ring

theorem arctan_support {t : ℝ} (ht : 0 ≤ t) :
    4*(arctan t-π/4) ≤ t^3-t := by
  suffices gapAt 1 ≤ gapAt t by
    unfold gapAt at this
    rw [arctan_one] at this
    linarith
  have hc : Continuous gapAt := continuous_iff_continuousAt.mpr fun x =>
    (gapAt_deriv x).continuousAt
  rcases lt_trichotomy t 1 with h|rfl|h
  · obtain ⟨x,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope gapAt gapD h hc.continuousOn
      (fun x _ => gapAt_deriv x)
    have hs : gapD x ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ (show 0 < 1+x^2 by positivity)
      rw [gapD_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    rw [eq_div_iff (by linarith : 1-t ≠ 0)] at he
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.mpr h.le)]
  · exact le_rfl
  obtain ⟨x,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope gapAt gapD h hc.continuousOn
    (fun x _ => gapAt_deriv x)
  have hs : 0 ≤ gapD x := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 1+x^2 by positivity)
    rw [gapD_eq]
    exact mul_nonneg (by nlinarith) (by positivity)
  rw [eq_div_iff (by linarith : t-1 ≠ 0)] at he
  linarith only [he,mul_nonneg hs (sub_nonneg.mpr h.le)]

theorem sin_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ π) (hv : y ≤ π) :
    sin x ≤ sin y + cos y * (x-y) := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨c,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun t _ => hasDerivAt_sin t)
    rw [eq_div_iff (sub_pos.mpr h).ne'] at he
    have hk := cos_le_cos_of_nonneg_of_le_pi (hx.trans hl.le) hv hr.le
    linarith only [he,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h.le)]
  · simp
  obtain ⟨c,⟨hl,hr⟩,he⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  have hk := cos_le_cos_of_nonneg_of_le_pi hy (hr.le.trans hu) hl.le
  linarith only [he,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h.le)]

theorem fifth_bound : sin (π/5) ≤ 589/1000 := by
  have he := sin_sq_add_cos_sq (π/5)
  rw [cos_pi_div_five] at he
  have hh : 559/250 ≤ √5 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

end SpherePacking7.Fan
