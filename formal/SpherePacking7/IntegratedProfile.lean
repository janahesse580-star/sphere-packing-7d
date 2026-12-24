module

public import SpherePacking7.TriAverage

/-! Change the order of integration on a compact prism, normalize the total slack, and integrate the centered quadratic loss. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def pos2 (x : ℝ) := max x 0 ^ 2

theorem pos2_scale {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : pos2 (a*v) = a^2 * pos2 v := by
  unfold pos2
  rw [← mul_pow, mul_max_of_nonneg _ _ ha,mul_zero]

theorem pos2_mono : Monotone pos2 := fun _ _ h =>
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ h) 2

theorem J_cont : Continuous J := by
  unfold J
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem J_mean {p r l : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hl : 0 ≤ l) :
    2 * tri 1 (fun x y z => J (p*kappa r l x y z)) ≤
      correction (rebate (p*(r+l*(2/3)))) p r l := by
  rw [← cubic_mean]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply tri_mono zero_le_one
  · unfold Nice
    apply J_cont.comp
    unfold kappa deviationSq
    fun_prop
  · unfold Nice cubic kappa deviationSq
    fun_prop
  intro x y z hx hy hz hs
  obtain ⟨ht,hu⟩ := kappa_bounds hr hl hx hy hz hs
  exact J_le (mul_nonneg hp ht) (mul_le_mul_of_nonneg_left hu hp)

theorem prism_swap {D : ℝ} (hD : 0 ≤ D) (f : ℝ → Field3)
    (hf : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      f p.1.1 p.1.2 p.2 (1-p.1.2-p.2))) :
    (∫ t in (0:ℝ)..D, tri 1 (f t)) =
      tri 1 (fun x y z => ∫ t in (0:ℝ)..D, f t x y z) := by
  unfold tri
  let g (t x : ℝ) := ∫ y in (0:ℝ)..1-x, f t x y (1-x-y)
  have hg : Continuous (Function.uncurry g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun (p : ℝ × ℝ) y => f p.1 p.2 y (1-p.2-y)) hf (by fun_prop)
  rw [rect_swap hD zero_le_one g hg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  exact rect_swap hD (sub_nonneg.mpr hx.2) (fun t y => f t x y (1-x-y))
    (hf.comp (show Continuous (fun p : ℝ × ℝ => ((p.1,x),p.2)) by fun_prop))

def sectionFn (A B k t : ℝ) := t^2 * pos2 (A-B*t-k*t^2)

theorem section_integral {A B : ℝ} (ha : 0 ≤ A) (hb : 0 < B) (k : ℝ) :
    (∫ t in (0:ℝ)..A/B, sectionFn A B k t) = A^5/(30*B^3)*J (A/B^2*k) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (sectionFn A B k) (A/B)
  rw [smul_eq_mul,mul_zero,mul_one] at h
  rw [← h,J,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [sectionFn, show A-B*(A/B*t)-k*(A/B*t)^2 = A*(1-t-A/B^2*k*t^2)
    by field_simp, pos2_scale ha]
  unfold pos2
  field_simp

def centered (A B r l T x y z : ℝ) :=
  pos2 (A-B*T-r*T^2-l*((x-T/3)^2+(y-T/3)^2+(z-T/3)^2))

theorem centered_scale (A B r l T : ℝ) :
    tri T (centered A B r l T) =
      tri 1 (fun x y z => sectionFn A B (kappa r l x y z) T) := by
  rw [tri_scale,← tri_const_mul]
  apply congrArg (tri 1)
  funext x y z
  unfold centered sectionFn kappa deviationSq
  congr 2
  ring

def shape (A B r l : ℝ) :=
  A^5/B^3 * correction (rebate (A/B^2*(r+l*(2/3)))) (A/B^2) r l

theorem centered_integral {A B r l : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hr : 0 ≤ r) (hl : 0 ≤ l) :
    (∫ T in (0:ℝ)..A/B, tri T (centered A B r l T)) ≤ shape A B r l / 60 := by
  simp_rw [centered_scale]
  rw [prism_swap (div_nonneg ha hb.le)
    (fun t x y z => sectionFn A B (kappa r l x y z) t)
    (by unfold sectionFn kappa deviationSq pos2;fun_prop)]
  simp_rw [section_integral ha hb]
  rw [tri_const_mul,shape]
  have hh := J_mean (show 0 ≤ A/B^2 by positivity) hr hl
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ A^5/(60*B^3) by positivity) using 1 <;> ring

end SpherePacking7.Triple
