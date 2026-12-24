module

public import SpherePacking7.XSupport

/-! The exact primitive for integration on a cone. The weight is the Jacobian of radial scaling in the base. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


def density (m : ℕ) (t : ℝ) := (m+1:ℝ)*t^m

theorem density_cont (m : ℕ) : Continuous (density m) := by unfold density;fun_prop
theorem density_nonneg {m : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ density m t := by
  unfold density; positivity

theorem density_int (m : ℕ) : (∫ t in (0:ℝ)..1, density m t) = 1 := by
  unfold density
  rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega),sub_zero]
  field_simp

theorem cont_arg : Continuous arg := by unfold arg;fun_prop
theorem cont_along (a b : ℝ) : Continuous (along a b) := by unfold along;fun_prop

variable (p : Poly) (m : ℕ) {a b t : ℝ} {k : ℤ}

theorem weight_deriv (ha : (k:ℝ) = 2100*(Q-a)) (b t : ℝ) :
    HasDerivAt (fun u : ℝ => u^(m+1) * p.eval (arg (along a b u)))
      (density m t * (p.lower (m+1) k).eval (arg (along a b t))) t := by
  have hd : HasDerivAt (fun u : ℝ => arg (along a b u)) (2100*((b-a)*(2*t))) t := by
    have h := (((((hasDerivAt_id' t).pow 2).const_mul (b-a)).const_add a).sub_const Q).const_mul 2100
    simpa [arg,along] using h
  have h := ((hasDerivAt_id' t).pow (m+1)).mul ((p.deriv _).comp t hd)
  simp only [Function.comp_def,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel, mul_one] at h
  rw [Poly.lower_eval p (by omega),ha]
  unfold density
  refine h.congr_deriv ?_
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  have he : arg (along a b t)+2100*(Q-a) = 2100*(b-a)*t^2 := by unfold arg along;ring
  rw [he,Nat.cast_add,Nat.cast_one,Pi.pow_apply,pow_succ t m]
  field_simp

theorem weight_primitive (ha : (k:ℝ) = 2100*(Q-a)) (b s : ℝ) :
    (∫ t in s..1, density m t * (p.lower (m+1) k).eval (arg (along a b t))) =
      p.eval (arg b) - s^(m+1)*p.eval (arg (along a b s)) := by
  have hv := (density_cont m).mul ((p.lower (m+1) k).cont.comp
    (cont_arg.comp (cont_along a b)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => weight_deriv p m ha b t)
    (hv.intervalIntegrable _ _)]
  simp [along]

end SpherePacking7.Exterior
