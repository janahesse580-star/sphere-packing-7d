module

public import SpherePacking7.SingleCap
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Evaluation of the radial integral on a ray. Only the interior of the segment requires differentiation. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def chord (h : ℝ) := Q-h^2
def strip (h z : ℝ) := chord h-z^2
def rate (h z : ℝ) := 1+(z/h)^2
def radial (h z t : ℝ) := t/h * (√(Q-rate h z * t^2))^5
def endpoint (h z : ℝ) := √(Q/rate h z)
def primitive (h z t : ℝ) := -(√(Q-rate h z * t^2))^7 / (7*h*rate h z)
def image (h z : ℝ) := h*(√(strip h z))^7/(7*(h^2+z^2))

variable {h z t : ℝ}

theorem rate_one (h z : ℝ) : 1 ≤ rate h z := by unfold rate; exact le_add_of_nonneg_right (sq_nonneg _)

theorem rate_pos (h z : ℝ) : 0 < rate h z := zero_lt_one.trans_le (rate_one h z)

theorem at_base (hh : 0 < h) (z : ℝ) : Q-rate h z*h^2 = strip h z := by
  unfold rate strip chord
  field_simp
  ring

theorem endpoint_sq (h z : ℝ) : (endpoint h z)^2 = Q/rate h z :=
  sq_sqrt (div_nonneg Q_pos.le (rate_pos _ _).le)

theorem reaches (hh : 0 < h) (hs : 0 ≤ strip h z) : h ≤ endpoint h z := by
  apply (sq_le_sq₀ hh.le (show 0 ≤ endpoint h z from sqrt_nonneg _)).mp
  rw [endpoint_sq,le_div_iff₀ (rate_pos _ _),mul_comm]
  linarith [at_base hh z]

theorem endpoint_le (h z : ℝ) : endpoint h z ≤ R := by
  apply (sq_le_sq₀ (show 0 ≤ endpoint h z from sqrt_nonneg _) R_pos.le).mp
  rw [endpoint_sq,R_sq]
  exact div_le_self Q_pos.le (rate_one h z)

theorem radial_cont (h z : ℝ) : Continuous (radial h z) := by unfold radial; fun_prop

theorem radial_deriv (hh : 0 < h) (ht : t ∈ Ioo h (endpoint h z)) :
    HasDerivAt (primitive h z) (radial h z t) t := by
  have hu := rate_pos h z
  have hp : 0 < Q-rate h z*t^2 := by
    rw [sub_pos,mul_comm,← lt_div_iff₀ hu,← endpoint_sq]
    exact (sq_lt_sq₀ (hh.trans ht.1).le (sqrt_nonneg _)).mpr ht.2
  have hw := sqrt_pos.mpr hp
  have H := (((hasDerivAt_const t Q).sub (((hasDerivAt_id' t).pow 2).const_mul
    (rate h z))).sqrt hp.ne').pow 7
  unfold primitive radial
  convert H.neg.div_const (7*h*rate h z) using 1
  norm_num
  field_simp

theorem radial_integral (hh : 0 < h) (hs : 0 ≤ strip h z) :
    (∫ t in h..endpoint h z, radial h z t) = image h z := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (reaches hh hs)
    (f:=primitive h z) (by unfold primitive;fun_prop) (fun _ ht => radial_deriv hh ht)
    ((radial_cont _ _).intervalIntegrable _ _)]
  have hr := rate_pos h z
  rw [primitive,endpoint_sq,mul_div_cancel₀ _ hr.ne',sub_self,sqrt_zero,
    zero_pow (by decide : (7:ℕ) ≠ 0),neg_zero,zero_div,zero_sub,primitive,at_base hh]
  have he : 0 < h^2 + z^2 := by positivity
  have hu : rate h z * h^2 = h^2+z^2 := by unfold rate; field_simp
  unfold image
  rw [← hu]
  field_simp

theorem radial_lower (hh : 0 < h) (hs : 0 ≤ strip h z) :
    image h z ≤ ∫ t in h..R, radial h z t := by
  rw [← radial_integral hh hs]
  refine intervalIntegral.integral_mono_interval le_rfl (reaches hh hs)
    (endpoint_le _ _) ?_ ((radial_cont _ _).intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have := hh.trans ht.1
  change 0 ≤ t/h * (√(Q-rate h z*t^2))^5
  positivity

theorem image_cont (hh : 0 < h) : Continuous (image h) := by
  unfold image strip
  fun_prop (disch := intros; positivity)

end SpherePacking7.Lens
