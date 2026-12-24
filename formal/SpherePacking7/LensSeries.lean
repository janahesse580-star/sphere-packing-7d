module

public import SpherePacking7.LensDiagonal
public import SpherePacking7.LensSector

/-! Integration of the finite product series. No improper integral at the moving endpoint is needed. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

variable {h z y w : ℝ}

def precursor (h : ℝ) (n : ℕ) (z : ℝ) :=
  -amp h * diag (1/Q) (1/chord h) n * (√(strip h z))^(2*n+9) / (2*n+9)

theorem diag_scale (h : ℝ) (n : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    diag (w/Q) (w/chord h) n = (√w)^(2*n) * diag (1/Q) (1/chord h) n := by
  rw [pow_mul,sq_sqrt hw,← diag_hom]
  simp only [mul_one_div]

theorem integrand_cont (h : ℝ) (n : ℕ) : Continuous fun z => integrand h z n := by
  have he (m : ℕ) : Continuous fun z => diag (strip h z/Q) (strip h z/chord h) m := by
    induction m with
    | zero => simp [diag,continuous_const]
    | succ k ih =>
      simp only [diag]
      unfold strip at *
      fun_prop
  unfold integrand
  exact (by unfold strip;fun_prop : Continuous fun z => amp h * z * (√(strip h z))^7).mul (he n)

theorem precursor_deriv (n : ℕ) (hw : 0 < strip h z) :
    HasDerivAt (precursor h n) (integrand h z n) z := by
  have hp := sqrt_pos.mpr hw
  have hd : HasDerivAt (strip h) (-2*z) z := by
    refine ((hasDerivAt_const z (chord h)).sub ((hasDerivAt_id' z).pow 2)).congr_deriv ?_
    norm_num
  have H := ((hd.sqrt hw.ne').pow (2*n+9)).const_mul
    (-amp h * diag (1/Q) (1/chord h) n)
  unfold precursor integrand
  refine (H.div_const (2*n+9:ℝ)).congr_deriv ?_
  rw [diag_scale h n hw.le,show 2*n+9-1=2*n+8 by omega,pow_add (√(strip h z)) _ 8]
  push_cast
  field_simp

theorem integrand_integral (hy : 0 ≤ y) (hw : 0 ≤ strip h y) (n : ℕ) :
    (∫ z in y..√(chord h), integrand h z n) =
    amp h * (√(strip h y))^9 * (diag (strip h y/Q) (strip h y/chord h) n / (2*n+9)) := by
  have he : y^2 ≤ chord h := sub_nonneg.mp hw
  have hc := (sq_nonneg y).trans he
  have ha := le_sqrt_of_sq_le he
  have hi (z : ℝ) (hz : z ∈ Ioo y √(chord h)) : 0 < strip h z := by
    apply sub_pos.mpr
    have hx := (sq_lt_sq₀ (hy.trans hz.1.le) (sqrt_nonneg _)).mpr hz.2
    rwa [sq_sqrt hc] at hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha (f:=precursor h n)
    (by unfold precursor strip;fun_prop) (fun z hz => precursor_deriv _ (hi z hz))
    ((integrand_cont _ _).intervalIntegrable _ _)]
  have h0 : strip h √(chord h) = 0 := by rw [strip,sq_sqrt hc,sub_self]
  rw [precursor,h0,sqrt_zero,zero_pow (by omega : 2*n+9 ≠ 0),
    mul_zero,zero_div,zero_sub,precursor,diag_scale h n hw,pow_add (√(strip h y)) (2*n) 9]
  ring

def unitCost (h w : ℝ) := amp h * (√w)^9 * omega5
def polynomial (h w : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), diag (w/Q) (w/chord h) j / (2*j+9:ℝ)

theorem integrated (hh : 0 < h) (hy : 0 ≤ y) (ha : 0 < chord h)
    (hw : 0 ≤ strip h y) (n : ℕ) :
    unitCost h (strip h y) * polynomial h (strip h y) n ≤ bound h y := by
  have hl := le_sqrt_of_sq_le (sub_nonneg.mp hw)
  let f (i : ℕ) (z : ℝ) := integrand h z i
  have hc : Continuous (fun z => ∑ i ∈ Finset.range (n+1), f i z) :=
    continuous_finsetSum _ fun i _ => integrand_cont h i
  have hu := intervalIntegral.integral_mono_on (μ:=volume) hl (hc.intervalIntegrable _ _)
    ((image_cont hh).intervalIntegrable _ _)
    (fun z hz => approximate hh (hy.trans hz.1) ha (strip_nonneg hy hz ha.le) n)
  rw [intervalIntegral.integral_finsetSum (f:=f)
    (fun i _ => (integrand_cont _ _).intervalIntegrable _ _)] at hu
  unfold f at hu
  simp_rw [integrand_integral hy hw] at hu
  rw [← Finset.mul_sum] at hu
  rw [unitCost,mul_right_comm _ omega5,polynomial,bound]
  exact mul_le_mul_of_nonneg_right hu omega5_pos.le

end SpherePacking7.Lens
