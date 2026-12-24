module

public import SpherePacking7.GaussianLift

/-! Fourier transform with Mathlib's 2π convention. The dual integral in the transfer lemma is a Dirac mass. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open scoped FourierTransform

def sqNorm (x : Space) := ‖x‖^2

def modulation (ξ x : Space) := Complex.exp ((-2*π*⟪x,ξ⟫:ℝ) * Complex.I)

variable {b : ℝ}

theorem sqNorm_admissible (ξ : Space) :
    Admissible volume sqNorm (modulation ξ) where
  nonneg _ := sq_nonneg _
  size _ := (Complex.norm_exp_ofReal_mul_I _).le
  mr := by unfold sqNorm; fun_prop
  mw := by unfold modulation; fun_prop
  decay b hb := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0 < (b:ℂ).re from hb) 0 (0 : Space)).norm
    simp only [Complex.norm_exp,zero_mul,add_zero,← Complex.ofReal_pow,← Complex.ofReal_neg,
      ← Complex.ofReal_mul,Complex.ofReal_re] at h
    exact h

def dualSq (ξ : Space) (_ : Space) := π^2 * ‖ξ‖^2

theorem dirac_admissible (ξ : Space) :
    Admissible (Measure.dirac (0 : Space)) (dualSq ξ) (fun _ => 1) where
  nonneg _ := by unfold dualSq; positivity
  size _ := norm_one.le
  mr := measurable_const
  mw := measurable_const
  decay b _ := integrable_const (μ:=Measure.dirac (0 : Space)) (exp (-b * (π^2 * ‖ξ‖^2)))

theorem transform_fourier (ξ : Space) (j : ℕ) (b : ℝ) :
    transform volume sqNorm (modulation ξ) j b =
    𝓕 (fun x : Space => (wave j (b*‖x‖^2):ℂ)) ξ := by
  rw [transform,Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul,integrand,modulation,sqNorm]
  rw [mul_comm]

theorem transform_dirac (ξ : Space) (j : ℕ) (b : ℝ) :
    transform (Measure.dirac (0:Space)) (dualSq ξ) (fun _ => 1) j b =
    (wave j (b * (π^2 * ‖ξ‖^2)):ℂ) := by
  rw [transform,integral_dirac,integrand,dualSq,mul_one]

theorem mass_cpow (hb : 0 < b) :
    ((π:ℂ)/b)^((Module.finrank ℝ Space:ℂ)/2) = (mass b:ℂ) := by
  have hh : (Module.finrank ℝ Space:ℂ)/2 = (1/2:ℂ) * (↑(7:ℕ):ℂ) := by
    rw [show Module.finrank ℝ Space = 7 from finrank_euclideanSpace_fin]
    norm_num
  rw [hh,Complex.cpow_mul_nat,mass,Real.sqrt_eq_rpow,Complex.ofReal_pow,
    Complex.ofReal_cpow (by positivity),Complex.ofReal_div]
  norm_num

theorem fourier_pair (ξ : Space) (j : ℕ) :
    Paired (transform volume sqNorm (modulation ξ))
      (transform (Measure.dirac (0:Space)) (dualSq ξ) (fun _ => 1)) 1 j := by
  apply paired_all (sqNorm_admissible ξ).raises (dirac_admissible ξ).raises
  intro b hb
  rw [transform_fourier,transform_dirac,factor]
  simp only [wave_base, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_div, Complex.ofReal_one, pow_zero, one_mul,← neg_mul]
  rw [fourier_gaussian_innerProductSpace (show 0 < (b:ℂ).re from hb),mass_cpow hb]
  congr 2
  ring

theorem fourier_wave (hb : 0 < b) (ξ : Space) (j : ℕ) :
    𝓕 (fun x : Space => (wave j (b*‖x‖^2):ℂ)) ξ =
      (-1:ℂ)^j * (mass b:ℂ) * (wave j (1/b * (π^2 * ‖ξ‖^2)):ℂ) := by
  have h := fourier_pair ξ j b hb
  rw [transform_fourier,transform_dirac,factor,mul_one] at h
  exact h

end SpherePacking7.Spectral
