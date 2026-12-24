module

public import SpherePacking7.GaussianFourier
public import SpherePacking7.Poisson
public import SpherePacking7.LinearTransfer
public import SpherePacking7.PotentialSign

/-! The exact R140 Fourier transform, its strict sign on the full frequency space, and the absolutely convergent shifted Poisson identity. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open scoped FourierTransform

def gSpace (x : Space) : ℂ := g ‖x‖

theorem fourier_g (ξ : Space) : 𝓕 gSpace ξ = (dualWeight (π^2 * ‖ξ‖^2):ℂ) := by
  have ht := radial_transfer (sqNorm_admissible ξ) (dirac_admissible ξ) (fourier_pair ξ) beta_pos
  rw [radialInt,radialInt,integral_dirac,radialTerm,dualSq, mul_one,one_mul] at ht
  rw [dualWeight,Complex.ofReal_mul,← ht,Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  rfl

theorem fourier_g_pos (ξ : Space) : 0 < (𝓕 gSpace ξ).re ∧ (𝓕 gSpace ξ).im = 0 := by
  rw [fourier_g,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨dualWeight_pos (by positivity),rfl⟩

theorem fourier_g_zero : 𝓕 gSpace 0 = (gHatZero : ℂ) := by
  rw [fourier_g,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,dualWeight_zero]

def gGrid (a : ℝ) (x : Space) (k : Grid) := g ‖x + step a k‖
def gFreq (a : ℝ) (x : Space) (k : Grid) : ℂ := dualWeight (dualRad a k) * phase a x k

variable {a : ℝ}

theorem gGrid_term (a : ℝ) (x : Space) :
    radialTerm (radius a x) (fun _ => 1) false beta = fun k => (gGrid a x k:ℂ) := by
  funext k
  rw [radialTerm,mul_one]
  rfl

theorem gFreq_term (a : ℝ) (x : Space) (k : Grid) :
    (mass beta:ℂ) * radialTerm (dualRad a) (phase a x) true (1/beta) k = gFreq a x k := by
  rw [radialTerm,gFreq,dualWeight,Complex.ofReal_mul,mul_assoc]

theorem gGrid_sum (ha : 0 < a) (x : Space) : Summable (gGrid a x) := by
  have h := (grid_admissible ha x).radial_integrable false beta_pos
  rw [gGrid_term,integrable_count_iff] at h
  exact Complex.summable_ofReal.mp (Summable.of_norm h)

theorem gFreq_sum (ha : 0 < a) (x : Space) : Summable (gFreq a x) := by
  have h := (dual_admissible ha x).radial_integrable true (one_div_pos.mpr beta_pos)
  have hs := (Summable.of_norm (integrable_count_iff.mp h)).mul_left (mass beta:ℂ)
  simpa only [gFreq_term] using hs

theorem poisson_g (ha : 0 < a) (x : Space) :
    ((∑' k, gGrid a x k : ℝ):ℂ) = (1/(a:ℂ)^7) * ∑' k, gFreq a x k := by
  have ht := radial_transfer (grid_admissible ha x) (dual_admissible ha x) (grid_pair ha x) beta_pos
  rw [radialInt,radialInt,
    integral_countable ((grid_admissible ha x).radial_integrable _ beta_pos),
    integral_countable ((dual_admissible ha x).radial_integrable _ (one_div_pos.mpr beta_pos))] at ht
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul,gGrid_term] at ht
  rw [Complex.ofReal_tsum, ht, mul_assoc, ← tsum_mul_left]
  simp_rw [gFreq_term]

end SpherePacking7.Spectral
