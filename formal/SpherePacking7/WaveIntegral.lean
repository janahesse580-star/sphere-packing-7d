module

public import SpherePacking7.LagBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A single dominated-differentiation lemma used both for the Fourier integral and for the two absolutely convergent Poisson sums. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {r : Y → ℝ} {w : Y → ℂ} {b : ℝ}

structure Admissible (μ : Measure Y) (r : Y → ℝ) (w : Y → ℂ) : Prop where
  nonneg : ∀ y, 0 ≤ r y
  size : ∀ y, ‖w y‖ ≤ 1
  mr : Measurable r
  mw : Measurable w
  decay : ∀ b : ℝ, 0 < b → Integrable (fun y => exp (-b * r y)) μ

def integrand (r : Y → ℝ) (w : Y → ℂ) (j : ℕ) (b : ℝ) (y : Y) :=
  (wave j (b * r y):ℂ) * w y

def changeRate (r : Y → ℝ) (w : Y → ℂ) (j : ℕ) (b : ℝ) (y : Y) :=
  ((diffWave j (b * r y)/(4*b):ℝ):ℂ) * w y

def transform (μ : Measure Y) (r : Y → ℝ) (w : Y → ℂ) (j : ℕ) (b : ℝ) :=
  ∫ y, integrand r w j b y ∂μ

def derivativeValue (F : ℕ → ℝ → ℂ) (j : ℕ) (b : ℝ) :=
  ((2*(j:ℂ)+7)*F (j+1) b - 7*F j b - 2*j*F (j-1) b)/(4*b)

namespace Admissible

variable (h : Admissible μ r w)

include h in
theorem measurable_wave (j : ℕ) (b : ℝ) : Measurable (integrand r w j b) :=
  (Complex.continuous_ofReal.measurable.comp
    ((wave_cont j).measurable.comp (measurable_const.mul h.mr))).mul h.mw

include h in
theorem measurable_rate (j : ℕ) (b : ℝ) : Measurable (changeRate r w j b) :=
  (Complex.continuous_ofReal.measurable.comp
    (((diffWave_cont j).measurable.comp (measurable_const.mul h.mr)).div_const _)).mul h.mw

include h in
theorem integrable (j : ℕ) (hb : 0 < b) : Integrable (integrand r w j b) μ := by
  obtain ⟨C,hC,hbnd⟩ := wave_bound j
  apply ((h.decay (b/2) (by positivity)).const_mul C).mono'
    (h.measurable_wave j b).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  rw [integrand,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht := hbnd _ (mul_nonneg hb.le (h.nonneg y))
  rw [show -(b*r y)/2= -(b/2)*r y by ring] at ht
  exact (mul_le_of_le_one_right (abs_nonneg _) (h.size y)).trans ht

include h in
theorem dominated (j : ℕ) (hb : 0 < b) : ∃ bound : Y → ℝ, Integrable bound μ ∧
    ∀ y, ∀ z ∈ Ioi (b/2), ‖changeRate r w j z y‖ ≤ bound y := by
  obtain ⟨C,hC,hbnd⟩ := diffWave_bound j
  refine ⟨fun y => C * exp (-(b/4)*r y) / (2*b),
    ((h.decay (b/4) (by positivity)).const_mul C).div_const _,?_⟩
  intro y z hz
  have hbz := mem_Ioi.mp hz
  have hz' : 0 < z := by linarith
  rw [changeRate,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos
    (by positivity : 0 < 4*z)]
  apply le_trans (mul_le_of_le_one_right (by positivity) (h.size y))
  apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < 2*b)
    (by linarith : 2*b ≤ 4*z))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans (hbnd _ (mul_nonneg hz'.le (h.nonneg y)))
  apply mul_le_mul_of_nonneg_left _ hC
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hbz.le (h.nonneg y)]

omit [MeasurableSpace Y] in
theorem point_deriv (j : ℕ) (y : Y) (hb : 0 < b) :
    HasDerivAt (fun z => integrand r w j z y) (changeRate r w j b y) b :=
  (wave_parameter j (r y) hb).ofReal_comp.mul_const _

include h in
theorem deriv_integral (j : ℕ) (hb : 0 < b) :
    HasDerivAt (transform μ r w j) (∫ y, changeRate r w j b y ∂μ) b := by
  obtain ⟨bound,hi,hbnd⟩ := h.dominated j hb
  have hn : Ioi (b/2) ∈ 𝓝 b := Ioi_mem_nhds (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=integrand r w j)
    (F':=changeRate r w j) hn
    (Eventually.of_forall fun z => (h.measurable_wave j z).aestronglyMeasurable)
    (h.integrable j hb) (h.measurable_rate j b).aestronglyMeasurable
    (Eventually.of_forall hbnd) hi (Eventually.of_forall fun y _ hz =>
      point_deriv j y (lt_trans (by positivity) (mem_Ioi.mp hz)))).2

omit [MeasurableSpace Y] in
theorem rate_eq (j : ℕ) (b : ℝ) (y : Y) :
    changeRate r w j b y = ((2*(j:ℂ)+7)*integrand r w (j+1) b y -
      7*integrand r w j b y - 2*j*integrand r w (j-1) b y)/(4*b) := by
  unfold changeRate diffWave integrand
  push_cast
  ring

include h in
theorem derivative (j : ℕ) (hb : 0 < b) :
    HasDerivAt (transform μ r w j) (derivativeValue (transform μ r w) j b) b := by
  have ht := h.deriv_integral j hb
  have h₁ := (h.integrable (j+1) hb).const_mul (2*(j:ℂ)+7)
  have h₂ := (h.integrable j hb).const_mul (7:ℂ)
  have h₃ := (h.integrable (j-1) hb).const_mul (2*(j:ℂ))
  simp_rw [rate_eq j] at ht
  have h₄ : Integrable (fun y => (2*(j:ℂ)+7)*integrand r w (j+1) b y -
      7*integrand r w j b y) μ := h₁.sub h₂
  rw [integral_div,integral_sub h₄ h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul] at ht
  exact ht

end Admissible

end SpherePacking7.Spectral
