module

public import SpherePacking7.GaussianLift

/-! Poisson summation on the seven-dimensional period lattice for every radial Laguerre degree. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {a b : ℝ} {r : Grid → ℝ} {w : Grid → ℂ}

theorem grid_admissible (ha : 0 < a) (x : Space) :
    Admissible Measure.count (radius a x) (fun _ => 1) where
  nonneg := radius_nonneg _ _
  size _ := norm_one.le
  mr := measurable_of_countable _
  mw := measurable_const
  decay _ hb := integrable_count_iff.mpr (grid_sum ha hb x).norm

theorem dual_admissible (ha : 0 < a) (x : Space) :
    Admissible Measure.count (dualRad a) (phase a x) where
  nonneg := dual_nonneg _
  size k := (phase_norm a x k).le
  mr := measurable_of_countable _
  mw := measurable_of_countable _
  decay _ hb := integrable_count_iff.mpr (dual_sum ha hb).norm

theorem grid_integral (h : Admissible Measure.count r w) (j : ℕ) (hb : 0 < b) :
    transform Measure.count r w j b = ∑' k, integrand r w j b k := by
  rw [transform, integral_countable (h.integrable j hb)]
  simp [measureReal_def]

theorem grid_summable (h : Admissible Measure.count r w) (j : ℕ) (hb : 0 < b) :
    Summable (integrand r w j b) :=
  Summable.of_norm (integrable_count_iff.mp (h.integrable j hb))

theorem grid_pair (ha : 0 < a) (x : Space) (j : ℕ) :
    Paired (transform Measure.count (radius a x) (fun _ => 1))
      (transform Measure.count (dualRad a) (phase a x)) (1/(a:ℂ)^7) j := by
  apply paired_all (grid_admissible ha x).raises (dual_admissible ha x).raises
  intro b hb
  rw [grid_integral (grid_admissible ha x) 0 hb,grid_integral (dual_admissible ha x) 0
    (one_div_pos.mpr hb)]
  simp only [integrand,wave_base,mul_one,← neg_mul,factor,pow_zero,one_mul]
  rw [theta ha hb,one_div_mul_eq_div]

theorem poisson_wave (ha : 0 < a) (hb : 0 < b) (x : Space) (j : ℕ) :
    (∑' k, (wave j (b*radius a x k):ℂ)) =
    ((-1:ℂ)^j * (mass b:ℂ)/a^7) *
      ∑' k, (wave j (1/b*dualRad a k):ℂ) * phase a x k := by
  have h := grid_pair ha x j b hb
  rw [grid_integral (grid_admissible ha x) j hb,
      grid_integral (dual_admissible ha x) j (one_div_pos.mpr hb)] at h
  simp only [integrand,mul_one,factor] at h
  rw [h]
  ring

end SpherePacking7.Spectral
