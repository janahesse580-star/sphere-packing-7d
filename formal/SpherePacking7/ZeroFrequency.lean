module

public import SpherePacking7.Spectrum

/-! Summing over all ordered pairs in a motif and keeping the zero frequency. The square is a complex norm square, without any reality assumption on the phases. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open scoped ComplexConjugate

variable {a : ℝ}

def freqMass (a : ℝ) (s : Finset Space) (k : Grid) : ℝ :=
  dualWeight (dualRad a k) * Complex.normSq (∑ x ∈ s, phase a x k)

theorem freqMass_eq (a : ℝ) (s : Finset Space) (k : Grid) :
    (freqMass a s k:ℂ) = ∑ x ∈ s, ∑ y ∈ s, gFreq a (y-x) k := by
  rw [freqMass,Complex.ofReal_mul,← Complex.mul_conj,map_sum,Finset.mul_sum]
  simp only [gFreq,phase_sub]
  simp only [Finset.mul_sum,Finset.sum_mul]

theorem freqMass_summable (ha : 0 < a) (s : Finset Space) :
    Summable (freqMass a s) := by
  rw [← Complex.summable_ofReal]
  simp_rw [freqMass_eq]
  exact summable_sum fun x _ => summable_sum fun y _ => gFreq_sum ha (y-x)

theorem freqMass_nonneg (a : ℝ) (s : Finset Space) (k : Grid) : 0 ≤ freqMass a s k :=
  mul_nonneg (dualWeight_pos (dual_nonneg a k)).le (Complex.normSq_nonneg _)

theorem freqMass_zero (a : ℝ) (s : Finset Space) :
    freqMass a s 0 = (s.card:ℝ)^2 * gHatZero := by
  have hd : dualRad a 0 = 0 := by simp [dualRad]
  rw [freqMass,hd,dualWeight_zero,mul_comm]
  simp [phase_zero,Complex.normSq_apply,pow_two]

theorem sum_freqMass (ha : 0 < a) (s : Finset Space) :
    ((∑' k, freqMass a s k : ℝ):ℂ) =
    ∑ x ∈ s, ∑ y ∈ s, ∑' k, gFreq a (y-x) k := by
  rw [Complex.ofReal_tsum]
  simp_rw [freqMass_eq]
  have hi (x : Space) : Summable (fun k => ∑ y ∈ s, gFreq a (y-x) k) :=
    summable_sum fun y _ => gFreq_sum ha (y-x)
  rw [Summable.tsum_finsetSum (fun x _ => hi x) (s:=s)]
  exact Finset.sum_congr rfl fun x _ =>
    Summable.tsum_finsetSum (s:=s) (fun y _ => gFreq_sum ha (y-x))

def latticeSum (a : ℝ) (s : Finset Space) :=
  ∑ x ∈ s, ∑ y ∈ s, ∑' k, gGrid a (y-x) k

theorem lattice_identity (ha : 0 < a) (s : Finset Space) :
    latticeSum a s = 1/a^7 * ∑' k, freqMass a s k := by
  apply Complex.ofReal_injective
  rw [latticeSum, Complex.ofReal_mul,sum_freqMass ha]
  simp only [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Finset.mul_sum,poisson_g ha]

theorem spectral_lower (ha : 0 < a) (s : Finset Space) :
    (s.card:ℝ)^2 / a^7 * gHatZero ≤ latticeSum a s := by
  have hl := (freqMass_summable ha s).le_tsum 0 (fun k _ => freqMass_nonneg a s k)
  rw [freqMass_zero] at hl
  rw [lattice_identity ha]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1/a^7))
  exact le_of_eq (by ring)

end SpherePacking7.Spectral
