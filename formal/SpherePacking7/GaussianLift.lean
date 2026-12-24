module

public import SpherePacking7.ThetaGrid
public import SpherePacking7.WaveIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Dilation interchanges degree j with sign (−1)^j. This proof uses the same transfer lemma for a Fourier integral and a lattice sum. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {b : ℝ}

theorem inverse_deriv (hb : 0 < b) :
    HasDerivAt (fun z : ℝ => 1/z) (-1/b^2) b := by
  have h := (hasDerivAt_const b (1:ℝ)).div (hasDerivAt_id' b) hb.ne'
  rw [zero_mul,one_mul,zero_sub] at h
  exact h

theorem mass_deriv (hb : 0 < b) : HasDerivAt mass (-7*mass b/(2*b)) b := by
  have h := (hasDerivAt_const b π).div (hasDerivAt_id' b) hb.ne'
  rw [zero_mul,mul_one,zero_sub] at h
  have h' : HasDerivAt (fun z => π/z) (-π/b^2) b := h
  have ht := (h'.sqrt (by positivity)).pow 7
  have hs : √(π/b)^2 = π/b := Real.sq_sqrt (by positivity)
  convert ht using 1 <;> try rfl
  unfold mass
  norm_num
  field_simp
  nlinarith [show √(π/b)^2*b = π by rw [hs,div_mul_cancel₀ _ hb.ne']]

def factor (C : ℂ) (j : ℕ) (b : ℝ) := (-1:ℂ)^j * C * (mass b:ℂ)

theorem factor_succ (C : ℂ) (j : ℕ) (b : ℝ) :
    factor C (j+1) b = -factor C j b := by rw [factor,factor,pow_succ]; ring

theorem factor_deriv (C : ℂ) (j : ℕ) (hb : 0 < b) :
    HasDerivAt (factor C j) (-7 * factor C j b/(2*b)) b := by
  have h := (mass_deriv hb).ofReal_comp.const_mul ((-1:ℂ)^j * C)
  convert h using 1 <;> try rfl
  unfold factor
  push_cast
  ring

abbrev Series := ℕ → ℝ → ℂ

variable {F G : Series} {C : ℂ}

def Raises (F : Series) := ∀ (j : ℕ) (b : ℝ), 0 < b →
  HasDerivAt (F j) (derivativeValue F j b) b

def Paired (F G : Series) (C : ℂ) (j : ℕ) :=
  ∀ b : ℝ, 0 < b → F j b = factor C j b * G j (1/b)

theorem transport_deriv (hg : Raises G) (hb : 0 < b) (j : ℕ) (C : ℂ) :
    HasDerivAt (fun z => factor C j z * G j (1/z))
      (-(factor C j b) * ((2*j+7)*G (j+1) (1/b) + 7*G j (1/b) - 2*j*G (j-1) (1/b))/(4*b)) b := by
  have hi := inverse_deriv hb
  have hg' := (hg j (1/b) (by positivity)).scomp b hi
  have hd := (factor_deriv C j hb).mul hg'
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply,derivativeValue,Complex.real_smul]
  push_cast
  field_simp
  ring

theorem next_of_paired (hf : Raises F) (hg : Raises G) (j : ℕ)
    (hj : Paired F G C j) (hp : j ≠ 0 → Paired F G C (j-1)) :
    Paired F G C (j+1) := by
  intro b hb
  have he : F j =ᶠ[𝓝 b] fun z => factor C j z * G j (1/z) := by
    filter_upwards [Ioi_mem_nhds hb] with z hz using hj z hz
  have h := (hf j b hb).unique ((transport_deriv hg hb j C).congr_of_eventuallyEq he)
  unfold derivativeValue at h
  have hn : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h₁ := (div_left_inj₀ (show (4:ℂ)*b ≠ 0 by exact mul_ne_zero (by norm_num) hn)).mp h
  have h₂ : (j:ℂ) * F (j-1) b = -(j:ℂ) * factor C j b * G (j-1) (1/b) := by
    by_cases hz : j = 0
    · simp [hz]
    rw [hp hz _ hb,show factor C j b = -factor C (j-1) b by
      simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)] using
        factor_succ C (j-1) b]
    ring
  rw [factor_succ]
  have hc : (2:ℂ)*j+7 ≠ 0 := by
    have h0 : (2:ℝ)*j+7 ≠ 0 := by positivity
    exact_mod_cast h0
  apply mul_left_cancel₀ hc
  linear_combination h₁ + 7 * hj b hb + 2 * h₂

theorem paired_all (hf : Raises F) (hg : Raises G) (h0 : Paired F G C 0) :
    ∀ j, Paired F G C j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact next_of_paired hf hg 0 h0 (by simp)
  | more j hj hk => exact next_of_paired hf hg (j+1) hk (fun _ => hj)

theorem Admissible.raises {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    {r : Y → ℝ} {w : Y → ℂ} (h : Admissible μ r w) : Raises (transform μ r w) :=
  fun j _ hb => h.derivative j hb

end SpherePacking7.Spectral
