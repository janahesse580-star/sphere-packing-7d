module

public import SpherePacking7.Period
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! One-dimensional Gaussian Poisson summation with a real shift, and an absolutely convergent product over integer coordinates. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {a b : ℝ}

theorem summable_nat_shift (x a : ℝ) (ha : a ≠ 0) (hb : 0 < b) :
    Summable (fun k : ℕ => exp (-b * (x + k*a)^2)) := by
  have hq : 0 < b*a^2/2 := by positivity
  have h : Summable fun k : ℕ => exp (-(b*a^2/2)*(k:ℝ)) := by
    simpa using summable_pow_mul_exp_neg_nat_mul 0 hq
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_)
    (h.mul_left (exp (b*x^2)))
  rw [← Real.exp_add,Real.exp_le_exp]
  have hn : (k:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show k ≤ k^2 by nlinarith)
  have hp := mul_nonneg hb.le (sq_nonneg (x*2+k*a))
  linarith [mul_le_mul_of_nonneg_left hn hq.le]

theorem summable_shift (x : ℝ) (ha : a ≠ 0) (hb : 0 < b) :
    Summable (fun k : ℤ => exp (-b * (x + k*a)^2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_nat_shift x a ha hb
  · simpa [mul_neg] using summable_nat_shift x (-a) (neg_ne_zero.mpr ha) hb

def linePhase (a x : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((-2*π*(x/a)*k:ℝ) * Complex.I)

def lineWave (a b x : ℝ) (k : ℤ) : ℂ :=
  (exp (-(π^2/(a^2*b)) * (k:ℝ)^2) : ℂ) * linePhase a x k

theorem summable_wave (x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Summable (lineWave a b x) := by
  apply Summable.of_norm
  have h := summable_shift 0 (by norm_num : (1:ℝ) ≠ 0)
    (show 0 < π^2/(a^2*b) by positivity)
  simpa only [lineWave, linePhase, norm_mul, Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_one,zero_add] using h

theorem line_poisson (x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∑' k : ℤ, (exp (-b * (x + k*a)^2) : ℂ)) =
      (√(π/(a^2*b)):ℂ) * ∑' k : ℤ, lineWave a b x k := by
  let w := π/(a^2*b)
  have hw : 0 < w := by unfold w; positivity
  let z := -Complex.I * ((x/a : ℝ):ℂ)
  have h := Complex.tsum_exp_neg_quadratic (show 0 < (w:ℂ).re from hw) z
  have hl (k : ℤ) : Complex.exp (-(π:ℂ)*w*(k:ℂ)^2 + 2*π*z*k) = lineWave a b x k := by
    rw [lineWave,linePhase,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    dsimp [z,w]
    push_cast
    ring
  have hr (k : ℤ) : Complex.exp (-(π:ℂ)/w*((k:ℂ)+Complex.I*z)^2) =
      (exp (-b * (x+k*a)^2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hz : Complex.I*z = ((x/a:ℝ):ℂ) := by
      unfold z
      rw [← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
    rw [hz]
    dsimp [w]
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
    have h₁ : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have h₂ : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring
  have he : (w:ℂ) ^ (1/2:ℂ) = (√w:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hw.le]
    norm_num
  simp only [hl,hr,he] at h
  have hn : (√w:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hw).ne'
  rw [h,← mul_assoc,mul_one_div_cancel hn,one_mul]

theorem coordinate_product {n : ℕ} (f : Fin n → ℤ → ℂ) (h : ∀ i, Summable (f i)) :
    HasSum (fun k : Fin n → ℤ => ∏ i, f i (k i)) (∏ i, ∑' z, f i z) := by
  induction n with
  | zero =>
    have he : (fun k : Fin 0 → ℤ => ∏ i, f i (k i)) = fun _ => 1 := by ext; simp
    rw [he]
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    let g : (Fin n → ℤ) → ℂ := fun k => ∏ i : Fin n, f i.succ (k i)
    have hg := ih (fun i => f i.succ) (fun i => h _)
    have hs : Summable g := hg.summable
    have hp := (h 0).hasSum.mul hg (summable_mul_of_summable_norm (h 0).norm hs.norm)
    rw [← e.hasSum_iff,Fin.prod_univ_succ]
    convert hp using 1
    funext k
    rw [Function.comp_apply, Fin.prod_univ_succ]
    simp [e,Fin.consEquiv]

end SpherePacking7.Spectral
