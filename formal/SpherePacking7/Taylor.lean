module

public import SpherePacking7.PolyAlgebra
public import SpherePacking7.Potential

/-! Uniform exponential remainder on the whole neighbour range. Complex.exp_bound' is applied to the real embedding with n = 71. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open IntPoly

def tay : ℕ → Coeff
  | 0 => [1]
  | n+1 => IntPoly.scale (n+1:ℤ) (tay n) ++ [1]

def approxExp (n : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (n+1), t^j/(Nat.factorial j:ℝ)

theorem value_one_append (p : Coeff) (t : ℝ) :
    value (p ++ [1]) t = value p t + t^p.length := by
  induction p with
  | nil => simp [value]
  | cons z p ih =>
    simp only [List.cons_append,value,List.length_cons,pow_succ,ih]
    ring

theorem tay_length (n : ℕ) : (tay n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tay,IntPoly.scale,ih]

theorem value_tay (n : ℕ) (t : ℝ) :
    value (tay n) t = (n.factorial:ℝ) * approxExp n t := by
  induction n with
  | zero => simp [tay,value,approxExp]
  | succ n ih =>
    have hr : approxExp (n+1) t = approxExp n t + t^(n+1) / ((n+1).factorial:ℝ) := by
      simp only [approxExp]
      rw [Finset.sum_range_succ]
    rw [tay,value_one_append,value_scale,ih,hr]
    have he : (IntPoly.scale (n+1:ℤ) (tay n)).length = n+1 := by
      simp [IntPoly.scale,tay_length]
    rw [he,mul_add,mul_div_cancel₀ _ (by positivity)]
    rw [Nat.factorial_succ]
    push_cast
    ring

theorem exp_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 12) :
    |exp t - approxExp 70 t| ≤ 1/10^24 := by
  have hm : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have h := Complex.exp_bound' (x:=(t:ℂ)) (n:=71) (by rw [hm];norm_num;linarith)
  have he : ‖((exp t - approxExp 70 t:ℝ):ℂ)‖ = |exp t - approxExp 70 t| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [← he,approxExp]
  push_cast
  rw [hm] at h
  refine le_trans h ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hu 71) (by positivity)) (by norm_num)) ?_
  norm_num [Nat.factorial]

theorem approx_range {d : ℝ} (hd : 2 ≤ d) (hu : d ≤ E₄) :
    |exp (beta*d^2) - approxExp 70 (beta*d^2)| ≤ 1/10^24 := by
  have hp := beta_pos
  apply exp_error (by positivity)
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ d) hu 2
  norm_num [beta,E₄] at *
  linarith

theorem absorption {d y : ℝ} (hd : 2 ≤ d) (hu : d ≤ E₄)
    (hy : |y| ≤ 1)
    (hn : y * approxExp 70 (beta*d^2) + radialPoly false (beta*d^2) + 1/10^24 < 0) :
    y + g d < 0 := by
  have he := abs_mul y (exp (beta*d^2) - approxExp 70 (beta*d^2))
  have ht := mul_le_mul hy (approx_range hd hu) (abs_nonneg _) (by norm_num)
  rw [← he,one_mul] at ht
  have ht' := (abs_le.mp ht).2
  apply (mul_lt_mul_iff_right₀ (exp_pos (beta*d^2))).mp
  rw [g,kernelRad,Real.exp_neg,mul_add,← mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',one_mul,mul_zero]
  linarith

end SpherePacking7.Spectral
