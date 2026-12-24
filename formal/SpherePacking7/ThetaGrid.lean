module

public import SpherePacking7.ThetaLine

/-! Seven-dimensional Gaussian Poisson summation, with absolute convergence and explicit phase cancellation. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open scoped ComplexConjugate

def radius (a : ℝ) (x : Space) (k : Grid) := ‖x + step a k‖ ^ 2
def dualRad (a : ℝ) (k : Grid) := π^2/a^2 * ‖step 1 k‖^2
def phase (a : ℝ) (x : Space) (k : Grid) := ∏ i, linePhase a (x i) (k i)
def mass (b : ℝ) := (√(π/b))^7

variable {a b : ℝ}

theorem radius_nonneg (a : ℝ) (x : Space) (k : Grid) : 0 ≤ radius a x k := sq_nonneg _
theorem dual_nonneg (a : ℝ) (k : Grid) : 0 ≤ dualRad a k := by unfold dualRad; positivity
theorem mass_pos (hb : 0 < b) : 0 < mass b := by unfold mass; positivity

theorem phase_norm (a : ℝ) (x : Space) (k : Grid) : ‖phase a x k‖ = 1 := by
  simp only [phase,norm_prod,linePhase,Complex.norm_exp_ofReal_mul_I,Finset.prod_const_one]

theorem phase_zero (a : ℝ) (x : Space) : phase a x 0 = 1 := by
  simp [phase,linePhase]

theorem phase_sub (a : ℝ) (x y : Space) (k : Grid) :
    phase a (x-y) k = phase a x k * conj (phase a y k) := by
  rw [phase,phase,phase,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [linePhase,linePhase,linePhase,← Complex.exp_conj,← Complex.exp_add,
    map_mul,Complex.conj_ofReal,Complex.conj_I,PiLp.sub_apply]
  congr 1
  push_cast
  ring

theorem grid_gauss (a b : ℝ) (x : Space) (k : Grid) :
    (exp (-b * radius a x k) : ℂ) = ∏ i, (exp (-b * (x i + k i*a)^2) : ℂ) := by
  rw [radius,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  rfl

theorem grid_wave (a b : ℝ) (x : Space) (k : Grid) :
    (exp (-(1/b)*dualRad a k):ℂ) * phase a x k = ∏ i, lineWave a b (x i) (k i) := by
  simp only [lineWave, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum]
  unfold phase
  congr 3
  rw [dualRad, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [step_apply,mul_one]
  ring

theorem grid_sum (ha : 0 < a) (hb : 0 < b) (x : Space) :
    Summable fun k => exp (-b * radius a x k) := by
  rw [← Complex.summable_ofReal]
  simp_rw [grid_gauss]
  exact (coordinate_product (fun i (k : ℤ) => (exp (-b * (x i + k*a)^2) : ℂ))
    (fun i => Complex.summable_ofReal.mpr (summable_shift _ ha.ne' hb))).summable

theorem dual_sum (ha : 0 < a) (hb : 0 < b) :
    Summable fun k => exp (-b * dualRad a k) := by
  have h := grid_sum (by norm_num : (0:ℝ) < 1)
    (show 0 < b * (π^2/a^2) by positivity) 0
  unfold dualRad
  simpa only [radius, zero_add,neg_mul,mul_assoc] using h

theorem theta (ha : 0 < a) (hb : 0 < b) (x : Space) :
    (∑' k, (exp (-b * radius a x k):ℂ)) =
    (mass b:ℂ) / a^7 * ∑' k, (exp (-(1/b) * dualRad a k):ℂ) * phase a x k := by
  have hg := coordinate_product (fun i (k : ℤ) => (exp (-b * (x i + k*a)^2) : ℂ))
    (fun i => Complex.summable_ofReal.mpr (summable_shift _ ha.ne' hb))
  have hw := coordinate_product (fun i => lineWave a b (x i)) (fun _ => summable_wave _ ha hb)
  simp_rw [grid_gauss,grid_wave]
  rw [hg.tsum_eq,hw.tsum_eq]
  simp_rw [fun i => line_poisson (x i) ha hb]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hm : √(π/(a^2*b)) = √(π/b)/a := by
    rw [show π/(a^2*b) = (π/b)/a^2 by ring,Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  rw [hm,mass,Complex.ofReal_div,Complex.ofReal_pow,div_pow]

end SpherePacking7.Spectral
