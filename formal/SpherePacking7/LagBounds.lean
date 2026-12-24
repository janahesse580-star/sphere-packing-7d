module

public import SpherePacking7.Laguerre

/-! Subexponential growth of the radial polynomials. Both a Gaussian wave and its dilation derivative have an integrable common envelope. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

def Slow (p : ℝ → ℝ) : Prop := ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧
  ∀ t : ℝ, 0 ≤ t → |p t| ≤ C * exp (d*t)

namespace Slow

variable {p q : ℝ → ℝ}

theorem const (a : ℝ) : Slow (fun _ => a) := by
  intro d hd
  exact ⟨|a|,abs_nonneg _,fun _ ht =>
    le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr (mul_nonneg hd.le ht))⟩

theorem arg : Slow (fun t => t) := by
  intro d hd
  refine ⟨d⁻¹,by positivity,?_⟩
  intro t ht
  rw [abs_of_nonneg ht,le_inv_mul_iff₀ hd]
  linarith [Real.add_one_le_exp (d*t)]

theorem mul (hp : Slow p) (hq : Slow q) : Slow (fun t => p t * q t) := by
  intro d hd
  obtain ⟨C,hC,h⟩ := hp (d/2) (by positivity)
  obtain ⟨D,hD,h'⟩ := hq (d/2) (by positivity)
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  intro t ht
  rw [abs_mul]
  apply le_trans (mul_le_mul (h t ht) (h' t ht) (abs_nonneg _) (by positivity))
  rw [mul_mul_mul_comm,← exp_add,show d/2*t+d/2*t=d*t by ring]

theorem sub (hp : Slow p) (hq : Slow q) : Slow (fun t => p t - q t) := by
  intro d hd
  obtain ⟨C,hC,h⟩ := hp d hd
  obtain ⟨D,hD,h'⟩ := hq d hd
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro t ht
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ ht) (h' _ ht))

theorem div (hp : Slow p) (a : ℝ) : Slow (fun t => p t / a) := by
  simp only [div_eq_mul_inv]
  exact hp.mul (const _)

theorem gaussian (hp : Slow p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 ≤ t → |exp (-t) * p t| ≤ C * exp (-t/2) := by
  obtain ⟨C,hC,h⟩ := hp (1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro t ht
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (h t ht) (exp_pos _).le).trans_eq (by
    rw [mul_left_comm,← exp_add,show -t + 1/2*t = -t/2 by ring])

end Slow

theorem lag_slow (j : ℕ) : Slow (lag j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact Slow.const 1
  | one => exact ((Slow.const 7).sub ((Slow.const 4).mul Slow.arg)).div 7
  | more k h₁ h₂ =>
    exact ((((Slow.const _).sub ((Slow.const 4).mul Slow.arg)).mul h₂).sub
      ((Slow.const _).mul h₁)).div _

theorem wave_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → |wave j t| ≤ C * exp (-t/2) :=
  (lag_slow j).gaussian

theorem diffWave_bound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    |diffWave j t| ≤ C * exp (-t/2) := by
  have h := ((((Slow.const (2*(j:ℝ)+7)).mul (lag_slow (j+1))).sub
    ((Slow.const 7).mul (lag_slow j))).sub ((Slow.const (2*(j:ℝ))).mul (lag_slow (j-1)))).gaussian
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun t ht => ?_⟩
  apply le_trans _ (h t ht)
  unfold diffWave wave
  apply le_of_eq
  congr 1
  ring

theorem diffWave_cont (j : ℕ) : Continuous (diffWave j) :=
  ((continuous_const.mul (wave_cont (j+1))).sub (continuous_const.mul (wave_cont j))).sub
    (continuous_const.mul (wave_cont (j-1)))

end SpherePacking7.Spectral
