module

public import SpherePacking7.Constants
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Normalized Lⱼ^(5/2)(2t), the dilation identity, and a Gaussian majorant. The argument t is allowed to be zero. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

def recur (j t f g : ℝ) := ((4*j+7-4*t)*f - 2*j*g)/(2*j+7)

def lag : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => (7-4*t)/7
  | j+2, t => recur (j+1) t (lag (j+1) t) (lag j t)

theorem lag_next (j : ℕ) (t : ℝ) :
    lag (j+1) t = recur j t (lag j t) (lag (j-1) t) := by
  cases j with
  | zero => simp [lag,recur]
  | succ j => rw [lag,Nat.succ_sub_one,Nat.cast_succ]

theorem lag_recurrence (j : ℕ) (t : ℝ) :
    (2*(j:ℝ)+7) * lag (j+1) t = (4*j+7-4*t)*lag j t - 2*j*lag (j-1) t := by
  rw [lag_next,recur,mul_div_cancel₀ _ (by positivity)]

theorem lag_zero (j : ℕ) : lag j 0 = 1 := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => norm_num [lag]
  | more j hj hk =>
    rw [lag,hj,hk,recur]
    field_simp
    ring

theorem lag_diff (j : ℕ) : Differentiable ℝ (lag j) := by
  induction j using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one =>
    change Differentiable ℝ (fun t : ℝ => (7-4*t)/7)
    fun_prop
  | more j hj hk =>
    change Differentiable ℝ (fun t => recur (j+1) t (lag (j+1) t) (lag j t))
    unfold recur
    fun_prop

theorem lag_deriv_next (j : ℕ) (t : ℝ) :
    deriv (lag (j+1)) t =
      (-4*lag j t + (4*j+7-4*t) * deriv (lag j) t - 2*j*deriv (lag (j-1)) t)/(2*j+7) := by
  have h1 : HasDerivAt (fun x : ℝ => 4*(j:ℝ)+7-4*x) (-4) t := by
    have hd := (hasDerivAt_const t (4*(j:ℝ)+7)).sub ((hasDerivAt_id' t).const_mul 4)
    rw [mul_one,zero_sub] at hd
    exact hd
  have ht := ((h1.mul (lag_diff j t).hasDerivAt).sub
    ((lag_diff (j-1) t).hasDerivAt.const_mul (2*(j:ℝ)))).div_const (2*(j:ℝ)+7)
  rw [show lag (j+1) = _ from funext (lag_next j)]
  exact ht.deriv

set_option maxHeartbeats 600000 in
theorem lag_dilate (j : ℕ) (t : ℝ) :
    t * deriv (lag j) t = (j:ℝ) * (lag j t - lag (j-1) t) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    change t * deriv (fun _ : ℝ => (1:ℝ)) t = _
    simp
  | one =>
    have h : deriv (lag 0) t = 0 := deriv_const t 1
    have hd := lag_deriv_next 0 t
    rw [Nat.zero_sub,h] at hd
    rw [show (1:ℕ)=0+1 from rfl,hd]
    norm_num [lag]
    ring
  | more j hj hk =>
    rw [lag_deriv_next (j+1),lag_next (j+1),Nat.succ_sub_one (j+1),Nat.succ_sub_one j,
      Nat.cast_succ,Nat.cast_succ,recur]
    rw [Nat.succ_sub_one,Nat.cast_succ] at hk
    have ha := lag_recurrence j t
    push_cast
    field_simp
    linear_combination (4*((j:ℝ)+1)+7-4*t)*hk - 2*((j:ℝ)+1)*hj + ((j:ℝ)+1)*ha

def wave (j : ℕ) (t : ℝ) := exp (-t) * lag j t

theorem wave_zero (j : ℕ) : wave j 0 = 1 := by simp [wave,lag_zero]
theorem wave_base (t : ℝ) : wave 0 t = exp (-t) := by simp [wave,lag]

theorem wave_cont (j : ℕ) : Continuous (wave j) :=
  (Real.continuous_exp.comp continuous_id.neg).mul (lag_diff j).continuous

def diffWave (j : ℕ) (t : ℝ) :=
  (2*(j:ℝ)+7)*wave (j+1) t - 7*wave j t - 2*j*wave (j-1) t

theorem wave_parameter (j : ℕ) (t : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun z : ℝ => wave j (z*t)) (diffWave j (b*t)/(4*b)) b := by
  have hp := (((hasDerivAt_id' (b*t)).neg.exp).mul (lag_diff j (b*t)).hasDerivAt).comp b
    ((hasDerivAt_id' b).mul_const t)
  have he : diffWave j (b*t)/(4*b) =
      (exp (-(b*t)) * -1 * lag j (b*t) + exp (-(b*t)) * deriv (lag j) (b*t)) * (1*t) := by
    unfold diffWave wave
    apply (div_eq_iff (by positivity : 4*b ≠ 0)).mpr
    linear_combination exp (-(b*t)) * lag_recurrence j (b*t) -
      4*exp (-(b*t)) * lag_dilate j (b*t)
  rw [he]
  exact hp

end SpherePacking7.Spectral
