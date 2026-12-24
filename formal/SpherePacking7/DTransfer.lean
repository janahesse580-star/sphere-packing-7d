module

public import SpherePacking7.DData

/-! Transfer of the integral and exponential bounds to the two exact sign checks per shell. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

open IntPoly Spectral Slice

set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

theorem shell_interval {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ E₄) :
    lo (shell x) ≤ x ∧ x ≤ hi (shell x) := by
  generalize he : shell x = s
  fin_cases s
  · exact ⟨hl,((shell_zero x).mp he).le⟩
  · exact ⟨((shell_one x).mp he).1,((shell_one x).mp he).2.le⟩
  · exact ⟨((shell_two x).mp he).1,((shell_two x).mp he).2.le⟩
  · exact ⟨(shell_three x).mp he,hu⟩

theorem dIndex_lower (s : Shell) (x : ℝ) (hl : lo s ≤ x) (hu : x ≤ hi s) :
    0 < value (IntPoly.add [dDen] (dIndex s)) x := by
  fin_cases s
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2000) (h:=2005) (by decide)
      [5] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2005) (h:=2140) (by decide)
      [135] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2140) (h:=2355) (by decide)
      [215] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2355) (h:=2546) (by decide)
      [191] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)

theorem dIndex_upper (s : Shell) (x : ℝ) (hl : lo s ≤ x) (hu : x ≤ hi s) :
    0 < value (IntPoly.add [dDen] (IntPoly.scale (-1) (dIndex s))) x := by
  fin_cases s
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2000) (h:=2005) (by decide)
      [5] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2005) (h:=2140) (by decide)
      [135] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2140) (h:=2355) (by decide)
      [215] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)
  · norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
    exact verify (d:=1000) (l:=2355) (h:=2546) (by decide)
      [191] (by decide +kernel) x (by push_cast; linarith) (by push_cast; linarith)

theorem dUpper_bound {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ E₄) : |dUpper x| ≤ 1 := by
  obtain ⟨h,k⟩ := shell_interval hl hu
  have hlo := dIndex_lower _ _ h k
  have hhi := dIndex_upper _ _ h k
  simp only [value_add,value_scale,value_dIndex,value,Int.cast_neg,Int.cast_one] at hlo hhi
  have hp : 0 < (dDen:ℝ) := by exact_mod_cast dDen_pos
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hp).mp <;> linarith

theorem residual_identity (x : ℝ) : value (residual (shell x)) x =
    -((dDen:ℝ)*expDen*radDen*10^24) *
    (dUpper x * approxExp 70 (beta*x^2) + radialPoly false (beta*x^2) + 1/10^24) := by
  rw [residual,value_add,value_scale,value_mul,value_dIndex,
    value_subSq _ _ (by decide),value_tay,value_add,value_scale,value_subSq _ _ (by decide),
    value,value,plain_eq,beta,expDen,radDen]
  push_cast
  ring

theorem dEstimate {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ E₄)
    (hr : 0 < value (residual (shell x)) x) : sPlus x + g x + chargeD x < 0 := by
  have hp : 0 < (dDen:ℝ)*expDen*radDen*10^24 := by
    have h₁ : 0 < (dDen:ℝ) := by exact_mod_cast dDen_pos
    have h₂ : 0 < (expDen:ℝ) := by exact_mod_cast (show 0 < expDen by decide +kernel)
    have h₃ : 0 < (radDen:ℝ) := by exact_mod_cast (show 0 < radDen by decide +kernel)
    positivity
  rw [residual_identity,neg_mul,neg_pos] at hr
  have hn := absorption hl hu (dUpper_bound hl hu) (neg_of_mul_neg_right hr hp.le)
  unfold dUpper at hn
  linarith [sUp_ge (by linarith : 0 ≤ x)]

end SpherePacking7.R140
