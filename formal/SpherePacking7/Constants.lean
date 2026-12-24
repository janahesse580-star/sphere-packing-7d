module

public import SpherePacking7.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Basic

/-! Fixed real constants of the checked R140 bound. All decimal comparisons below are rational. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

def Q : ℝ := 81/50
def R : ℝ := Real.sqrt Q
def Fext : ℝ := 2805474856/10^13
def theta : ℝ := 106613798993/10^10
def epsTail : ℝ := 2929/12907950
def Ltail : ℝ := (Nat.choose 2000 3 : ℝ) * epsTail^5/2
def gSelf : ℝ := 2435455380809/125000000000000
def pSharp0 : ℝ := 16803837047543/200000000000000
def gHatZero : ℝ := Real.sqrt ((4*Real.pi/7)^7) * pSharp0
def linCoeff : ℝ := V * R^7 - theta - Ltail - gSelf
def quad (r : ℝ) : ℝ := r * linCoeff + r^2 * gHatZero

def E₀ : ℝ := 2
def E₁ : ℝ := 401/200
def E₂ : ℝ := 107/50
def E₃ : ℝ := 471/200
def E₄ : ℝ := 1273/500

theorem Q_pos : 0 < Q := by norm_num [Q]
theorem R_pos : 0 < R := Real.sqrt_pos.mpr Q_pos
theorem R_sq : R^2 = Q := Real.sq_sqrt Q_pos.le
theorem one_lt_R : 1 < R := by apply Real.lt_sqrt_of_sq_lt; norm_num [Q]
theorem two_R_lt_cut : 2 * R < E₄ := by
  have hs := R_sq
  unfold Q at hs
  unfold E₄
  nlinarith

theorem Fext_interval : 0 < Fext ∧ Fext < 1 := by norm_num [Fext]
theorem epsTail_interval : 0 < epsTail ∧ epsTail < 1/800 := by norm_num [epsTail]
theorem tail_count : Nat.choose 2000 3 = 1331334000 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem Ltail_interval : 0 < Ltail ∧ Ltail < 4005/10^13 := by
  norm_num [Ltail,epsTail,tail_count]

theorem gHatZero_pos : 0 < gHatZero := by unfold gHatZero pSharp0; positivity

theorem cut_order : E₀ < E₁ ∧ E₁ < E₂ ∧ E₂ < E₃ ∧ E₃ < E₄ ∧ E₄^2 < 8 := by
  norm_num [E₀,E₁,E₂,E₃,E₄]

namespace Comparison

def piLo : ℝ := 3141592653589793238 / 10^18
def piHi : ℝ := 3141592653589793239 / 10^18
def VLo : ℝ := piLo ^ 3 * 16 / 105
def VHi : ℝ := piHi ^ 3 * 16 / 105
def RLo : ℝ := 1272792206135785543 / 10^18
def sqrtLo : ℝ := 77516005350849350202364670622130189 / 10^34
def ALo : ℝ := VLo * RLo^7 - theta - Ltail - gSelf
def BLo : ℝ := sqrtLo * pSharp0
def rLo : ℝ := U / VHi

theorem pi_bounds : piLo ≤ Real.pi ∧ Real.pi ≤ piHi := by
  unfold piLo piHi
  constructor
  · exact le_trans (by norm_num : (3141592653589793238:ℝ)/10^18 ≤ 3.14159265358979323846)
      Real.pi_gt_d20.le
  · exact Real.pi_lt_d20.le.trans (by norm_num)

theorem V_bounds : VLo ≤ V ∧ V ≤ VHi := by
  have hp : 0 < piLo := by norm_num [piLo]
  unfold VLo V VHi
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le pi_bounds.1 3) (by norm_num)) (by norm_num),
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ Real.pi_pos.le pi_bounds.2 3) (by norm_num)) (by norm_num)⟩

theorem R_lower : RLo ≤ R :=
  Real.le_sqrt_of_sq_le (by norm_num [RLo,Q])

theorem sqrt_lower : sqrtLo ≤ Real.sqrt ((4 * Real.pi / 7)^7) := by
  apply Real.le_sqrt_of_sq_le
  calc
    sqrtLo^2 ≤ (4*piLo/7)^7 := by norm_num [sqrtLo,piLo]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num [piLo])
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pi_bounds.1 (by norm_num))
        (by norm_num)) _

theorem A_lower : 0 < ALo ∧ ALo ≤ linCoeff := by
  constructor
  · norm_num [ALo,VLo,piLo,RLo,theta,Ltail,tail_count,epsTail,gSelf]
  · unfold ALo linCoeff
    have h := mul_le_mul V_bounds.1
      (pow_le_pow_left₀ (by norm_num [RLo]) R_lower 7) (by unfold RLo; positivity) V_pos.le
    linarith

theorem B_lower : 0 < BLo ∧ BLo ≤ gHatZero := by
  exact ⟨by norm_num [BLo,sqrtLo,pSharp0],
    mul_le_mul_of_nonneg_right sqrt_lower (by norm_num [pSharp0])⟩

theorem r_lower : 0 < rLo ∧ rLo ≤ U/V := by
  unfold rLo
  exact ⟨div_pos U_pos (V_pos.trans_le V_bounds.2),
    div_le_div_of_nonneg_left U_pos.le V_pos V_bounds.2⟩

set_option maxHeartbeats 3200000 in
theorem rational_excess : 811 / 10^12 < rLo * ALo + rLo^2 * BLo - (1-Fext) := by
  norm_num [rLo,U,VHi,piHi,ALo,VLo,piLo,RLo,theta,Ltail,tail_count,epsTail,gSelf,
    BLo,sqrtLo,pSharp0,Fext]

end Comparison

open Comparison

theorem linCoeff_pos : 0 < linCoeff := A_lower.1.trans_le A_lower.2

theorem quad_excess : 811 / 10^12 < quad (U/V) - (1-Fext) := by
  have hr := r_lower.1.trans_le r_lower.2
  apply lt_of_lt_of_le rational_excess
  exact sub_le_sub (add_le_add
    (mul_le_mul r_lower.2 A_lower.2 A_lower.1.le hr.le)
    (mul_le_mul (pow_le_pow_left₀ r_lower.1.le r_lower.2 2) B_lower.2 B_lower.1.le (sq_nonneg _))) le_rfl

theorem quad_strict : StrictMonoOn quad (Ici 0) := by
  intro a ha b _ hab
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hab linCoeff_pos)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab.le 2) gHatZero_pos.le)

theorem density_lt_of_quad {r : ℝ} (h : quad r ≤ 1 - Fext) : r * V < U := by
  rw [← lt_div_iff₀ V_pos]
  by_contra! hle
  have hp := div_pos U_pos V_pos
  have ht := quad_strict.monotoneOn (mem_Ici.mpr hp.le) (mem_Ici.mpr (hp.le.trans hle)) hle
  linarith [quad_excess]

end SpherePacking7
