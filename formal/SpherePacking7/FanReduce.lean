module

public import SpherePacking7.FanAlong

/-! From the signed area sum over incidences to the full two-dimensional estimate. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


theorem integral_affine (f : ℝ → ℝ) (x y : ℝ) :
    (∫ v in x..y, f v) = (y-x) * ∫ t in (0:ℝ)..1, f (x+t*(y-x)) := by
  by_cases h : y-x = 0
  · rw [sub_eq_zero.mp h]
    simp
  have hh := intervalIntegral.integral_comp_add_mul (a:=(0:ℝ)) (b:=1) f h x
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hh
  conv_rhs => enter [2,1,t];rw [mul_comm t]
  rw [hh,mul_inv_cancel_left₀ h]

theorem split :
    (∫ v in s.l..s.r, s.g v) =
      ∑ b : Bool, s.len b * ∫ t in (0:ℝ)..1, s.g (s.sample b t) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (s.g_cont.intervalIntegrable s.l s.m)
    (s.g_cont.intervalIntegrable s.m s.r),intervalIntegral.integral_symm s.m s.l,
    integral_affine s.g s.m s.l,integral_affine s.g s.m s.r,Fintype.sum_bool]
  have hl : s.len false = -(s.l-s.m) := abs_of_nonpos (sub_nonpos.mpr s.lm)
  have hr : s.len true = s.r-s.m := abs_of_nonneg (sub_nonneg.mpr s.mr)
  rw [hl,hr,neg_mul,add_comm]
  rfl

theorem estimate (hp : F.Apex p) :
    J * ∑ b : Bool, s.term b ≤ s.h * ∫ v in s.l..s.r, s.g v := by
  rw [s.split,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have hh := mul_le_mul_of_nonneg_left (s.incident hp b) (s.w_nonneg b)
  unfold term
  unfold w at hh ⊢
  linarith only [hh]

end Side

def Balance (F : Face C 2) (p : E 2) := 0 ≤ ∑ s : Side F p, ∑ b : Bool, s.term b

theorem Balance.good (hp : F.Apex p) (h : Balance F p) : F.Good := by
  unfold Face.Good
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < (1:ℕ)+1 by norm_num)
  rw [F.integrate p hp.1, side_sum F p (F.flow p)]
  have he := mul_nonneg J_pos.le h
  unfold Balance at h
  rw [Finset.mul_sum] at he
  exact he.trans (Finset.sum_le_sum fun s _ => s.estimate hp)

end SpherePacking7.Fan
