module

public import SpherePacking7.Slicing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Single caps. The slice uses an open six-ball, and the extended integral has a fourth order zero at tangency. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Slice

open Real

def sRaw (h : ℝ) := 16/35*R^7 - Q^3*h + Q^2*h^3 - 3/5*Q*h^5 + h^7/7
def sPlus (d : ℝ) := π^3/6 * sRaw (d/2)

theorem sRaw_factor (h : ℝ) :
    sRaw h = (h-R)^4 * (5*h^3 + 20*R*h^2 + 29*R^2*h + 16*R^3)/35 := by
  rw [sRaw,← R_sq]
  ring

theorem sRaw_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ sRaw h := by
  have := R_pos
  rw [sRaw_factor]
  positivity

theorem sPlus_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ sPlus d :=
  mul_nonneg (by positivity) (sRaw_nonneg (by positivity))

theorem ball_six (x : E 6) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^6 * (π^3/6) := by
  rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=3) (by simp) x,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

variable {x y : Space}

theorem fiber_cap (hxy : x ≠ y) (t : ℝ) (w : E 6) :
    w ∈ fiber x (direction x y) (cap x y) t ↔
      t^2 + ‖w‖^2 < Q ∧ dist x y/2 ≤ t := by
  change frame x (direction x y) (t,w) ∈ cap x y ↔ _
  rw [cap_direction hxy,frame_axis _ (norm_direction hxy),mem_ball,
    ← sq_lt_sq₀ dist_nonneg R_pos.le,frame_sq,R_sq]

theorem cap_slice (hxy : x ≠ y) (t : ℝ) :
    volume.real (fiber x (direction x y) (cap x y) t) =
      (Ico (dist x y/2) R).indicator (fun z => (Q-z^2)^3 * (π^3/6)) t := by
  by_cases h : t ∈ Ico (dist x y/2) R
  · rw [indicator_of_mem h]
    have ht : 0 ≤ t := le_trans (by positivity) h.1
    have hq : 0 < Q - t^2 := sub_pos.mpr (by rw [← R_sq];exact (sq_lt_sq₀ ht R_pos.le).mpr h.2)
    have he : fiber x (direction x y) (cap x y) t = ball (0:E 6) √(Q-t^2) := by
      ext w
      rw [fiber_cap hxy,mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _),
        and_iff_left h.1]
      constructor <;> intro h' <;> linarith
    rw [he,ball_six _ (sqrt_nonneg _),show (6:ℕ) = 2*3 by decide,
      pow_mul,Real.sq_sqrt hq.le]
  · rw [indicator_of_notMem h]
    have he : fiber x (direction x y) (cap x y) t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hw',ht⟩ := (fiber_cap hxy _ _).mp hw
      apply h
      refine ⟨ht,?_⟩
      have hp : 0 ≤ t := le_trans (by positivity) ht
      apply (sq_lt_sq₀ hp R_pos.le).mp
      rw [R_sq]
      linarith [sq_nonneg ‖w‖]
    simp [he]

def sPrim (t : ℝ) := Q^3*t - Q^2*t^3 + 3/5*Q*t^5 - t^7/7

theorem sPrim_deriv (t : ℝ) : HasDerivAt sPrim ((Q-t^2)^3) t := by
  have h := hasDerivAt_id' t
  unfold sPrim
  convert ((((h.const_mul (Q^3)).sub ((h.pow 3).const_mul (Q^2))).add
    ((h.pow 5).const_mul (3/5*Q))).sub ((h.pow 7).div_const 7)) using 1
  norm_num
  ring

theorem single_integral (h : ℝ) : (∫ t in h..R, (Q-t^2)^3) = sRaw h := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=sPrim) (fun t _ => sPrim_deriv t)
    ((by fun_prop : Continuous (fun t : ℝ => (Q-t^2)^3)).intervalIntegrable _ _)]
  unfold sRaw sPrim
  rw [← R_sq]
  ring

theorem cap₁_eq (hxy : x ≠ y) (h : dist x y ≤ 2*R) :
    cap₁ x y = sPlus (dist x y) := by
  rw [cap₁,real_fibers x (direction x y) (measurable_cap x y) (cap_finite x y)]
  simp_rw [cap_slice hxy]
  rw [integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (show dist x y/2 ≤ R by linarith),
    intervalIntegral.integral_mul_const,single_integral,mul_comm,sPlus]

theorem cap₁_le (hxy : x ≠ y) : cap₁ x y ≤ sPlus (dist x y) := by
  rcases le_total (dist x y) (2*R) with h|h
  · exact (cap₁_eq hxy h).le
  rw [cap₁,cap_empty h,measureReal_empty]
  exact sPlus_nonneg dist_nonneg

end SpherePacking7.Slice
