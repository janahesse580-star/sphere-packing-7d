module

public import SpherePacking7.FanSides

/-! Integrating a small disk against the same cones determines their angular widths. Coordinates are relative to the perpendicular projection onto each line. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Real

def disk (p : E 2) (r : ℝ) := (closedBall p r).indicator (fun _ => (1:ℝ))

theorem diskBound (p : E 2) (r : ℝ) : BoundedFn (disk p r) := by
  refine ⟨measurable_const.indicator measurableSet_closedBall,1,fun x => ?_⟩
  by_cases h : x ∈ closedBall p r
  · simp [disk,h]
  · simp [disk,h]

theorem diskInt {p : E 2} {r : ℝ} {S : Set (E 2)} (hr : 0 < r) (h : closedBall p r ⊆ S) :
    (∫ z in S, disk p r z) = r^2 * π := by
  rw [disk,setIntegral_indicator measurableSet_closedBall,inter_eq_right.mpr h,
    setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofReal pi_pos.le]

theorem unitTrace {p z : E 2} {r : ℝ} (hr : 0 < r) (hz : r ≤ dist z p) :
    (∫ t in (0:ℝ)..1, t * disk p r (ray p z t)) = r^2/(2*dist z p^2) := by
  have hd := hr.trans_le hz
  let b := r/dist z p
  have hb : 0 < b := div_pos hr hd
  have hu : b ≤ 1 := (div_le_one hd).mpr hz
  have ht : Set.EqOn (fun t => t * disk p r (ray p z t))
      ((Ioc (0:ℝ) b).indicator fun t => t) (Ioc (0:ℝ) 1) := by
    intro t h
    have he : ray p z t ∈ closedBall p r ↔ t ≤ b := by
      rw [mem_closedBall,dist_ray p z h.1.le,← le_div_iff₀ hd]
    simp only [disk,indicator,he,mem_Ioc,h.1,true_and]
    split <;> simp
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_fun measurableSet_Ioc ht,
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioc le_rfl hu),
    ← intervalIntegral.integral_of_le hb.le,integral_id]
  unfold b
  ring

variable {C : Cell} {F : Face C 2} {p : E 2} (s : Side F p)

def Side.angle := arctan (s.r/s.h) - arctan (s.l/s.h)

theorem Side.disk_value {r : ℝ} (hr : 0 < r) (hs : r ≤ s.h) (x : ℝ) :
    s.h * flux (disk p r) p s.val (line x) =
      (r^2/2)*(s.h/(s.h^2+x^2)) := by
  have he : r ≤ dist (s.point x) p := by
    nlinarith [s.sq_point x,s.h_pos,dist_nonneg (x:=s.point x) (y:=p)]
  change s.h * (∫ t in (0:ℝ)..1, t^1 * disk p r (ray p (s.point x) t)) = _
  simp only [pow_one,unitTrace hr he,s.sq_point]
  have hh := s.h_pos
  field_simp

end SpherePacking7.Fan
