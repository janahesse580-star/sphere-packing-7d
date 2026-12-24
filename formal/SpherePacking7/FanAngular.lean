module

public import SpherePacking7.FanDisk

/-! The normalized areas of cones sum to a full turn. This is derived from the disk integral, so no ordering of the polygon vertices is assumed. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Real

theorem angle_primitive {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    (∫ x in a..b, h/(h^2+x^2)) = arctan (b/h) - arctan (a/h) := by
  have hd (x : ℝ) : HasDerivAt (fun t => arctan (t/h)) (h/(h^2+x^2)) x := by
    have he := (hasDerivAt_arctan (x/h)).comp x ((hasDerivAt_id' x).div_const h)
    refine he.congr_deriv ?_
    field_simp
  have hc : Continuous (fun x : ℝ => h/(h^2+x^2)) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)

variable {C : Cell} {F : Face C 2} {p : E 2} (s : Side F p)

theorem Side.angle_nonneg : 0 ≤ s.angle :=
  sub_nonneg.mpr (arctan_mono (div_le_div_of_nonneg_right s.lr s.h_pos.le))

theorem Side.disk_int {r : ℝ} (hr : 0 < r) (hs : r ≤ s.h) :
    s.h * (∫ x in s.l..s.r, flux (disk p r) p s.val (line x)) = r^2/2*s.angle := by
  rw [← intervalIntegral.integral_const_mul]
  simp only [s.disk_value hr hs,intervalIntegral.integral_const_mul,
    angle_primitive s.h_pos,Side.angle]

theorem small_disk (hi : F.Interior p) :
    ∃ r > 0, closedBall p r ⊆ F.region ∧ ∀ s : Side F p, r ≤ s.h := by
  obtain ⟨ε,hε,he⟩ := hi.ball
  have he' : ∀ᶠ z in 𝓝[>] (0:ℝ), z < ε := eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε)
  have ha : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ s : Side F p, z ≤ s.h := by
    rw [eventually_all]
    intro s
    exact eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds s.h_pos)
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨r,hr,hu,h⟩ := (hh.and (he'.and ha)).exists
  exact ⟨r,hr,(closedBall_subset_ball hu).trans he,h⟩

theorem angle_sum (hi : F.Interior p) : ∑ s : Side F p, s.angle = 2*π := by
  obtain ⟨r,hr,hc,hh⟩ := small_disk hi
  have ha := (F.form hi.1).integrate (diskBound p r)
  rw [diskInt hr hc,side_sum F p (flux (disk p r) p)] at ha
  have hw : r^2 * π = ∑ s : Side F p, r^2/2*s.angle :=
    ha.trans (Finset.sum_congr rfl fun s _ => s.disk_int hr (hh s))
  rw [← Finset.mul_sum] at hw
  apply mul_left_cancel₀ (show r^2/2 ≠ 0 by positivity)
  rw [← hw]
  ring

end SpherePacking7.Fan
