module

public import SpherePacking7.TripleData

/-! Complete the square at half the sum of the normals. The closed-form coarse volume bound is unconditional, with zero volume in all singular cases. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

variable {x i j k y : Space}

def mid (x i j k : Space) := x + (1/2:ℝ) •
  (direction x i + direction x j + direction x k)

def cut (x i y : Space) := ⟪y-x,direction x i⟫ - dist x i/2

def room (x i j k : Space) :=
  budget (dist x i) (dist x j) (dist x k) (cosine x i j) (cosine x i k) (cosine x j k)

def det (x i j k : Space) := determinant (cosine x i j) (cosine x i k) (cosine x j k)

theorem slack_cut (p x i y : Space) :
    slack p (direction x i) (cut x i p) y = cut x i y := by
  simp only [slack,cut,inner_sub_left]
  ring

theorem cut_nonneg (hi : 2 ≤ dist x i) (hy : y ∈ cap x i) : 0 ≤ cut x i y :=
  sub_nonneg.mpr ((cap_direction (dist_pos.mp (by linarith : 0 < dist x i))).mp hy).2

theorem unit_sum_sq {u v w : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖u+v+w‖^2 = 3 + 2*(⟪u,v⟫ + ⟪u,w⟫ + ⟪v,w⟫) := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,hu,hv,hw]
  ring

theorem Separated.dir {x i j k : Space} (h : Separated x i j k) :
    ‖direction x i‖ = 1 ∧ ‖direction x j‖ = 1 ∧ ‖direction x k‖ = 1 := by
  refine ⟨norm_direction (dist_pos.mp ?_),norm_direction (dist_pos.mp ?_),
    norm_direction (dist_pos.mp ?_)⟩ <;> linarith [h.xi,h.xj,h.xk]

theorem det_eq (h : Separated x i j k) :
    det x i j k = gram₃ (direction x i) (direction x j) (direction x k) := by
  obtain ⟨hi,hj,hk⟩ := h.dir
  simp only [det,determinant,gram₃,hi,hj,hk,one_pow,cosine,real_inner_comm]

theorem complete (h : Separated x i j k) (y : Space) :
    dist y (mid x i j k)^2 + cut x i y + cut x j y + cut x k y =
      dist y x^2 - Q + room x i j k := by
  obtain ⟨hi,hj,hk⟩ := h.dir
  rw [mid,dist_eq_norm,← sub_sub,norm_sub_sq_real,norm_smul,mul_pow,unit_sum_sq hi hj hk,
    Real.norm_eq_abs,sq_abs,real_inner_smul_right,inner_add_right,inner_add_right,
    ← dist_eq_norm]
  unfold cut room budget excess shift deviation cosine
  ring

theorem cap_room (h : Separated x i j k) (hy : y ∈ region x i j k) :
    dist y (mid x i j k)^2 + cut x i y + cut x j y + cut x k y < room x i j k := by
  rw [complete h]
  linarith [ball_limit hy.1]

theorem room_pos (h : Separated x i j k) (hy : y ∈ region x i j k) :
    0 < room x i j k := by
  linarith [cap_room h hy,cut_nonneg h.xi hy.1,cut_nonneg h.xj hy.2.1,
    cut_nonneg h.xk hy.2.2,sq_nonneg (dist y (mid x i j k))]

theorem nonempty_det (h : Separated x i j k) (hy : y ∈ region x i j k) :
    0 < det x i j k := det_pos (h.config.spread_lt (room_pos h hy))

theorem no_overlap (h : Separated x i j k) (hm : room x i j k ≤ 0) : cap₃ x i j k = 0 := by
  have he : region x i j k = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hy => hm.not_gt (room_pos h hy)
  change volume.real (region x i j k) = 0
  rw [he,measureReal_empty]

theorem singular (h : Separated x i j k) (hd : det x i j k ≤ 0) : cap₃ x i j k = 0 := by
  have he : region x i j k = ∅ := eq_empty_iff_forall_notMem.mpr
    fun _ hy => hd.not_gt (nonempty_det h hy)
  change volume.real (region x i j k) = 0
  rw [he,measureReal_empty]

theorem coarse (h : Separated x i j k) {M : ℝ} (hm : room x i j k ≤ M) :
    √(det x i j k) * cap₃ x i j k ≤ π^2/120 * (max M 0)^5 := by
  by_cases hd : 0 < det x i j k
  · rw [det_eq h] at hd ⊢
    let p := mid x i j k
    refine slack7 (p:=p) (region_measurable x i j k) hd (le_max_right M 0)
      (cut x i p) (cut x j p) (cut x k p) ?_
    intro z hz
    simp only [slack_cut]
    exact ⟨cut_nonneg h.xi hz.1,cut_nonneg h.xj hz.2.1,cut_nonneg h.xk hz.2.2,
      (cap_room h hz).trans_le (hm.trans (le_max_left _ _))⟩
  rw [singular h (le_of_not_gt hd),mul_zero]
  positivity

end SpherePacking7.Triple
