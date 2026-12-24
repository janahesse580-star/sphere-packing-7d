module

public import SpherePacking7.MovingCenter

/-! The fine intersection inequality. An envelope is a list of scalar upper and lower bounds on data of the actual tetrahedron. No analytic estimates are assumed. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

structure Envelope (x i j k : Space) (M Y q L : ℝ) : Prop where
  upper : room x i j k ≤ M
  positive : 0 ≤ Y
  lower : Y ≤ loss x i j k
  parallel : ‖normals x i j k‖^2 ≤ q
  plane : width (direction x i) (direction x j) (direction x k) ≤ L

variable {x i j k y : Space} {M Y q L : ℝ}

theorem cut_range (h : Separated x i j k) (hy : y ∈ region x i j k) :
    0 ≤ total x i j k y ∧ cut x i y ∈ Icc 0 (total x i j k y) ∧
      cut x j y ∈ Icc 0 (total x i j k y - cut x i y) := by
  have hi := cut_nonneg h.xi hy.1
  have hj := cut_nonneg h.xj hy.2.1
  have hk := cut_nonneg h.xk hy.2.2
  unfold total
  exact ⟨by linarith,⟨hi,by linarith⟩,hj,by linarith⟩

theorem cap_total (h : Separated x i j k) (hy : y ∈ region x i j k) :
    dist y (mid x i j k)^2 + total x i j k y < room x i j k := by
  unfold total
  linarith [cap_room h hy]

theorem Envelope.L_pos (e : Envelope x i j k M Y q L) : 0 < L := by
  refine lt_of_lt_of_le ?_ e.plane
  unfold width spread
  positivity

theorem Envelope.B_pos (e : Envelope x i j k M Y q L) : 0 < coeffB Y q := by
  have := e.positive
  have hq := (sq_nonneg _).trans e.parallel
  unfold coeffB
  positivity

theorem Envelope.support (e : Envelope x i j k M Y q L) (h : Separated x i j k)
    (hy : y ∈ region x i j k) : total x i j k y * coeffB Y q < coeffA M Y q := by
  have hn := normals_pos h (nonempty_det h hy)
  have hq := hn.trans_le e.parallel
  have hp := e.L_pos
  have ht := lower_loss h hn e.parallel e.plane hp e.positive e.lower (cut_range h hy).1
  have hs : 0 ≤ (1/L)*norm3 (cut x i y-move x i j k i (total x i j k y))
      (cut x j y-move x i j k j (total x i j k y))
      (cut x k y-move x i j k k (total x i j k y)) := by unfold norm3; positivity
  unfold coeffA coeffB
  linarith only [e.upper,cap_total h hy,ht,hs,
    show 0 ≤ (1/q)*total x i j k y^2 by positivity]

theorem Envelope.no_cap (e : Envelope x i j k M Y q L) (h : Separated x i j k)
    (ha : coeffA M Y q ≤ 0) : cap₃ x i j k = 0 := by
  have hem : region x i j k = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact ha.not_gt (lt_of_le_of_lt
      (mul_nonneg (cut_range h hz).1 e.B_pos.le) (e.support h hz))
  change volume.real (region x i j k) = 0
  rw [hem,measureReal_empty]

theorem Envelope.fiber_bound (e : Envelope x i j k M Y q L) (h : Separated x i j k)
    (hy : y ∈ region x i j k) (z : Space)
    (ht : total x i j k z = total x i j k y) (hi : cut x i z = cut x i y)
    (hj : cut x j z = cut x j y) :
    dist y (mid x i j k)^2 - dist z (mid x i j k)^2 <
      fineFn (coeffA M Y q) (coeffB Y q) (1/q) (1/L) (move x i j k i)
        (move x i j k j) (move x i j k k) (total x i j k y) (cut x i y) (cut x j y) := by
  have hn := normals_pos h (nonempty_det h hy)
  have hz := lower_loss h hn e.parallel e.plane e.L_pos e.positive e.lower
    (ht.symm ▸ (cut_range h hy).1 : 0 ≤ total x i j k z)
  have hk : cut x k z = total x i j k y - cut x i y - cut x j y := by
    unfold total at ht ⊢
    linarith
  rw [ht,hi,hj,hk] at hz
  unfold fineFn coeffA coeffB
  linarith only [e.upper,hz,cap_total h hy]

theorem fine (h : Separated x i j k) (e : Envelope x i j k M Y q L)
    (hd : 0 < det x i j k) (ha : 0 ≤ coeffA M Y q) :
    √(det x i j k) * cap₃ x i j k ≤
      π^2/120 * shape (coeffA M Y q) (coeffB Y q) (1/q) (1/L) := by
  have hn := normals_pos h hd
  have hq := hn.trans_le e.parallel
  have hb : SqBound (mid x i j k) (region x i j k) := by
    refine ⟨room x i j k,?_⟩
    intro z hz
    linarith [cap_total h hz,(cut_range h hz).1]
  rw [← normals_det h] at hd ⊢
  refine fine_compare (region_measurable x i j k) hb hd (-loss x i j k)
    (cut x i (mid x i j k)) (cut x j (mid x i j k)) ha e.B_pos
    (by positivity) (one_div_nonneg.mpr e.L_pos.le)
    (move_cont _ _ _ _ _) (move_cont _ _ _ _ _) (move_cont _ _ _ _ _) (move_sum h hn) ?_
  intro y hy
  simp only [total_slack h,slack_cut]
  obtain ⟨ht,hi,hj⟩ := cut_range h hy
  exact ⟨⟨ht,(le_div_iff₀ e.B_pos).mpr (e.support h hy).le⟩,hi,hj,e.fiber_bound h hy⟩

end SpherePacking7.Triple
