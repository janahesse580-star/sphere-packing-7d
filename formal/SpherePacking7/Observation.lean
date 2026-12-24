module

public import SpherePacking7.Basic
public import Mathlib.Tactic.FieldSimp

/-! Null boundaries and a two-sided comparison with finite centre counts. -/

@[expose] public noncomputable section

open Filter Set Metric MeasureTheory Topology
open scoped ENNReal

namespace SpherePacking7

variable {X : Set Space}

/-- Closed balls give the same observable even when infinitely many pairs touch. -/
theorem IsPacking.closed_ae (hX : IsPacking X) :
    (⋃ x ∈ X, closedBall x 1) =ᵐ[volume] covered X := by
  have hb : volume (⋃ x ∈ X, sphere x 1) = 0 :=
    (measure_biUnion_null_iff hX.countable).mpr fun x _ => Measure.addHaar_sphere _ x 1
  have ha : ∀ᵐ z ∂volume, z ∉ ⋃ x ∈ X, sphere x 1 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hb
  filter_upwards [ha] with z hz
  constructor
  · intro h
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
    by_contra hz''
    have hm : z ∈ closedBall x 1 \ ball x 1 := ⟨hz',hz''⟩
    rw [closedBall_sdiff_ball] at hm
    exact hz (mem_iUnion₂.mpr ⟨x,hx,hm⟩)
  · intro h
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨x,hx,ball_subset_closedBall hz'⟩

theorem IsPacking.closed_observation (hX : IsPacking X) (L : ℝ) :
    volume.real ((⋃ x ∈ X, closedBall x 1) ∩ closedBall 0 L) =
      volume.real (covered X ∩ ball 0 L) := by
  have ha : ∀ᵐ z ∂volume, z ∉ sphere (0 : Space) L := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using Measure.addHaar_sphere volume (0 : Space) L
  apply measureReal_congr
  filter_upwards [hX.closed_ae, ha] with z hz h
  rw [mem_inter_iff, mem_inter_iff]
  refine and_congr hz ⟨fun h' => ?_, fun h' => ball_subset_closedBall h'⟩
  by_contra h''
  apply h
  rw [← closedBall_sdiff_ball]
  exact ⟨h',h''⟩

/-- A finite list with no chosen order for a concentric observation ball. -/
def centres {X : Set Space} (hX : IsPacking X) (R : ℝ) : Finset Space :=
  (hX.finite_ball 0 R).toFinset

@[simp] theorem mem_centres (hX : IsPacking X) {R : ℝ} {y : Space} :
    y ∈ centres hX R ↔ y ∈ X ∧ dist y 0 < R := by
  simp [centres, mem_ball]

theorem centres_inside (hX : IsPacking X) (R : ℝ) : (centres hX R : Set Space) ⊆ X :=
  fun _ hy => ((mem_centres hX).mp hy).1

theorem IsPacking.finite_volume (hX : IsPacking X) (s : Finset Space)
    (hs : (s : Set Space) ⊆ X) :
    volume.real (⋃ y ∈ s, ball y 1) = (s.card : ℝ) * V := by
  have hd := (hX.mono hs).disjoint
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp

theorem observation_le_count (hX : IsPacking X) (L : ℝ) :
    volume.real (covered X ∩ ball 0 L) ≤ ((centres hX (L+1)).card : ℝ) * V := by
  rw [← hX.finite_volume _ (centres_inside hX (L+1))]
  refine measureReal_mono ?_ ?_
  · rintro z ⟨hz,hL⟩
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨y,(mem_centres hX).mpr ⟨hy,?_⟩,hzy⟩
    linarith [dist_triangle_left y 0 z,mem_ball.mp hzy, mem_ball.mp hL]
  · exact (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top) |>.ne

theorem count_le_observation (hX : IsPacking X) (L : ℝ) :
    ((centres hX (L-1)).card : ℝ) * V ≤ volume.real (covered X ∩ ball 0 L) := by
  rw [← hX.finite_volume _ (centres_inside hX (L-1))]
  refine measureReal_mono ?_ ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  intro z hz
  obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp hz
  obtain ⟨hxy,hyL⟩ := (mem_centres hX).mp hy
  exact ⟨mem_iUnion₂.mpr ⟨y,hxy,hzy⟩,mem_ball.mpr (by
    linarith [mem_ball.mp hzy, dist_triangle z y 0])⟩

/-- The boundary term disappears for any fixed additive change of radius. -/
theorem radius_ratio (c : ℝ) :
    Tendsto (fun L : ℝ => (1 + c/L)^7) atTop (𝓝 1) := by
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_id (α := ℝ)).const_div_atTop c)).pow 7

theorem density_le_of_eventual {f : ℝ → ℝ} {w : ℝ}
    (hf : Tendsto f atTop (𝓝 w)) (h : ∀ᶠ L in atTop, fraction X L ≤ f L) :
    upperDensity X ≤ w := by
  rw [← hf.limsup_eq]
  exact limsup_le_limsup h (cobounded_fraction X)
    (isBoundedUnder_of_eventually_le (hf.eventually (ge_mem_nhds (lt_add_one w))))

theorem le_density_of_eventual {f : ℝ → ℝ} {w : ℝ}
    (hf : Tendsto f atTop (𝓝 w)) (h : ∀ᶠ L in atTop, f L ≤ fraction X L) :
    w ≤ upperDensity X := by
  rw [← hf.limsup_eq]
  exact limsup_le_limsup h
    (isCoboundedUnder_le_of_eventually_le _ (hf.eventually (le_mem_nhds (sub_one_lt w))))
    (bounded_fraction X)

end SpherePacking7
