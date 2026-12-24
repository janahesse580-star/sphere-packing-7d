module

public import SpherePacking7.Saturation
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Closed Voronoi cells. All ties are retained. Their contribution to volume vanishes. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

def vor (X : Set Space) (x : Space) : Set Space :=
  {z | ∀ y ∈ X, dist z x ≤ dist z y}

variable {X : Set Space} {x y z : Space} {a : ℝ}

theorem vor_closed (X : Set Space) (x : Space) : IsClosed (vor X x) := by
  have he : vor X x = ⋂ y ∈ X, {z | dist z x ≤ dist z y} := by
    ext; simp [vor]
  rw [he]
  exact isClosed_biInter fun y _ => isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

theorem vor_measurable (X : Set Space) (x : Space) : MeasurableSet (vor X x) :=
  (vor_closed X x).measurableSet

theorem vor_self (X : Set Space) (x : Space) : x ∈ vor X x :=
  fun _ _ => by rw [dist_self]; exact dist_nonneg

theorem IsPacking.unit_sub_vor (hX : IsPacking X) (hx : x ∈ X) :
    closedBall x 1 ⊆ vor X x := by
  intro z hz y hy
  rcases eq_or_ne x y with rfl|hne
  · exact le_rfl
  have h := dist_triangle x z y
  rw [dist_comm x z] at h
  linarith [mem_closedBall.mp hz, hX hx hy hne]

theorem Saturated.vor_sub (hs : Saturated X) (x : Space) : vor X x ⊆ ball x 2 := by
  intro z hz
  obtain ⟨y,hy,h⟩ := hs z
  exact lt_of_le_of_lt (hz y hy) h

theorem Saturated.vor_compact (hs : Saturated X) (x : Space) : IsCompact (vor X x) :=
  (isCompact_closedBall x 2).of_isClosed_subset (vor_closed X x)
    ((hs.vor_sub x).trans ball_subset_closedBall)

theorem Saturated.vor_finite (hs : Saturated X) (x : Space) : volume (vor X x) ≠ ∞ :=
  (hs.vor_compact x).measure_lt_top.ne

theorem Saturated.nearest (hs : Saturated X) (hX : IsPacking X) (z : Space) :
    ∃ x ∈ X, z ∈ vor X x := by
  obtain ⟨y,hy,h⟩ := hs z
  have he : (X ∩ ball z 2).Nonempty := ⟨y,hy,by rwa [mem_ball,dist_comm]⟩
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image _ (dist z) (hX.finite_ball z 2) he
  refine ⟨x,hx.1,?_⟩
  intro w hw
  by_cases hb : w ∈ ball z 2
  · exact hmin _ ⟨hw,hb⟩
  · rw [mem_ball,dist_comm,not_lt] at hb
    exact (dist_comm z x).le.trans ((mem_ball.mp hx.2).le.trans hb)

theorem Saturated.cover_vor (hs : Saturated X) (hX : IsPacking X) :
    ⋃ x ∈ X, vor X x = univ :=
  eq_univ_of_forall fun z => by
    obtain ⟨x,hx,h⟩ := hs.nearest hX z
    exact mem_iUnion₂.mpr ⟨x,hx,h⟩

theorem bisector_null (hxy : x ≠ y) : volume {z | dist z x = dist z y} = 0 := by
  have he : {z | dist z x = dist z y} = (AffineSubspace.perpBisector x y : Set Space) := by
    ext z
    exact AffineSubspace.mem_perpBisector_iff_dist_eq.symm
  rw [he]
  exact Measure.addHaar_affineSubspace _ _ (mt AffineSubspace.perpBisector_eq_top.mp hxy)

theorem vor_aedisjoint (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    AEDisjoint volume (vor X x) (vor X y) := by
  apply measure_mono_null _ (bisector_null hxy)
  intro w h
  exact le_antisymm (h.1 _ hy) (h.2 _ hx)

theorem vor_ae_unique (hX : IsPacking X) :
    ∀ᵐ z ∂volume, ∀ x ∈ X, ∀ y ∈ X, z ∈ vor X x → z ∈ vor X y → x = y := by
  refine (ae_ball_iff hX.countable).mpr fun x hx => (ae_ball_iff hX.countable).mpr fun y hy => ?_
  rcases eq_or_ne x y with rfl|hne
  · exact Eventually.of_forall fun _ _ _ => rfl
  · have hd : volume (vor X x ∩ vor X y) = 0 := vor_aedisjoint hx hy hne
    exact ae_iff.mpr (measure_mono_null (by
      intro z hz
      simp only [mem_ofPred,not_forall] at hz
      exact ⟨hz.choose,hz.choose_spec.choose⟩) hd)

theorem Cubic.vor_add (h : Cubic a X) (hz : z ∈ vor X x) (k : Grid) :
    z + step a k ∈ vor X (x + step a k) := by
  intro y hy
  have h' := hz _ (h hy (-k))
  rw [step_neg, ← sub_eq_add_neg, ← dist_add_right z (y - step a k) (step a k),
    sub_add_cancel] at h'
  rw [dist_add_right]
  exact h'

theorem vor_halfspace (x y z : Space) :
    dist z x ≤ dist z y ↔ 2 * ⟪z-x,y-x⟫ ≤ ‖y-x‖ ^ 2 := by
  have he : dist z y = ‖(z-x)-(y-x)‖ := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
  rw [he, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (z-x) (y-x)]
  constructor <;> intro h <;> linarith

theorem mem_vor (X : Set Space) (x z : Space) :
    z ∈ vor X x ↔ ∀ y ∈ X, 2 * ⟪z-x,y-x⟫ ≤ ‖y-x‖ ^ 2 := by
  simp only [vor, mem_ofPred, vor_halfspace]

end SpherePacking7
