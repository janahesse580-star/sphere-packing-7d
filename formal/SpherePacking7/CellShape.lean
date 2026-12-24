module

public import SpherePacking7.CellVolume
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Convex.Basic

/-! Full-dimensional cells as finite intersections of affine half-spaces. No generic position assumption. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

variable {X : Set Space} {x y z : Space}

/-- The supporting half-space keeps the whole bisector. -/
def keep (x y : Space) : Set Space := {z | 2 * ⟪z-x,y-x⟫ ≤ ‖y-x‖ ^ 2}

theorem keep_iff (x y z : Space) : z ∈ keep x y ↔ dist z x ≤ dist z y :=
  (vor_halfspace _ _ _).symm

theorem keep_convex (x y : Space) : Convex ℝ (keep x y) := by
  intro p hp q hq a b ha hb hab
  have he : a • p + b • q - x = a • (p-x) + b • (q-x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  change 2 * ⟪p-x,y-x⟫ ≤ ‖y-x‖ ^ 2 at hp
  change 2 * ⟪q-x,y-x⟫ ≤ ‖y-x‖ ^ 2 at hq
  change 2 * ⟪a • p + b • q - x,y-x⟫ ≤ ‖y-x‖ ^ 2
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,
    congrArg (fun t : ℝ => t * ‖y-x‖ ^ 2) hab]

theorem vor_convex (X : Set Space) (x : Space) : Convex ℝ (vor X x) := by
  intro p hp q hq a b ha hb hab y hy
  rw [← keep_iff]
  exact keep_convex _ _ ((keep_iff _ _ _).mpr (hp y hy))
    ((keep_iff _ _ _).mpr (hq y hy)) ha hb hab

theorem IsPacking.interior_vor (hX : IsPacking X) (hx : x ∈ X) :
    x ∈ interior (vor X x) :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds x one_pos)
    (ball_subset_closedBall.trans (hX.unit_sub_vor hx)))

/-- A challenger at distance less than four already cuts every point outside
the radius-two ball. Apply saturation at distance exactly two on the segment. -/
theorem Saturated.challenger (hs : Saturated X) (h : 2 ≤ dist z x) :
    ∃ y ∈ X ∩ ball x 4, dist z y < dist z x := by
  obtain ⟨w,hzw,hwx⟩ := exists_dist_le_le (sub_nonneg.mpr h)
    (by norm_num : (0:ℝ) ≤ 2) (show dist z x ≤ 2 + (dist z x - 2) by linarith)
  obtain ⟨y,hy,hwy⟩ := hs w
  refine ⟨y,⟨hy,?_⟩,?_⟩
  · rw [mem_ball,dist_comm]
    linarith [dist_triangle x w y, dist_comm x w]
  · linarith [dist_triangle z w y]

theorem Saturated.vor_local (hs : Saturated X) (x : Space) :
    vor X x = vor (X ∩ ball x 4) x := by
  ext z
  constructor
  · intro hz y hy
    exact hz _ hy.1
  · intro hz y hy
    have hzx : dist z x < 2 := by
      by_contra! h
      obtain ⟨w,hw,hlt⟩ := hs.challenger h
      exact (hz w hw).not_gt hlt
    by_cases h : y ∈ ball x 4
    · exact hz _ ⟨hy,h⟩
    rw [mem_ball, not_lt] at h
    linarith [dist_triangle y z x, dist_comm y z]

def contenders (hX : IsPacking X) (x : Space) : Finset Space :=
  (hX.finite_ball x 4).toFinset.erase x

theorem mem_contenders (hX : IsPacking X) (x y : Space) :
    y ∈ contenders hX x ↔ y ≠ x ∧ y ∈ X ∧ dist y x < 4 := by
  simp [contenders]

theorem finite_halfspaces (hX : IsPacking X) (hs : Saturated X) (x : Space) :
    vor X x = ⋂ y ∈ contenders hX x, keep x y := by
  rw [hs.vor_local]
  ext z
  simp only [mem_iInter,mem_contenders,keep_iff]
  constructor
  · exact fun hz y hy => hz y hy.2
  · intro hz y hy
    by_cases h : y = x
    · rw [h]
    · exact hz y ⟨h,hy⟩

end SpherePacking7
