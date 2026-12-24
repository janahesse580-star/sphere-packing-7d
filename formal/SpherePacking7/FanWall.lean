module

public import SpherePacking7.FanFrame

/-! Normalized outer normals. A wall is parametrized isometrically, including its entire affine span. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {m n : ℕ}

def height (a : E m) := ‖a‖⁻¹
def axis (a : E m) := height a • a
def score (p a z : E m) := ⟪z-p,a⟫
def wall (p a : E (n+1)) := faceMap p (axis a) (height a)
def base (S : Set (E (n+1))) (p a : E (n+1)) := wall p a ⁻¹' S

theorem cont_score (p a : E m) : Continuous (score p a) := by unfold score;fun_prop

theorem score_ray (p a z : E m) (t : ℝ) : score p a (ray p z t) = t*score p a z := by
  simp [score,ray,real_inner_smul_left]

variable {a : E (n+1)}

theorem height_pos {v : E m} (hv : v ≠ 0) : 0 < height v :=
  inv_pos.mpr (norm_pos_iff.mpr hv)

theorem axis_unit {v : E m} (hv : v ≠ 0) : ‖axis v‖ = 1 := by
  rw [axis,norm_smul,Real.norm_of_nonneg (height_pos hv).le,height,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem score_frame (p : E (n+1)) (ha : a ≠ 0) (x : ℝ) (w : E n) :
    height a * score p a (frame p (axis a) (x,w)) = x := by
  rw [score,← real_inner_smul_right]
  exact frame_axis p (axis_unit ha) _ _

theorem score_wall (p : E (n+1)) (ha : a ≠ 0) (w : E n) :
    score p a (wall p a w) = 1 := by
  apply mul_left_cancel₀ (height_pos ha).ne'
  rw [mul_one]
  exact score_frame p ha _ _

theorem dist_wall (p a : E (n+1)) (w : E n) :
    dist (wall p a w) p ^ 2 = height a ^ 2 + ‖w‖^2 :=
  frame_sq p (axis a) _ _

theorem frame_decompose (p u z : E (n+1)) (hu : ‖u‖ = 1) :
    frame p u (⟪z-p,u⟫,residue u (z-p)) = z := by
  rw [frame,residue,← first_coord hu,pair_tail,LinearIsometryEquiv.apply_symm_apply,
    sub_add_cancel]

theorem wall_iff {p y : E (n+1)} (ha : a ≠ 0) :
    y ∈ Set.range (wall p a) ↔ score p a y = 1 := by
  constructor
  · rintro ⟨w,rfl⟩
    exact score_wall p ha _
  · intro h
    have ht := frame_decompose p (axis a) y (axis_unit ha)
    have hx : ⟪y-p,axis a⟫ = height a := by rw [axis,real_inner_smul_right,← score,h,mul_one]
    rw [hx] at ht
    exact ⟨_,ht⟩

theorem base_compact {S : Set (E (n+1))} (h : IsCompact S) (p a : E (n+1)) :
    IsCompact (base S p a) :=
  (wall p a).isometry.isClosedEmbedding.isCompact_preimage h

theorem base_convex {S : Set (E (n+1))} (h : Convex ℝ S) (p a : E (n+1)) :
    Convex ℝ (base S p a) :=
  h.affine_preimage (wall p a).toAffineMap

end SpherePacking7.Fan
