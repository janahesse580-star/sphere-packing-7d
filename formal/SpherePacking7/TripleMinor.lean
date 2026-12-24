module

public import SpherePacking7.TripleArith

/-! The Gram determinant is separately concave. Its minimum on a box is attained at a vertex. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

variable {x y z a b : ℝ} {B : Box} {p : Point}

@[simp, norm_cast] theorem coe_lo (v : Span) : (lo v : ℝ) = v.left := by
  unfold lo Span.left
  push_cast
  rfl

@[simp, norm_cast] theorem coe_hi (v : Span) : (hi v : ℝ) = v.right := by
  unfold hi Span.right
  push_cast
  rfl

theorem det_first (h : x ∈ Set.Icc a b) (y z : ℝ) :
    min (determinant a y z) (determinant b y z) ≤ determinant x y z := by
  unfold determinant det₃
  rcases le_total x (y*z) with e|e
  · apply min_le_of_left_le
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1)
      (show 0 ≤ 2*y*z - a - x by linarith [h.1])]
  · apply min_le_of_right_le
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ b+x-2*y*z by linarith [h.2])]

theorem det_second (h : y ∈ Set.Icc a b) (x z : ℝ) :
    min (determinant x a z) (determinant x b z) ≤ determinant x y z := by
  have H (v : ℝ) : determinant x v z = determinant v x z := by
    unfold determinant det₃; ring
  rw [H a,H b,H y]
  exact det_first h x z

theorem det_third (h : z ∈ Set.Icc a b) (x y : ℝ) :
    min (determinant x y a) (determinant x y b) ≤ determinant x y z := by
  have H (v : ℝ) : determinant x y v = determinant v x y := by
    unfold determinant det₃; ring
  rw [H a,H b,H z]
  exact det_first h x y

@[simp, norm_cast] theorem coe_det (a b c : ℚ) :
    (detQ a b c : ℝ) = determinant a b c := by
  unfold detQ determinant det₃
  push_cast
  ring

theorem row_le (h : B.Contains p) (a b : ℚ) :
    (rowMin B a b : ℝ) ≤ determinant a b p.z := by
  unfold rowMin
  push_cast
  exact det_third h.2.2 _ _

theorem plane_le (h : B.Contains p) (a : ℚ) :
    (planeMin B a : ℝ) ≤ determinant a p.y p.z := by
  apply le_trans _ (det_second h.2.1 _ _)
  unfold planeMin
  rw [Rat.cast_min]
  exact min_le_min (by simpa only [coe_lo] using row_le h a (lo B.y))
    (by simpa only [coe_hi] using row_le h a (hi B.y))

theorem minor_le (h : B.Contains p) :
    (minor B : ℝ) ≤ determinant p.x p.y p.z := by
  apply le_trans _ (det_first h.1 _ _)
  unfold minor
  rw [Rat.cast_min]
  exact min_le_min (by simpa only [coe_lo] using plane_le h (lo B.x))
    (by simpa only [coe_hi] using plane_le h (hi B.x))

end SpherePacking7.TCheck
