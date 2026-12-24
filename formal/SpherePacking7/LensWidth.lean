module

public import SpherePacking7.LensSupport
public import SpherePacking7.Box

/-! The common residual squared radius and its representation as the minimum of affine functions of the two distances and the cosine. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

open Net

def common (h k u : ℝ) := Q-(h^2+k^2-2*u*h*k)/(1-u^2)
def upper (h k u a b : ℝ) := Q+a^2+b^2-2*a*h-2*b*k+2*a*b*u

variable {h k u a b t v w c : ℝ}

theorem common_swap (h k u : ℝ) : common h k u = common k h u := by
  unfold common;ring

theorem det_pos (hu : |u| < 1) : 0 < 1-u^2 := by
  rw [← sine_sq hu]
  exact sq_pos_of_pos (sine_pos hu)

theorem strip_eq (h k : ℝ) (hu : |u| < 1) :
    strip h (ordinate h k u) = common h k u := by
  have := det_pos hu
  unfold strip chord ordinate common
  rw [div_pow,sine_sq hu]
  field_simp
  ring

theorem square_complete (h k a b : ℝ) (hu : |u| < 1) :
    upper h k u a b - common h k u =
      (a+u*b-h)^2 + (1-u^2)*(b-(k-u*h)/(1-u^2))^2 := by
  have := det_pos hu
  unfold upper common
  field_simp
  ring

theorem common_le (h k a b : ℝ) (hu : |u| < 1) :
    common h k u ≤ upper h k u a b := by
  apply sub_nonneg.mp
  rw [square_complete h k a b hu]
  have := det_pos hu
  positivity

theorem attains (h k : ℝ) (hu : |u| < 1) : ∃ a b, upper h k u a b = common h k u := by
  let b := (k-u*h)/(1-u^2)
  refine ⟨h-u*b,b,sub_eq_zero.mp ?_⟩
  rw [square_complete _ _ _ _ hu]
  change (h-u*b+u*b-h)^2 + (1-u^2)*(b-b)^2 = 0
  ring

def commonAt (p : Point) := common (p.x/2) (p.y/2) p.z
def liftPlane (p : Point) (a b : ℝ) := upper (p.x/2) (p.y/2) p.z a b

def geometric (p : Point) :=
  InRange (p.x/2) ∧ InRange (p.y/2) ∧ |p.z| < 1 ∧
    p.z*(p.x/2) ≤ p.y/2 ∧ p.z*(p.y/2) ≤ p.x/2 ∧ 0 < commonAt p

def actual (x i j : Space) : Point := ⟨dist x i,dist x j,cosine x i j⟩

theorem lower_sector {x i j : Space} (hi : x ≠ i) (hj : x ≠ j) (rt : InRange t)
    (rh : InRange (ht x i)) (hu : |cosine x i j| < 1)
    (hy : cosine x i j * ht x i ≤ ht x j)
    (hw : 0 < common (ht x i) (ht x j) (cosine x i j))
    (hv : 0 < v) (hc : 0 ≤ c) (he : c^2 ≤ lowerSquare t v) (n : ℕ) :
    c * approximation t v (ht x i) (common (ht x i) (ht x j) (cosine x i j)) n ≤
      volume.real (sector x i j) := by
  have hz : 0 ≤ height x i j := div_nonneg (sub_nonneg.mpr hy) (sine_pos hu).le
  rw [← strip_eq _ _ hu] at hw ⊢
  exact (affine_rounded rt rh hv hw hc (rounded_le rt hv he) n).trans
    ((integrated rh.pos hz rh.chord_pos hw.le n).trans (sector_integral hi hj hu hz hw.le))

end SpherePacking7.Lens
