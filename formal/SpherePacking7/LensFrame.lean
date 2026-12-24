module

public import SpherePacking7.LensSlice

/-! The second plane in the adapted orthogonal frame. A strict angular inequality places the whole transverse ball inside one sector. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def sine (u : ℝ) := √(1-u^2)
def ordinate (h k u : ℝ) := (k-u*h)/sine u
def side (x i j : Space) := residue (direction x i) (direction x j)
def height (x i j : Space) := ordinate (ht x i) (ht x j) (cosine x i j)

def outerSlice (x i j : Space) (t : ℝ) := fiber x (direction x i) (sector x i j) t
def innerSlice (x i j : Space) (t r : ℝ) :=
  fiber 0 (unit (side x i j)) (outerSlice x i j t) r

variable {x i j : Space} {u t r : ℝ}

theorem sine_pos (hu : |u| < 1) : 0 < sine u := by
  unfold sine
  rw [sqrt_pos,sub_pos]
  nlinarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2]

theorem sine_sq (hu : |u| < 1) : sine u ^ 2 = 1-u^2 := by
  apply sq_sqrt
  nlinarith [(abs_lt.mp hu).1,(abs_lt.mp hu).2]

theorem norm_side (hi : x ≠ i) (hj : x ≠ j) :
    ‖side x i j‖ = sine (cosine x i j) := by
  unfold sine cosine side
  rw [← sqrt_sq (norm_nonneg (residue (direction x i) (direction x j))),
    residue_sq (norm_direction hi),norm_direction hj,one_pow,real_inner_comm (direction x j)]

theorem side_ne (hi : x ≠ i) (hj : x ≠ j) (hu : |cosine x i j| < 1) :
    side x i j ≠ 0 := norm_pos_iff.mp ((norm_side hi hj).symm ▸ sine_pos hu)

theorem outer_finite (hi : x ≠ i) (j : Space) (t : ℝ) : volume (outerSlice x i j t) ≠ ∞ := by
  apply measure_ne_top_of_subset _ (measure_ball_lt_top (x:=0) (r:=R)).ne
  intro w hw
  have he := ((fiber_cap hi t w).mp hw.1).1
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) R_pos.le,R_sq]
  linarith [sq_nonneg t]

theorem sector_point (hi : x ≠ i) (hj : x ≠ j) (hu : |cosine x i j| < 1)
    (ht' : ht x i ≤ t) (hr : t/(ht x i) * height x i j < r)
    (w : E 5) (hw : t^2+r^2+‖w‖^2 < Q) : w ∈ innerSlice x i j t r := by
  let v := frame 0 (unit (side x i j)) (r,w)
  have hv : ‖v‖^2 = r^2+‖w‖^2 := by
    rw [← dist_zero_right v]; exact frame_sq _ _ _ _
  have hd : ⟪v,side x i j⟫ = sine (cosine x i j)*r := by
    have hd' := slack_first 0 (side_ne hi hj hu) 0 r w
    simpa only [v,slack,sub_zero,add_zero,norm_side hi hj] using hd'
  change frame x (direction x i) (t,v) ∈ sector x i j
  constructor
  · exact (fiber_cap hi t v).mpr ⟨by linarith,ht'⟩
  · change ht x j * ray x i (frame x (direction x i) (t,v)) < ht x i * ray x j (frame x (direction x i) (t,v))
    unfold ray
    rw [frame_axis _ (norm_direction hi),frame_inner _ (norm_direction hi),
      real_inner_comm (direction x i),← side,hd]
    have h₁ := ht_pos hi
    have h₂ := sine_pos hu
    unfold height ordinate at hr
    field_simp at hr
    unfold cosine at *
    linarith

def cross (t r : ℝ) := (√(Q-t^2-r^2))^5 * omega5

theorem cross_cont (t : ℝ) : Continuous (cross t) := by unfold cross;fun_prop

theorem cross_le (hi : x ≠ i) (hj : x ≠ j) (hu : |cosine x i j| < 1)
    (ht' : ht x i ≤ t) (hr : t/(ht x i) * height x i j < r) :
    cross t r ≤ volume.real (innerSlice x i j t r) := by
  by_cases hq : 0 < Q-t^2-r^2
  · have H : ball (0:E 5) √(Q-t^2-r^2) ⊆ innerSlice x i j t r := by
      intro w hw
      rw [mem_ball,dist_zero_right,lt_sqrt (norm_nonneg _)] at hw
      exact sector_point hi hj hu ht' hr w (by linarith)
    have hf : innerSlice x i j t r ⊆ ball (0:E 5) R := by
      intro w hw
      let v := frame 0 (unit (side x i j)) (r,w)
      have hv : ‖v‖^2 = r^2+‖w‖^2 := by rw [← dist_zero_right v]; exact frame_sq _ _ _ _
      have he := ((fiber_cap hi t v).mp hw.1).1
      rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) R_pos.le,R_sq]
      linarith [sq_nonneg t,sq_nonneg r]
    rw [cross,← ball_five (0:E 5) (sqrt_nonneg _)]
    exact measureReal_mono H (measure_ne_top_of_subset hf measure_ball_lt_top.ne)
  rw [cross,sqrt_eq_zero_of_nonpos (not_lt.mp hq),zero_pow (by decide : (5:ℕ) ≠ 0),zero_mul]
  exact measureReal_nonneg

end SpherePacking7.Lens
