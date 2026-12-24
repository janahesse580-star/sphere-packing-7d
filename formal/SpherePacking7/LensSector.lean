module

public import SpherePacking7.LensFrame
public import SpherePacking7.LensRadial

/-! A one-variable lower integral for each sector, by two Euclidean slices, a positive rescaling, and a rectangular change of integration order. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def bound (h y : ℝ) := (∫ z in y..√(chord h), image h z) * omega5

variable {x i j : Space} {t h y a : ℝ}

theorem cross_scale (h t y a : ℝ) :
    (∫ z in y..a, radial h z t * omega5) =
      ∫ r in t/h*y..t/h*a, cross t r := by
  rw [← intervalIntegral.smul_integral_comp_mul_left,smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  dsimp only [cross,radial,rate]
  rw [show Q-(1+(z/h)^2)*t^2 = Q-t^2-(t/h*z)^2 by ring]
  ring

theorem slice_low (hi : x ≠ i) (hj : x ≠ j) (hu : |cosine x i j| < 1)
    (ht' : ht x i ≤ t) (ha : height x i j ≤ a) :
    (∫ z in height x i j..a, radial (ht x i) z t * omega5) ≤
      volume.real (outerSlice x i j t) := by
  have hp : 0 ≤ t/ht x i := div_nonneg ((ht_pos hi).le.trans ht') (ht_pos hi).le
  rw [cross_scale]
  exact fiber_lower 0 (unit (side x i j)) (fiber_measurable _ _ (sector_measurable _ _ _) _)
    (outer_finite hi j t) (mul_le_mul_of_nonneg_left ha hp) (cross_cont t)
    fun _ hr => cross_le hi hj hu ht' hr.1

theorem strip_nonneg (hy : 0 ≤ y) {z : ℝ}
    (hz : z ∈ Icc y √(chord h)) (hc : 0 ≤ chord h) : 0 ≤ strip h z := by
  rw [strip,sub_nonneg,← sq_sqrt hc]
  exact (sq_le_sq₀ (hy.trans hz.1) (sqrt_nonneg _)).mpr hz.2

theorem sector_integral (hi : x ≠ i) (hj : x ≠ j) (hu : |cosine x i j| < 1)
    (hy : 0 ≤ height x i j) (hw : 0 ≤ strip (ht x i) (height x i j)) :
    bound (ht x i) (height x i j) ≤ volume.real (sector x i j) := by
  let h := ht x i
  let y := height x i j
  let a := √(chord h)
  have hh : 0 < h := ht_pos hi
  have hy' : 0 ≤ y := hy
  have hc : 0 ≤ chord h := (sq_nonneg y).trans (sub_nonneg.mp hw)
  have ha : y ≤ a := le_sqrt_of_sq_le (sub_nonneg.mp hw)
  have hm : h ≤ R := by
    rw [← sq_le_sq₀ hh.le R_pos.le,R_sq]
    exact sub_nonneg.mp hc
  let f (t z : ℝ) := radial h z t * omega5
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry radial rate
    fun_prop
  have hf₁ : Continuous fun t => ∫ z in y..a, f t z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf (by fun_prop)
  have hf₂ : Continuous fun z => ∫ t in h..R, f t z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z t => f t z) (hf.comp continuous_swap) (by fun_prop)
  apply le_trans _ (fiber_lower x (direction x i) (sector_measurable x i j)
    (sector_finite x i j) hm hf₁ (fun _ ht' => slice_low hi hj hu ht'.1.le ha))
  rw [Triple.rect_swap hm ha f hf]
  unfold bound
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on ha
    (((image_cont hh).mul continuous_const).intervalIntegrable _ _)
    (hf₂.intervalIntegrable _ _) ?_
  intro z hz
  unfold f
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (radial_lower hh (strip_nonneg hy' hz hc)) omega5_pos.le

end SpherePacking7.Lens
