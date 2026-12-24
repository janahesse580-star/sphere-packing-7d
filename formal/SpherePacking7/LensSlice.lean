module

public import SpherePacking7.SingleCap
public import SpherePacking7.SlackIntegral
public import SpherePacking7.TriangleIntegral

/-! Lower estimates on a lens from two disjoint open sectors. All slices use volume in the indicated Euclidean dimension. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def omega5 := 8*π^2/15

theorem omega5_pos : 0 < omega5 := by unfold omega5; positivity

theorem ball_five (x : E 5) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r^5 * omega5 := by
  have he : volume (ball x r) = ENNReal.ofReal r ^ 5 * ENNReal.ofReal omega5 := by
    norm_num [omega5,InnerProductSpace.volume_ball_of_dim_odd (k:=2) (by simp) x,mul_comm]
  rw [measureReal_def, he, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal omega5_pos.le]

theorem fiber_integrable {n : ℕ} (x u : E (n+1)) {S : Set (E (n+1))}
    (hs : MeasurableSet S) (hf : volume S ≠ ∞) :
    Integrable (fun t => volume.real (fiber x u S t)) := by
  let A := frame x u ⁻¹' S
  have hm : MeasurableSet A := (frame_preserving x u).measurable hs
  have he : (volume.prod volume) A = volume S :=
    (frame_preserving x u).measure_preimage hs.nullMeasurableSet
  have hi : Integrable (A.indicator (1 : ℝ × E n → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (he.symm ▸ hf))
  refine hi.integral_prod_left.congr ?_
  filter_upwards with t
  exact integral_indicator_one (fiber_measurable x u hs t)

theorem fiber_lower {n : ℕ} (x u : E (n+1)) {S : Set (E (n+1))}
    (hs : MeasurableSet S) (hf : volume S ≠ ∞) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : Continuous f)
    (hle : ∀ t ∈ Ioc a b, f t ≤ volume.real (fiber x u S t)) :
    (∫ t in a..b, f t) ≤ volume.real S := by
  have hi := fiber_integrable x u hs hf
  rw [real_fibers x u hs hf, intervalIntegral.integral_of_le hab]
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioc a b) hi
    (Eventually.of_forall fun _ => measureReal_nonneg))
  exact setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hi.integrableOn measurableSet_Ioc hle

def ht (x i : Space) := dist x i / 2
def ray (x i y : Space) := ⟪y-x,direction x i⟫
def sector (x i j : Space) :=
  cap x i ∩ {y | ht x j * ray x i y < ht x i * ray x j y}

variable {x i j : Space}

theorem ht_pos (h : x ≠ i) : 0 < ht x i := half_pos (dist_pos.mpr h)

theorem sector_measurable (x i j : Space) : MeasurableSet (sector x i j) := by
  unfold sector ray
  exact (measurable_cap x i).inter (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem sector_finite (x i j : Space) : volume (sector x i j) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left (cap_finite x i)

theorem sector_sub (hi : x ≠ i) (hj : x ≠ j) : sector x i j ⊆ cap x i ∩ cap x j := by
  rintro y ⟨hy,hr⟩
  refine ⟨hy,(cap_direction hj).mpr ⟨hy.1,?_⟩⟩
  have he : ht x i ≤ ray x i y := ((cap_direction hi).mp hy).2
  change ht x j * ray x i y < ht x i * ray x j y at hr
  change ht x j ≤ ray x j y
  apply (mul_le_mul_iff_right₀ (ht_pos hi)).mp
  rw [mul_comm (ht x i) (ht x j)]
  exact (mul_le_mul_of_nonneg_left he (ht_pos hj).le).trans hr.le

theorem sectors (hi : x ≠ i) (hj : x ≠ j) :
    volume.real (sector x i j) + volume.real (sector x j i) ≤ cap₂ x i j := by
  have hd : Disjoint (sector x i j) (sector x j i) :=
    disjoint_left.mpr fun y h g => lt_asymm
      (show ht x j * ray x i y < ht x i * ray x j y from h.2) g.2
  rw [← measureReal_union hd (sector_measurable x j i) (sector_finite x i j) (sector_finite x j i)]
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_left (cap_finite x i))
  exact union_subset (sector_sub hi hj) ((sector_sub hj hi).trans (by rw [inter_comm]))

end SpherePacking7.Lens
