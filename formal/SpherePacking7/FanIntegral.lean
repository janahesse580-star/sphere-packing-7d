module

public import SpherePacking7.FanFiber
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact integration by cones, including the factor for each wall height. The dimension of the base is arbitrary. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


def BoundedFn {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

variable {n : ℕ} {S : Set (E (n+1))} {p a : E (n+1)} {f : E (n+1) → ℝ}

theorem BoundedFn.int {m : ℕ} {g : E m → ℝ} (h : BoundedFn g) {T : Set (E m)}
    (hT : IsCompact T) : IntegrableOn g T := by
  obtain ⟨hm,C,hC⟩ := h
  exact IntegrableOn.of_bound hT.measure_lt_top hm.aestronglyMeasurable C (Eventually.of_forall hC)

def trace (f : E (n+1) → ℝ) (p a : E (n+1)) (t : ℝ) (w : E n) :=
  t^n * f (ray p (wall p a w) t)

def flux (f : E (n+1) → ℝ) (p a : E (n+1)) (w : E n) :=
  ∫ t in (0:ℝ)..1, trace f p a t w

theorem trace_int (h : BoundedFn f) (hs : IsCompact S) (p a : E (n+1)) :
    Integrable (Function.uncurry (trace f p a))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (base S p a))) := by
  obtain ⟨hm,C,hC⟩ := h
  have hr : Continuous (fun t : ℝ × E n => ray p (wall p a t.2) t.1) := by
    exact (continuous_fst.smul (((wall p a).continuous.comp continuous_snd).sub continuous_const)).add continuous_const
  have hh : Measurable (Function.uncurry (trace f p a)) :=
    (measurable_fst.pow_const n).mul (hm.comp hr.measurable)
  rw [Measure.prod_restrict]
  apply IntegrableOn.of_bound _ hh.aestronglyMeasurable C
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (base_compact hs p a).measurableSet)]
      with t ht
    have hu : ‖t.1^n‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg ht.1.1.le _)]
      exact pow_le_one₀ ht.1.1.le ht.1.2
    simp only [Function.uncurry,trace,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (hC _)
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top (base_compact hs p a).measure_lt_top

theorem flux_int (h : BoundedFn f) (hs : IsCompact S) (p a : E (n+1)) :
    IntegrableOn (flux f p a) (base S p a) := by
  unfold flux
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact (trace_int h hs p a).integral_prod_right

theorem cone_integral (hs : IsCompact S) (hc : Convex ℝ S) (hp : p ∈ S) (ha : a ≠ 0)
    (hf : BoundedFn f) :
    (∫ z in tile S p a, f z) = height a * ∫ w in base S p a, flux f p a w := by
  have hm := tile_measurable hs.measurableSet p a
  have hi := (integrable_indicator_iff hm).mpr ((hf.int hs).mono_set (tile_sub hc hp a))
  rw [← integral_indicator hm,slice_int p (axis a) hi,scale_line _ (height_pos ha)]
  congr 1
  apply Eq.trans (integral_congr_ae (Eventually.of_forall (fiber_integral hs ha (f:=f) (p:=p))))
  rw [integral_indicator measurableSet_Ioc]
  unfold flux
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact integral_integral_swap (f:=trace f p a) (trace_int hf hs p a)

theorem Form.integrate {N : Finset (E (n+1))} (h : Form S p N) (hf : BoundedFn f) :
    (∫ z in S, f z) = ∑ a ∈ N, height a * ∫ w in base S p a, flux f p a w := by
  rw [h.integral (hf.int h.compact)]
  exact Finset.sum_congr rfl fun a ha => cone_integral h.compact h.convex h.mem (h.nonzero a ha) hf

end SpherePacking7.Fan
