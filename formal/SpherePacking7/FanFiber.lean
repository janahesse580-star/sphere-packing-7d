module

public import SpherePacking7.FanForm

/-! Fubini in orthonormal coordinates and the exact measure scaling of each nonzero cross section. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {n : ℕ} {p a : E (n+1)} {S : Set (E (n+1))}
    {f : E (n+1) → ℝ}

theorem slice_int (p u : E (n+1)) (hf : Integrable f) :
    (∫ z, f z) = ∫ x : ℝ, ∫ w : E n, f (frame p u (x,w)) := by
  have h := frame_preserving p u
  have hi : Integrable (f ∘ frame p u) (volume.prod volume) :=
    h.integrable_comp_of_integrable hf
  have hm : AEStronglyMeasurable f (Measure.map (frame p u) (volume.prod volume)) := by
    exact (show Measure.map (frame p u) (volume.prod volume) = volume from h.map_eq).symm ▸ hf.1
  have he := integral_map h.measurable.aemeasurable hm
  rw [show Measure.map (frame p u) (volume.prod volume) = volume from h.map_eq] at he
  exact he.trans (integral_prod _ hi)

theorem scale_int {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasureSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    (g : V → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ z, g z) = t^(Module.finrank ℝ V) * ∫ z, g (t • z) := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR:=ht.le),smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

theorem scale_fiber (g : E n → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ z, g z) = t^n * ∫ z, g (t • z) := by
  simpa [E] using scale_int g ht

theorem scale_line (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ z, g z) = t * ∫ z, g (z*t) := by
  simpa [smul_eq_mul,mul_comm] using scale_int g ht

theorem fiber_integral (hs : IsCompact S) (ha : a ≠ 0) (t : ℝ) :
    (∫ w : E n, (tile S p a).indicator f (frame p (axis a) (t*height a,w))) =
    (Ioc (0:ℝ) 1).indicator (fun t =>
      ∫ w in base S p a, t^n * f (ray p (wall p a w) t)) t := by
  by_cases ht : t ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem ht,scale_fiber _ ht.1,integral_const_mul,
      ← integral_indicator (base_compact hs p a).measurableSet]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ base S p a
    · rw [indicator_of_mem ((tile_frame p ha t w).mpr ⟨ht,hw⟩),indicator_of_mem hw,frame_ray]
      rfl
    · rw [indicator_of_notMem (mt (tile_frame p ha t w).mp (fun h => hw h.2)),indicator_of_notMem hw]
  · rw [indicator_of_notMem ht]
    have hh (w : E n) : frame p (axis a) (t*height a,w) ∉ tile S p a := by
      rintro ⟨hl,hu,_⟩
      have hh := score_frame p ha (t*height a) w
      have he := mul_left_cancel₀ (height_pos ha).ne' (hh.trans (mul_comm _ _))
      exact ht (he ▸ (show _ ∈ Ioc (0:ℝ) 1 from ⟨hl,hu⟩))
    simp [indicator_of_notMem,hh]

end SpherePacking7.Fan
