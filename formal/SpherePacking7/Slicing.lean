module

public import SpherePacking7.Caps
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

/-! Orthonormal slices in arbitrary finite dimension. The parametrization is a product chart, an orthogonal reflection and a translation. The measure calculation includes the Jacobian. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Slice

open Real

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def e₀ (n : ℕ) : E (n+1) := EuclideanSpace.single 0 1

theorem norm_e₀ (n : ℕ) : ‖e₀ n‖ = 1 := by
  simp [e₀,EuclideanSpace.single,PiLp.norm_single]

def pairVec (p : ℝ × E n) : E (n+1) :=
  WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    (p.1,p.2.ofLp))

theorem pairVec_preserving (n : ℕ) :
    MeasurePreserving (pairVec (n:=n)) volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  exact (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (h.comp ((MeasurePreserving.id (volume:Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin n))))

theorem pairVec_eq (t : ℝ) (w : E n) :
    (pairVec (t,w)).ofLp = Fin.cons (α:=fun _ => ℝ) t w.ofLp := by
  simp [pairVec,MeasurableEquiv.piFinSuccAbove_symm_apply]

def tail (w : E (n+1)) : E n := WithLp.toLp 2 fun i => w i.succ

theorem pairVec_inner (t : ℝ) (w : E n) (v : E (n+1)) :
    ⟪pairVec (t,w),v⟫ = t*v 0 + ⟪w,tail v⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ,PiLp.inner_apply]
  simp [pairVec_eq,tail,mul_comm]

theorem norm_split (v : E (n+1)) : ‖v‖^2 = v 0^2 + ‖tail v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [tail]

theorem norm_pairVec (t : ℝ) (w : E n) :
    ‖pairVec (t,w)‖^2 = t^2 + ‖w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [pairVec_eq]

def turn (v : E (n+1)) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) := (ℝ ∙ (e₀ n - v))ᗮ.reflection

theorem turn_axis {u : E (n+1)} (hu : ‖u‖ = 1) : turn u (e₀ n) = u :=
  Submodule.reflection_sub ((norm_e₀ n).trans hu.symm)

def frame (x u : E (n+1)) (p : ℝ × E n) := turn u (pairVec p) + x

theorem frame_preserving (x u : E (n+1)) :
    MeasurePreserving (frame x u) volume volume :=
  (measurePreserving_add_right volume x).comp ((turn u).measurePreserving.comp
    (pairVec_preserving n))

theorem frame_sq (x u : E (n+1)) (t : ℝ) (w : E n) :
    dist (frame x u (t,w)) x ^ 2 = t^2 + ‖w‖^2 := by
  rw [frame,dist_eq_norm,add_sub_cancel_right,LinearIsometryEquiv.norm_map,norm_pairVec]

theorem frame_axis (x : E (n+1)) {u : E (n+1)} (hu : ‖u‖ = 1) (t : ℝ) (w : E n) :
    ⟪frame x u (t,w)-x,u⟫ = t := by
  have h := (turn u).inner_map_map (pairVec (t,w)) (e₀ n)
  rw [turn_axis hu] at h
  rw [frame,add_sub_cancel_right,h]
  simp [e₀,EuclideanSpace.inner_single_right,pairVec_eq]

def residue (u v : E (n+1)) : E n := tail ((turn u).symm v)

theorem first_coord {u : E (n+1)} (hu : ‖u‖ = 1) (v : E (n+1)) :
    (turn u).symm v 0 = ⟪v,u⟫ := by
  calc
    _ = ⟪(turn u).symm v,e₀ n⟫ := by simp [e₀,EuclideanSpace.inner_single_right]
    _ = _ := by rw [← (turn u).inner_map_map,LinearIsometryEquiv.apply_symm_apply,turn_axis hu]

theorem frame_inner (x : E (n+1)) {u : E (n+1)} (hu : ‖u‖ = 1)
    (v : E (n+1)) (t : ℝ) (w : E n) :
    ⟪frame x u (t,w)-x,v⟫ = t * ⟪v,u⟫ + ⟪w,residue u v⟫ := by
  rw [frame,add_sub_cancel_right,← (turn u).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply,pairVec_inner,first_coord hu,residue]

theorem residue_sq {u : E (n+1)} (hu : ‖u‖ = 1) (v : E (n+1)) :
    ‖residue u v‖^2 = ‖v‖^2 - ⟪v,u⟫^2 := by
  have h := norm_split ((turn u).symm v)
  rw [LinearIsometryEquiv.norm_map,first_coord hu] at h
  unfold residue
  linarith

theorem residue_inner {u : E (n+1)} (hu : ‖u‖ = 1) (v a : E (n+1)) :
    ⟪residue u v,residue u a⟫ = ⟪v,a⟫ - ⟪v,u⟫ * ⟪a,u⟫ := by
  rw [← (turn u).symm.inner_map_map v a,← first_coord hu v,← first_coord hu a]
  unfold residue
  rw [PiLp.inner_apply, PiLp.inner_apply,Fin.sum_univ_succ (n:=n)]
  simp [tail,mul_comm]

def fiber (x u : E (n+1)) (s : Set (E (n+1))) (t : ℝ) : Set (E n) :=
  {w | frame x u (t,w) ∈ s}

theorem real_fibers (x u : E (n+1)) {s : Set (E (n+1))} (hs : MeasurableSet s)
    (hf : volume s ≠ ∞) :
    volume.real s = ∫ t : ℝ, volume.real (fiber x u s t) := by
  let A := frame x u ⁻¹' s
  have hm : MeasurableSet A := (frame_preserving x u).measurable hs
  have he : (volume.prod volume) A = volume s :=
    (frame_preserving x u).measure_preimage hs.nullMeasurableSet
  have hi : Integrable (A.indicator (1 : ℝ × E n → ℝ)) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (he.symm ▸ hf))
  rw [measureReal_def,← he,← measureReal_def,← integral_indicator_one hm,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with t
  have hm' : MeasurableSet (fiber x u s t) :=
    (measurable_const.prodMk measurable_id) hm
  exact integral_indicator_one hm'

end SpherePacking7.Slice
