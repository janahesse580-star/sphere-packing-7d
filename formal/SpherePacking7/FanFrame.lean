module

public import SpherePacking7.Slicing
public import SpherePacking7.CellShape
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Coordinates on a cutting hyperplane and on each radial segment from an apex. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {m n : ℕ}

def ray (p y : E m) (t : ℝ) := t • (y-p) + p

@[simp] theorem ray_zero (p y : E m) : ray p y 0 = p := by simp [ray]
@[simp] theorem ray_one (p y : E m) : ray p y 1 = y := by simp [ray]

theorem ray_eq (p y : E m) (t : ℝ) : ray p y t = (1-t) • p + t • y := by
  unfold ray
  module

theorem apply_ray (e : E m →ᵃⁱ[ℝ] E n) (p y : E m) (t : ℝ) :
    e (ray p y t) = ray (e p) (e y) t := by
  change e ((t • (y -ᵥ p)) +ᵥ p) = (t • (e y -ᵥ e p)) +ᵥ e p
  rw [e.map_vadd,map_smul,e.map_vsub]

theorem ray_ray (p y : E m) (s t : ℝ) : ray p (ray p y t) s = ray p y (s*t) := by
  simp [ray,mul_smul]

theorem dist_ray (p y : E m) {t : ℝ} (ht : 0 ≤ t) :
    dist (ray p y t) p = t * dist y p := by
  simp [ray,dist_eq_norm,norm_smul,abs_of_nonneg ht]

theorem ray_mem {s : Set (E m)} (hs : Convex ℝ s) {p y : E m} (hp : p ∈ s)
    (hy : y ∈ s) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ray p y t ∈ s := by
  rw [ray_eq]
  exact hs hp hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

theorem pair_smul (x t : ℝ) (w : E n) :
    pairVec (t*x,t • w) = t • pairVec (x,w) := by
  ext i
  cases i using Fin.cases <;> simp [pairVec_eq]

theorem pair_add (x t : ℝ) (v w : E n) :
    pairVec (x+t,v+w) = pairVec (x,v) + pairVec (t,w) := by
  ext i
  cases i using Fin.cases <;> simp [pairVec_eq]

theorem pair_tail (v : E (n+1)) : pairVec (v 0,tail v) = v := by
  ext i
  cases i using Fin.cases <;> simp [pairVec_eq,tail]

theorem frame_ray (p u : E (n+1)) (h : ℝ) (y : E n) (t : ℝ) :
    frame p u (t*h,t • y) = ray p (frame p u (h,y)) t := by
  simp only [frame,ray,add_sub_cancel_right,pair_smul,map_smul]

def faceMap (p u : E (n+1)) (h : ℝ) : E n →ᵃⁱ[ℝ] E (n+1) where
  toFun w := frame p u (h,w)
  linear := {
    toFun := fun w => turn u (pairVec (0,w))
    map_add' := by
      intro v w
      rw [← map_add,← pair_add,add_zero]
    map_smul' := by
      intro t w
      simp only [RingHom.id_apply]
      rw [← map_smul,← pair_smul,mul_zero] }
  map_vadd' := by
    intro v w
    change frame p u (h,w+v) = turn u (pairVec (0,w)) + frame p u (h,v)
    unfold frame
    rw [← add_assoc,← map_add,← pair_add,zero_add]
  norm_map := by
    intro v
    change ‖turn u (pairVec (0,v))‖ = ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [norm_pairVec 0 v,norm_nonneg (pairVec (0,v)),norm_nonneg v]

end SpherePacking7.Fan
