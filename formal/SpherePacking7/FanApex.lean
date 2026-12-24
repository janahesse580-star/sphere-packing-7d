module

public import SpherePacking7.FanRadius

/-! Nearest points and their radial quadratic lower bounds. Boundary minimizers are allowed. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)


open Exterior

def Apex (p : E n) :=
  p ∈ F.region ∧ ∀ z ∈ F.region, 0 ≤ ⟪F.e p-C.x,F.e z-F.e p⟫

theorem apex_exists (h : F.region.Nonempty) : ∃ p, F.Apex p := by
  have hc : Convex ℝ (F.e '' F.region) := F.convex.affine_image F.e.toAffineMap
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex (h.image F.e)
    (F.compact.image F.e.continuous).isComplete hc C.x
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he
  obtain ⟨p,hp,rfl⟩ := hv
  refine ⟨p,hp,fun z hz => ?_⟩
  have hh := hi (F.e z) ⟨z,hz,rfl⟩
  rwa [← neg_sub,inner_neg_left,neg_nonpos] at hh

theorem shift (p z : E n) :
    F.radiusSq z = F.radiusSq p + 2*⟪F.e p-C.x,F.e z-F.e p⟫ + dist z p^2 := by
  unfold radiusSq
  rw [← F.e.dist_map z p,dist_eq_norm,dist_eq_norm,dist_eq_norm,
    show F.e z-C.x = F.e p-C.x+(F.e z-F.e p) by abel,norm_add_sq_real]

theorem shift_ray (p z : E n) (t : ℝ) :
    F.radiusSq (ray p z t) = along (F.radiusSq p) (F.radiusSq z) t +
      2*t*(1-t)*⟪F.e p-C.x,F.e z-F.e p⟫ := by
  rw [F.shift p _,F.shift p z,apply_ray]
  have hd : dist (ray p z t) p ^ 2 = t^2 * dist z p ^ 2 := by
    rw [dist_eq_norm,dist_eq_norm,ray,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
  rw [hd,ray,add_sub_cancel_right,real_inner_smul_right,along]
  ring

variable {F} {p z : E n}

theorem Apex.minimal (hp : F.Apex p) (hz : z ∈ F.region) :
    F.radiusSq p ≤ F.radiusSq z := by
  rw [F.shift p z]
  linarith [hp.2 z hz,sq_nonneg (dist z p)]

theorem Apex.le {a b t : ℝ} (hp : F.Apex p) (hz : z ∈ F.region)
    (ha : a ≤ F.radiusSq p) (hb : b ≤ F.radiusSq z) (ht : t ∈ Icc (0:ℝ) 1) :
    along a b t ≤ F.radiusSq (ray p z t) := by
  rw [F.shift_ray]
  apply le_add_of_le_of_nonneg
  · unfold along
    have hx : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right hb (sq_nonneg t)]
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.1)
      (sub_nonneg.mpr ht.2)) (hp.2 z hz)

end Face
end SpherePacking7.Fan
