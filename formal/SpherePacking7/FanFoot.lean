module

public import SpherePacking7.FanProject

/-! The perpendicular foot in a face with a short point. The triangle inequality alone now gives the adjacent-radius inequality. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)


structure Foot (p : E n) : Prop where
  inside : F.Interior p
  sq : ∀ z, F.radiusSq z = F.radiusSq p + dist z p ^ 2
  small : F.radiusSq p < 2
  outside : ∀ y ∈ C.X, y ∉ F.A → 4 ≤ dist (F.e p) y ^ 2 + F.radiusSq p

variable {F} {p z : E n}

theorem Apex.foot (hp : F.Apex p) (hz : F.radiusSq z < 2) : F.Foot p := by
  obtain ⟨v,w,hw⟩ := F.projection hz
  have he := F.pythagoras hw
  have hs : F.radiusSq v < 2 := by linarith [he z,sq_nonneg (dist z v)]
  have hpos (y : Space) (hy : y ∈ C.X) (hne : y ∉ F.A) : 0 < F.margin y v := by
    rw [margin]
    linarith [F.far hw hy hne]
  have hv : v ∈ F.region := by
    intro y hy
    by_cases h : y ∈ F.A
    · exact (F.equal v y h).le
    exact (F.margin_iff v y).mp (hpos y hy h).le
  have h : p = v := by
    apply dist_eq_zero.mp
    nlinarith [hp.minimal hv,he p]
  subst v
  exact ⟨⟨hp.1,hpos⟩,he,hs,fun _ hy hne => F.far hw hy hne⟩

theorem Foot.apex (hp : F.Foot p) : F.Apex p := by
  refine ⟨hp.inside.1,fun y _ => ?_⟩
  linarith [F.shift p y,hp.sq y]

theorem Foot.adjacent (hp : F.Foot p) {y : Space} (hy : y ∈ C.X) (hne : y ∉ F.A)
    (he : dist (F.e z) C.x = dist (F.e z) y) :
    4 ≤ (4-F.radiusSq p)*F.radiusSq z := by
  by_cases hs : 2 ≤ F.radiusSq z
  · nlinarith [hp.small]
  have hd := dist_triangle (F.e p) (F.e z) y
  rw [← he,F.e.dist_map,dist_comm p z] at hd
  have hh := pow_le_pow_left₀ dist_nonneg hd 2
  have hw : 2-F.radiusSq z ≤ dist z p * dist (F.e z) C.x := by
    have hq : F.radiusSq z = dist (F.e z) C.x ^ 2 := rfl
    linarith only [hp.outside y hy hne,hp.sq z,hh,hq]
  have hf := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hs)) hw 2
  rw [mul_pow,← radiusSq,show dist z p ^ 2 = F.radiusSq z-F.radiusSq p by
      linarith [hp.sq z]] at hf
  linarith

theorem Foot.next (hp : F.Foot p) {a : E n} (ha : a ∈ F.normals p)
    (hz : score p a z = 1) : 4 ≤ (4-F.radiusSq p)*F.radiusSq z :=
  hp.adjacent (F.site_mem ha) (F.site_fresh ha) ((F.site_equal ha z).mpr hz)

end Face
end SpherePacking7.Fan
