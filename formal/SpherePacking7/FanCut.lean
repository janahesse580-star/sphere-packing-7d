module

public import SpherePacking7.FanNormal

/-! An exit wall gives an isometric lower-dimensional chart and contributes one new distinct equidistant center. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n) {p a : E n}

def site (ha : a ∈ F.normals p) := Classical.choose (F.normals_iff.mp ha).2

theorem site_prop (ha : a ∈ F.normals p) :
    F.site ha ∈ contenders C.pack C.x ∧ 0 < F.margin (F.site ha) p ∧
    F.normal p (F.site ha) = a :=
  Classical.choose_spec (F.normals_iff.mp ha).2

theorem site_mem (ha : a ∈ F.normals p) : F.site ha ∈ C.X :=
  ((mem_contenders _ _ _).mp (F.site_prop ha).1).2.1

theorem site_fresh (ha : a ∈ F.normals p) : F.site ha ∉ F.A := by
  intro hm
  exact (F.site_prop ha).2.1.ne' ((F.margin_zero _ _).mpr (F.equal _ _ hm))

theorem site_equal (ha : a ∈ F.normals p) (z : E n) :
    dist (F.e z) C.x = dist (F.e z) (F.site ha) ↔ score p a z = 1 := by
  rw [F.score_normal (F.site_prop ha).2.1,(F.site_prop ha).2.2]

section
variable (G : Face C (n+1)) {v u : E (n+1)}

def cut (hu : u ∈ G.normals v) : Face C n where
  e := G.e.comp (wall v u)
  A := insert (G.site hu) G.A
  center := Finset.mem_insert_of_mem G.center
  sub := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact G.site_mem hu
    · exact G.sub _ h
  count := by
    rw [Finset.card_insert_of_notMem (G.site_fresh hu)]
    have h := G.count
    omega
  locus z := by
    have hn := (G.normals_iff.mp hu).1
    constructor
    · rintro ⟨w,rfl⟩ y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact (G.site_equal hu _).mpr (score_wall v hn w)
      · exact G.equal _ _ h
    · intro h
      obtain ⟨y,rfl⟩ := (G.locus z).mpr fun y hy => h y (Finset.mem_insert_of_mem hy)
      obtain ⟨w,rfl⟩ := (wall_iff hn).mpr
        ((G.site_equal hu y).mp (h _ (Finset.mem_insert_self _ _)))
      exact ⟨w,rfl⟩

theorem cut_region (hu : u ∈ G.normals v) :
    (G.cut hu).region = base G.region v u := rfl

theorem cut_radius (hu : u ∈ G.normals v) (w : E n) :
    (G.cut hu).radiusSq w = G.radiusSq (wall v u w) := rfl

end
end Face
end SpherePacking7.Fan
