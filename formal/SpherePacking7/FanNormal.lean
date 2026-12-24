module

public import SpherePacking7.FanFace

/-! Normalizing the finitely many strict inequalities and verifying radial coverage on any face. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)


def normals (p : E n) :=
  (((contenders C.pack C.x).filter fun y => 0 < F.margin y p).image (F.normal p)).erase 0

theorem normals_iff {p a : E n} :
    a ∈ F.normals p ↔ a ≠ 0 ∧ ∃ y ∈ contenders C.pack C.x, 0 < F.margin y p ∧ F.normal p y = a := by
  simp [normals,and_assoc]

theorem score_limit {p z : E n} {y : Space} (hy : 0 < F.margin y p) :
    0 ≤ F.margin y z ↔ score p (F.normal p y) z ≤ 1 := by
  rw [F.margin_factor hy,mul_nonneg_iff_of_pos_left hy,sub_nonneg]

theorem score_normal {p z : E n} {y : Space} (hy : 0 < F.margin y p) :
    dist (F.e z) C.x = dist (F.e z) y ↔ score p (F.normal p y) z = 1 := by
  rw [← F.margin_zero,F.margin_factor hy,mul_eq_zero,or_iff_right hy.ne',sub_eq_zero,eq_comm]

theorem test_entry {p z : E n} {y : Space} (hy : y ∈ contenders C.pack C.x)
    (hm : 0 < F.margin y p) (h : ∀ a ∈ F.normals p, score p a z ≤ 1) : 0 ≤ F.margin y z := by
  rw [F.score_limit hm]
  by_cases hn : F.normal p y = 0
  · simp [hn,score]
  exact h _ ((F.normals_iff).mpr ⟨hn,y,hy,hm,rfl⟩)

theorem form {p : E n} (hp : p ∈ F.region) : Form F.region p (F.normals p) := by
  refine ⟨F.compact,F.convex,hp,fun _ ha => (F.normals_iff.mp ha).1,?_,?_⟩
  · intro a ha z hz
    obtain ⟨y,hy,hm,rfl⟩ := (F.normals_iff.mp ha).2
    exact (F.score_limit hm).mp ((F.mem_iff z).mp hz y hy)
  · intro z hz t ht h
    rw [F.mem_iff]
    intro y hy
    rcases ((F.mem_iff p).mp hp y hy).eq_or_lt with he|he
    · have hm := (F.mem_iff z).mp hz y hy
      rw [F.margin_affine y p z,← he] at hm
      rw [F.margin_affine y p,← he,score_ray]
      exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonneg.mp hm))
    · exact F.test_entry hy he h

def Interior (p : E n) :=
  p ∈ F.region ∧ ∀ y ∈ C.X, y ∉ F.A → 0 < F.margin y p

theorem interior_iff {p : E n} (hi : F.Interior p) (z : E n) :
    z ∈ F.region ↔ ∀ a ∈ F.normals p, score p a z ≤ 1 := by
  constructor
  · exact fun hz a ha => (F.form hi.1).limit a ha z hz
  intro h
  rw [F.mem_iff]
  intro y hy
  by_cases ha : y ∈ F.A
  · exact ((F.margin_zero z y).mpr (F.equal z y ha)).ge
  exact F.test_entry hy (hi.2 y ((mem_contenders _ _ _).mp hy).2.1 ha) h

end Face
end SpherePacking7.Fan
