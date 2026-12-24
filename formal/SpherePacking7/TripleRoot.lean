module

public import SpherePacking7.TripleSectors

/-! A checked root net combined with a checked subdivision certifies every point of its closed angular box. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Control Net R140

variable {s i j k w m g : ℕ} {P : Target}

def phi (s : ℕ) (p : Point) := tri s p.x p.y p.z
def gram (p : Point) := Triple.determinant p.x p.y p.z

def Statement (P : Target) (s : ℕ) (p : Point) :=
  P p (bias+factor*phi s p) (bias+factor*gram p)

def Done (P : Target) (s i j k : ℕ) : Prop :=
  ∀ p, (top s i j k).Contains p → Statement P s p

theorem finish (hs : s ≤ 2) (hi : i ≤ last s) (hj : j ≤ last s) (hk : k ≤ last s)
    (hz : start s i j k w m g)
    (h : Proved (dim s) bits (job s i j k m g) P) :
    Done P s i j k := by
  have hx := seg_valid hs hi
  have hy := seg_valid hs hj
  have ht := seg_valid hs hk
  have hv : (job s i j k m g).box.Valid := ⟨hx,hy,ht⟩
  unfold start at hz
  obtain ⟨hm,hg⟩ := Bool.and_eq_true_iff.mp hz
  intro p hp
  refine Net.root (j:=job s i j k m g) (F:=phi s) (G:=gram) hv hm hg ?_ ?_ h hp
  · intro q hq
    exact triExpr_ok (sector hs hi (hx.inside hq.1))
      (sector hs hj (hy.inside hq.2.1)) (sector hs hk (ht.inside hq.2.2))
      (input_x _ _ _ _ hx.1) (input_y _ _ _ _ hy.1) (input_z _ _ _ _ ht.1)
  · intro q _
    exact gExpr_ok (input_x _ _ _ _ hx.1) (input_y _ _ _ _ hy.1) (input_z _ _ _ _ ht.1)

def AllBoxes (P : Target) (s : ℕ) :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ last s → Done P s i j k

theorem AllBoxes.sorted (h : AllBoxes P s) (hs : s ≤ 2) {x y z : ℝ}
    (lo : -1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hi : z ≤ highest s) :
    Statement P s ⟨x,y,z⟩ := by
  obtain ⟨i,hx⟩ := choose_sector hs ⟨lo,hxy.trans (hyz.trans hi)⟩
  obtain ⟨j,hy⟩ := choose_sector hs ⟨lo.trans hxy,hyz.trans hi⟩
  obtain ⟨k,hz⟩ := choose_sector hs ⟨(lo.trans hxy).trans hyz,hi⟩
  exact h i j k (hx.mono hy hxy) (hy.mono hz hyz) hz.bound _ ⟨hx.inside,hy.inside,hz.inside⟩

end SpherePacking7.TCheck
