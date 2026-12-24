module

public import SpherePacking7.FanBridge
public import SpherePacking7.FanDirections
public import SpherePacking7.FanHinge

/-! Dichotomy for a face: nonnegative signed sum, or all sides short and a low central radius. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Exterior
variable {C : Cell} {F : Face C 2} {p : E 2}

def AllShort (F : Face C 2) (p : E 2) := ∀ s : Side F p, ∀ i, s.Short i

theorem short_closure (hp : F.Foot p) (hn : ¬ Crossing F p)
    (he : ∃ s : Side F p, ∃ i, s.Short i) : AllShort F p := by
  have both (s : Side F p) (h : ∃ i, s.Short i) : ∀ i, s.Short i := by
    obtain ⟨i,hi⟩ := h
    have hj : s.Short (!i) := Classical.byContradiction fun h => hn ⟨s,i,hi,h⟩
    intro k
    cases i <;> cases k <;> first | exact hi | exact hj
  intro s
  apply both
  by_contra h
  obtain ⟨t,u,ht,hu,y,hy,he₁,he₂⟩ := common_exit hp.inside
    (fun a => ∃ i, a.Short i) he ⟨s,h⟩
  have hne : t ≠ u := fun htu => hu (htu ▸ ht)
  exact hu (u.short_of_meet t hne hy he₂ he₁ (t.all_below hp (both t ht) y hy he₁))

theorem dichotomy (hp : F.Apex p) :
    Balance F p ∨ (F.Foot p ∧ F.radiusSq p ≤ 27/16 ∧ AllShort F p) := by
  by_cases he : ∃ s : Side F p, ∃ i, s.Low i
  · obtain ⟨s,i,hi⟩ := he
    have hf := hi.short.foot hp
    have hb := hi.face_le hf
    by_cases hc : Crossing F p
    · exact Or.inl (hc.balance hf hb)
    exact Or.inr ⟨hf,hb,short_closure hf hc ⟨s,i,hi.short⟩⟩
  left
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ =>
    s.cost_nonneg (fun hl => he ⟨s,i,hl⟩)

theorem AllShort.angles (h : AllShort F p) (hp : F.Foot p) :
    ∑ s : Side F p, ∑ i : Bool, s.beta i = 2*Real.pi := by
  simp_rw [show ∀ s : Side F p, ∑ i : Bool, s.beta i = s.angle from
    fun s => (h s false).angle_eq hp]
  exact angle_sum hp.inside

end SpherePacking7.Fan
