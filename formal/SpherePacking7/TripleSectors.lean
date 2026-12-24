module

public import SpherePacking7.TripleSeed

/-! Closed angular domains for the three maximal shells. The least covering right endpoint gives a monotone selection including every common boundary. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Control Net R140

def last (s : ℕ) := if s = 0 then 7 else 1
def radius (s : ℕ) := if s = 0 then E₁ else if s = 1 then E₂ else E₃
def highest (s : ℕ) := 1 - 2/(radius s)^2

variable {s i : ℕ} {u v : ℝ}

theorem seg_valid (hs : s ≤ 2) (hi : i ≤ last s) : (seg s i).Valid := by
  interval_cases s <;> norm_num [last] at hi <;> interval_cases i <;> decide

theorem seg_first (hs : s ≤ 2) : (seg s 0).left = -1 := by
  interval_cases s <;> norm_num [seg,Span.left]

theorem seg_last (hs : s ≤ 2) : (seg s (last s)).right = highest s := by
  interval_cases s <;> norm_num [seg,last,Span.right,highest,radius,E₁,E₂,E₃]

theorem linked (hs : s ≤ 2) (hi : i < last s) :
    (seg s (i+1)).left = (seg s i).right := by
  interval_cases s <;> norm_num [last] at hi <;>
    (first | subst i | interval_cases i) <;> norm_num [seg,Span.left,Span.right]

theorem sector (hs : s ≤ 2) (hi : i ≤ last s)
    (h : u ∈ Set.Icc (seg s i).left (seg s i).right) :
    Sector s (tag s i) u := by
  interval_cases s <;> norm_num [last] at hi <;> interval_cases i <;>
    norm_num [seg,Span.left,Span.right,tag,Sector,Bands,OnBand] at h ⊢ <;>
    rcases h with ⟨h₁,h₂⟩
  all_goals repeat' apply And.intro
  all_goals first | linarith | left; linarith | right; linarith

structure InSector (s i : ℕ) (u : ℝ) : Prop where
  bound : i ≤ last s
  inside : u ∈ Set.Icc (seg s i).left (seg s i).right
  least : ∀ j, u ≤ (seg s j).right → i ≤ j

theorem choose_sector (hs : s ≤ 2) (h : u ∈ Set.Icc (-1) (highest s)) :
    ∃ i, InSector s i u := by
  have hh : u ≤ (seg s (last s)).right := (seg_last hs).symm ▸ h.2
  have e : ∃ i, u ≤ (seg s i).right := ⟨_,hh⟩
  let i := Nat.find e
  have hi : i ≤ last s := Nat.find_min' e hh
  have hm : ∀ j, u ≤ (seg s j).right → i ≤ j := fun _ hj => Nat.find_min' e hj
  refine ⟨i,hi,⟨?_,Nat.find_spec e⟩,hm⟩
  generalize hne : i = k at *
  cases k with
  | zero => rw [seg_first hs]; exact h.1
  | succ n =>
    rw [linked hs (show n < last s from hi)]
    exact le_of_not_ge fun hu => Nat.not_succ_le_self _ (hm n hu)

theorem InSector.mono {j : ℕ} (hi : InSector s i u) (hj : InSector s j v)
    (h : u ≤ v) : i ≤ j := hi.least j (h.trans hj.inside.2)

end SpherePacking7.TCheck
