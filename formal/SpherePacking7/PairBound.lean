module

public import SpherePacking7.PairComplete

/-! The full double-cap estimate, with no condition on the packing other than pairwise separation. -/

@[expose] public section

namespace SpherePacking7

open Net


open R140

theorem boundP {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X)
    (i : Space) (hi : i ∈ nb hX x) (j : Space) (hj : j ∈ nb hX x) (hne : i ≠ j) :
    cost₂ x i j ≤ cap₂ x i j + triH x i j := by
  obtain ⟨hxi,hi'⟩ := near_dist hX hx hi
  obtain ⟨hxj,hj'⟩ := near_dist hX hx hj
  have hij := hX ((mem_nb hX).mp hi).1 ((mem_nb hX).mp hj).1 hne
  exact PCheck.arbitrary PCheck.complete ⟨hxi,hxj,hij,hi',hj'⟩

end SpherePacking7
