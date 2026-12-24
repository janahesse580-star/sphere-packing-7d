module

public import SpherePacking7.TripleSorted

/-! Permutation reduction for the inner triples, including ties. A complete finite coverage proof is consumed here. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

open R140

def Bound (x i j k : Space) := Separated x i j k →
  dist x i < E₃ → dist x j < E₃ → dist x k < E₃ → cap₃ x i j k + cost₃ x i j k ≤ 0

variable {x i j k : Space}

theorem asc (H : Covered)
    (h₁ : cosine x i j ≤ cosine x i k) (h₂ : cosine x i k ≤ cosine x j k) :
    Bound x i j k := by
  intro h hi hj hk
  exact sorted H h (max_le (shell_limit hi) (max_le (shell_limit hj) (shell_limit hk))) h₁ h₂

theorem first (hu : Bound x j i k) : Bound x i j k := by
  intro h hi hj hk
  rw [cap₃_swap₁,cost₃_first]
  exact hu ⟨h.xj,h.xi,h.xk,by rw [dist_comm];exact h.ij,h.jk,h.ik⟩ hj hi hk

theorem second (hu : Bound x i k j) : Bound x i j k := by
  intro h hi hj hk
  rw [cap₃_swap₂,cost₃_second]
  exact hu ⟨h.xi,h.xk,h.xj,h.ik,h.ij,by rw [dist_comm];exact h.jk⟩ hi hk hj

theorem unsorted (H : Covered) (x i j k : Space) : Bound x i j k := by
  rcases le_total (cosine x i j) (cosine x i k) with a|a
  · rcases le_total (cosine x i k) (cosine x j k) with b|b
    · exact asc H a b
    rcases le_total (cosine x i j) (cosine x j k) with c|c
    · apply first; apply asc H <;> simp_all only [cosine_swap x i j]
    · apply first; apply second; apply asc H <;>
        simp_all only [cosine_swap x i j,cosine_swap x i k]
  · rcases le_total (cosine x i j) (cosine x j k) with b|b
    · apply second; apply asc H <;> simp_all only [cosine_swap x j k]
    rcases le_total (cosine x i k) (cosine x j k) with c|c
    · apply second; apply first; apply asc H <;>
        simp_all only [cosine_swap x i k,cosine_swap x j k]
    · apply second; apply first; apply second; apply asc H <;>
        simp_all only [cosine_swap x i j,cosine_swap x i k,cosine_swap x j k]

theorem inner_of_covered (H : Covered)
    {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X)
    (i : Space) (hi : i ∈ nb hX x) (j : Space) (hj : j ∈ nb hX x)
    (k : Space) (hk : k ∈ nb hX x) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    dist x i < E₃ → dist x j < E₃ → dist x k < E₃ →
      cap₃ x i j k + cost₃ x i j k ≤ 0 :=
  unsorted H x i j k (separated hX hx hi hj hk hij hik hjk)

end SpherePacking7.TCheck
