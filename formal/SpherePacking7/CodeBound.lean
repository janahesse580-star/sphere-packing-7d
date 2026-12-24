module

public import SpherePacking7.Harmonics

/-! The finite spherical code inequality for the four half-open neighbour windows. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

namespace Code

open Harmonic

def Positive (f : ℝ → ℝ) := ∀ (s : Finset Space) (v : Space → Space), (∀ i ∈ s, ‖v i‖ = 1) →
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f ⟪v i,v j⟫

theorem positive_P (j : ℕ) : Positive (P 7 j) :=
  fun _ _ hv => (P_factors hv j).sum_nonneg

theorem Positive.add {f g : ℝ → ℝ} (hf : Positive f) (hg : Positive g) :
    Positive (fun u => f u + g u) := by
  intro s v hv
  simp only [Finset.sum_add_distrib]
  exact add_nonneg (hf s v hv) (hg s v hv)

theorem Positive.scale {f : ℝ → ℝ} (hf : Positive f) {c : ℝ} (hc : 0 ≤ c) :
    Positive (fun u => c * f u) := by
  intro s v hv
  simp only [← Finset.mul_sum]
  exact mul_nonneg hc (hf s v hv)

theorem lower_sum {c : ℝ} {f : ℝ → ℝ} (hf : Positive (fun u => f u - c))
    (s : Finset Space) (v : Space → Space) (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    c * s.card^2 ≤ ∑ i ∈ s, ∑ j ∈ s, f ⟪v i,v j⟫ := by
  have h := hf s v hv
  simp only [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at h
  linarith

theorem upper_sum {t : ℝ} {f : ℝ → ℝ} (hf : ∀ u : ℝ, -1 ≤ u → u ≤ t → f u ≤ 0)
    (s : Finset Space) (v : Space → Space) (hv : ∀ i ∈ s, ‖v i‖ = 1)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫ ≤ t) :
    ∑ i ∈ s, ∑ j ∈ s, f ⟪v i,v j⟫ ≤ s.card * f 1 := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  calc
    _ ≤ f ⟪v i,v i⟫ := by
      rw [← Finset.add_sum_erase _ _ hi]
      refine add_le_of_nonpos_right (Finset.sum_nonpos ?_)
      intro j hji
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hji
      have h := abs_real_inner_le_norm (v i) (v j)
      rw [hv i hi,hv j hj,one_mul] at h
      exact hf _ (abs_le.mp h).1 (ht _ hi _ hj hne.symm)
    _ = f 1 := by rw [real_inner_self_eq_norm_sq,hv i hi,one_pow]

theorem count {r c : ℝ} {f : ℝ → ℝ} {N : ℕ} (hr : r ≤ E₄) (hc : 0 < c)
    (hf : Positive (fun u => f u - c))
    (hs : ∀ u : ℝ, -1 ≤ u → u ≤ 1 - 2/r^2 → f u ≤ 0)
    (hN : f 1 < (N+1:ℝ)*c)
    {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (near hX x r).card ≤ N := by
  let s := near hX x r
  have hv : ∀ i ∈ s, ‖direction x i‖ = 1 :=
    fun _ hi => norm_direction ((mem_near hX).mp hi).2.1
  have ht := (lower_sum hf _ _ hv).trans (upper_sum hs _ _ hv fun _ hi _ hj hne =>
    near_cosine hX hx hi hj hne hr)
  by_contra! h
  have hn : (N:ℝ)+1 ≤ (s.card:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
  have hm : 0 < (s.card:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hh := hN.trans_le (mul_le_mul_of_nonneg_right hn hc.le)
  linarith [mul_lt_mul_of_pos_left hh hm]

end Code

end SpherePacking7
