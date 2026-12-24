module

public import SpherePacking7.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Ordered distinct-index sums. These formulas hold for empty sets and singleton sets too. -/

@[expose] public noncomputable section

open Set
open scoped Classical

namespace SpherePacking7

variable {α : Type}

def pairs (s : Finset α) (f : α → α → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, f i j

def trips (s : Finset α) (f : α → α → α → ℝ) :=
  ∑ i ∈ s, pairs (s.erase i) (f i)

variable {s : Finset α} {f g : α → α → ℝ} {F G : α → α → α → ℝ}

theorem erase_sum (s : Finset α) (i : α) (u : α → ℝ) :
    ∑ j ∈ s.erase i, u j = ∑ j ∈ s, if j ≠ i then u j else 0 := by
  rw [← Finset.sum_filter]
  have h : s.erase i = s.filter (fun j => j ≠ i) := by ext; simp [and_comm]
  rw [h]

theorem pairs_ite (s : Finset α) (f : α → α → ℝ) :
    pairs s f = ∑ i ∈ s, ∑ j ∈ s, if i ≠ j then f i j else 0 := by
  unfold pairs
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [erase_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; rfl
  simp [h,Ne.symm h]

theorem pairs_offDiag (s : Finset α) (f : α → α → ℝ) :
    pairs s f = ∑ p ∈ s.offDiag, f p.1 p.2 := by
  have h : s.offDiag = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := by
    ext; simp [and_assoc]
  rw [h,Finset.sum_filter, Finset.sum_product,pairs_ite]

theorem trips_ite (s : Finset α) (F : α → α → α → ℝ) :
    trips s F = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0 := by
  unfold trips
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairs_ite,erase_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp
  simp only [Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte]
  rw [erase_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : i = k
  · subst k; simp
  simp [h,e,Ne.symm e]

theorem pairs_swap (s : Finset α) (f : α → α → ℝ) :
    pairs s (fun i j => f j i) = pairs s f := by
  rw [pairs_ite,pairs_ite,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; rfl
  simp [h,Ne.symm h]

theorem trips_cycle (s : Finset α) (f : α → α → α → ℝ) :
    trips s (fun i j k => f j k i) = trips s f := by
  rw [trips_ite,trips_ite,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [ne_comm (a:=i) (b:=j),ne_comm (a:=i) (b:=k),and_comm,and_left_comm]

theorem trips_cycle' (s : Finset α) (f : α → α → α → ℝ) :
    trips s (fun i j k => f k i j) = trips s f :=
  (trips_cycle s (fun i j k => f j k i)).trans (trips_cycle s f)

theorem trips_swap (s : Finset α) (f : α → α → α → ℝ) :
    trips s (fun i j k => f i k j) = trips s f :=
  Finset.sum_congr rfl fun _ _ => pairs_swap _ _

theorem pairs_le (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j ≤ g i j) : pairs s f ≤ pairs s g := by
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  exact h _ hi _ hj hn.symm

theorem trips_le (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
    F i j k ≤ G i j k) : trips s F ≤ trips s G := by
  refine Finset.sum_le_sum fun i hi => pairs_le fun j hj k hk hjk => ?_
  obtain ⟨h1,hj⟩ := Finset.mem_erase.mp hj
  obtain ⟨h2,hk⟩ := Finset.mem_erase.mp hk
  exact h _ hi _ hj _ hk h1.symm h2.symm hjk

theorem pairs_congr (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = g i j) : pairs s f = pairs s g :=
  le_antisymm (pairs_le fun i u j v w => (h i u j v w).le)
    (pairs_le fun i u j v w => (h i u j v w).ge)

theorem trips_congr (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
    F i j k = G i j k) : trips s F = trips s G :=
  le_antisymm (trips_le fun i u j v k w a b c => (h i u j v k w a b c).le)
    (trips_le fun i u j v k w a b c => (h i u j v k w a b c).ge)

theorem split_pairs (s : Finset α) (f : α → α → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, f i j = (∑ i ∈ s, f i i) + pairs s f := by
  rw [pairs,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase _ _ hi).symm

theorem split_at (F : α → α → α → ℝ) {i : α} (hi : i ∈ s) :
    (∑ j ∈ s, ∑ k ∈ s, F i j k) =
    F i i i + (∑ j ∈ s.erase i, (F i i j + F i j i + F i j j)) +
    pairs (s.erase i) (F i) := by
  rw [← Finset.add_sum_erase _ _ hi,← Finset.add_sum_erase s (F i i) hi]
  have he : ∀ j, (∑ k ∈ s, F i j k) = F i j i + ∑ k ∈ s.erase i, F i j k :=
    fun j => (Finset.add_sum_erase _ _ hi).symm
  rw [Finset.sum_congr (s₁:=s.erase i) rfl (fun j _ => he j), Finset.sum_add_distrib,
    split_pairs (s.erase i) (F i)]
  simp only [Finset.sum_add_distrib]
  ring

theorem split_trips (s : Finset α) (F : α → α → α → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, F i j k =
    (∑ i ∈ s, F i i i) + pairs s (fun i j => F i i j + F i j i + F i j j) + trips s F := by
  unfold pairs trips
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => split_at F hi

theorem trips_pair (s : Finset α) (f : α → α → ℝ) :
    trips s (fun i j _ => f i j) = ((s.card:ℝ)-2) * pairs s f := by
  unfold trips pairs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := Finset.card_pos.mpr (show (s.erase i).Nonempty from ⟨j,hj⟩)
  have h2 := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hj,Nat.cast_sub h1,
    Finset.card_erase_of_mem hi,Nat.cast_sub h2,Nat.cast_one]
  ring

theorem pairs_add (s : Finset α) (f g : α → α → ℝ) :
    pairs s (fun i j => f i j + g i j) = pairs s f + pairs s g := by
  simp only [pairs,Finset.sum_add_distrib]

theorem trips_add (s : Finset α) (f g : α → α → α → ℝ) :
    trips s (fun i j k => f i j k + g i j k) = trips s f + trips s g := by
  simp only [trips,pairs,Finset.sum_add_distrib]

theorem pairs_sub (s : Finset α) (f g : α → α → ℝ) :
    pairs s (fun i j => f i j - g i j) = pairs s f - pairs s g := by
  simp only [pairs,Finset.sum_sub_distrib]

theorem trips_sub (s : Finset α) (F G : α → α → α → ℝ) :
    trips s (fun i j k => F i j k - G i j k) = trips s F - trips s G := by
  simp only [trips,pairs,Finset.sum_sub_distrib]

theorem pairs_mul (s : Finset α) (f : α → α → ℝ) (c : ℝ) :
    pairs s (fun i j => c * f i j) = c * pairs s f := by
  simp only [pairs,← Finset.mul_sum]

theorem trips_mul (s : Finset α) (F : α → α → α → ℝ) (c : ℝ) :
    trips s (fun i j k => c * F i j k) = c * trips s F := by
  simp only [trips,pairs,← Finset.mul_sum]

theorem pairs_div (s : Finset α) (f : α → α → ℝ) (c : ℝ) :
    pairs s (fun i j => f i j / c) = pairs s f / c := by
  simp only [pairs,← Finset.sum_div]

theorem trips_div (s : Finset α) (F : α → α → α → ℝ) (c : ℝ) :
    trips s (fun i j k => F i j k / c) = trips s F / c := by
  simp only [trips,pairs,← Finset.sum_div]

theorem pairs_filter (s : Finset α) (p : α → Prop) [DecidablePred p] (f : α → α → ℝ) :
    pairs (s.filter p) f = pairs s (fun i j => if p i ∧ p j then f i j else 0) := by
  rw [pairs_ite,pairs_ite]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i
  · simp only [h, ↓reduceIte, true_and]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : p j <;> simp [h']
  · simp [h]

theorem trips_filter (s : Finset α) (p : α → Prop) [DecidablePred p]
    (F : α → α → α → ℝ) :
    trips (s.filter p) F =
    trips s (fun i j k => if p i ∧ p j ∧ p k then F i j k else 0) := by
  rw [trips_ite,trips_ite]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i
  · simp only [h, ↓reduceIte,true_and]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h' : p j
    · simp only [h', ↓reduceIte,true_and]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h'' : p k <;> simp [h'']
    · simp [h']
  · simp [h]

end SpherePacking7
