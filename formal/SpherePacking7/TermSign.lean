module

public import SpherePacking7.RadixSign

/-! Collect terms by their address in the tensor layout. The sign proof uses a single large-integer comparison with explicit mass and degree bounds. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

def dims (d : Dim) (a : ℕ) : Dim :=
  ⟨a/(d.z+1)/(d.y+1),a/(d.z+1)%(d.y+1),a%(d.z+1)⟩

variable {l : Layout} {p : Point} {i d : Dim} {m : ℕ} {v : ℤ} {x : ℝ}

theorem addr_lt (hi : fitsDim i l.d) : addr l i < size l.d := loc_lt hi.1 hi.2.1 hi.2.2

theorem dims_addr (hi : fitsDim i l.d) : dims l.d (addr l i) = i := by
  obtain ⟨hx,hy,hz⟩ := hi
  have h (n m t : ℕ) (h : t ≤ n) : ((n+1)*m+t)/(n+1) = m := by
    rw [add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
  simp only [dims,addr,loc,h _ _ _ hz,h _ _ _ hy,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hy),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hz)]

variable {α : Type} [Fintype α]

def collect (l : Layout) (I : α → Dim) (A : α → ℤ) (k : ℕ) : ℤ :=
  ∑ i, if addr l (I i) = k then A i else 0

theorem collect_abs (l : Layout) (I : α → Dim) (A : α → ℤ) (k : ℕ) :
    |collect l I A k| ≤ (↑(∑ i, (A i).natAbs):ℤ) := by
  rw [collect,Nat.cast_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp

theorem collect_code {I : α → Dim} (h : ∀ i, fitsDim (I i) l.d) (A : α → ℤ) :
    encode l.bits (size l.d) (collect l I A) = ∑ i, A i * power l (I i) := by
  simp only [encode,collect,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [power,addr_lt (h i)]

theorem collect_real {I : α → Dim} (h : ∀ i, fitsDim (I i) l.d) (A : α → ℤ) (p : Point) :
    (∑ j ∈ Finset.range (size l.d), (collect l I A j:ℝ)*basis l.d (dims l.d j) p) =
      ∑ i, (A i:ℝ)*basis l.d (I i) p := by
  simp only [collect,Int.cast_sum,Finset.sum_mul,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [addr_lt (h i),dims_addr (h i)]

theorem Terms.nonneg (h : Terms l p l.d v m x) (hp : Inside p)
    (hm : m < 2^l.bits) (hc : clean l.bits (size l.d) v) : 0 ≤ x := by
  obtain ⟨α,_,I,A,hI,hA,hv,hx⟩ := h
  have he := (collect_code hI A).trans hv
  have hh : ∀ k < size l.d, -(2:ℤ)^l.bits < collect l I A k ∧ collect l I A k < 2^l.bits := by
    intro k _
    apply abs_lt.mp
    exact lt_of_le_of_lt (collect_abs l I A k) (by exact_mod_cast (hA.trans_lt hm))
  have hn := clean_nonneg hc he hh
  rw [← hx,← collect_real hI]
  refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ (basis_nonneg hp _ _)
  exact_mod_cast hn i (Finset.mem_range.mp hi)

end SpherePacking7.Control
