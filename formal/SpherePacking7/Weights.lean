module

public import SpherePacking7.TermSign
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Fin

/-! Binomial weights of the homogeneous expansion. These weights must be restored before comparing a control net with a polynomial. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

noncomputable def contrib (n : ℕ) (t : ℝ) (f : Row) (i : ℕ) :=
  (n.choose i:ℝ) * f i * basis1 n i t

theorem eval_sum (n : ℕ) (t : ℝ) (f : Row) :
    eval n t f = ∑ i ∈ Finset.range (n+1), contrib n t f i := by
  induction n generalizing f with
  | zero => simp [eval,cone,contrib,basis1]
  | succ n ih =>
    let A (i : ℕ) := (1-t)*contrib n t f i
    let B (i : ℕ) := if i = 0 then 0 else t*contrib n t (fun j => f (j+1)) (i-1)
    have he (i : ℕ) (hi : i ∈ Finset.range (n+1+1)) :
        contrib (n+1) t f i = A i+B i := by
      cases i with
      | zero =>
        simp [contrib,basis1,A,B,pow_succ]
        ring
      | succ i =>
        have hi' : i ≤ n := by rw [Finset.mem_range] at hi;omega
        simp only [contrib,basis1,A,B,Nat.choose_succ_succ,Nat.cast_add,
          Nat.add_sub_add_right,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        rcases eq_or_lt_of_le hi' with rfl|h
        · simp [pow_succ]
          ring
        rw [show n-i = n-(i+1)+1 by omega,pow_succ (1-t),pow_succ t]
        ring
    have hA : A (n+1) = 0 := by simp [A,contrib]
    have hB (i : ℕ) : B (i+1) = t*contrib n t (fun j => f (j+1)) i := by simp [B]
    have hB₀ : B 0 = 0 := by simp [B]
    have hl : eval (n+1) t f = (1-t)*eval n t f + t*eval n t (fun i => f (i+1)) := rfl
    rw [hl,ih,ih,Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_range_succ A,
      Finset.sum_range_succ' B,hA,hB₀,add_zero,add_zero,Finset.mul_sum,Finset.mul_sum]
    simp only [hB,A]

theorem eval_fin (n : ℕ) (t : ℝ) (f : Row) :
    eval n t f = ∑ i : Fin (n+1), ((n.choose i.val:ℝ) * f i.val * basis1 n i.val t) := by
  rw [eval_sum,← Fin.sum_univ_eq_sum_range]
  rfl

abbrev Idx (d : Dim) := Fin (d.x+1) × Fin (d.y+1) × Fin (d.z+1)

def toDim {d : Dim} (a : Idx d) : Dim := ⟨a.1.val,a.2.1.val,a.2.2.val⟩

theorem idx_fits {d : Dim} (a : Idx d) : fitsDim (toDim a) d :=
  ⟨Nat.le_of_lt_succ a.1.isLt,Nat.le_of_lt_succ a.2.1.isLt,Nat.le_of_lt_succ a.2.2.isLt⟩

def weight (d i : Dim) := d.x.choose i.x * d.y.choose i.y * d.z.choose i.z

theorem weight_sum (d : Dim) :
    ∑ a : Idx d, weight d (toDim a) = 2^(d.x+d.y+d.z) := by
  have hw (n : ℕ) : ∑ i : Fin (n+1), n.choose i.val = 2^n :=
    (Fin.sum_univ_eq_sum_range (Nat.choose n) _).trans (Nat.sum_range_choose _)
  simp only [Idx,Fintype.sum_prod_type,weight,toDim,← Finset.mul_sum,← Finset.sum_mul,hw,pow_add]

theorem val_sum (d : Dim) (b m : ℕ) (p : Point) :
    val d b m p = ∑ a : Idx d, (weight d (toDim a):ℝ) *
      entry b m (loc d a.1 a.2.1 a.2.2) * basis d (toDim a) p := by
  simp only [val,tensor,eval_fin,Idx,Fintype.sum_prod_type,weight,toDim,basis,
    Nat.cast_mul,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

end SpherePacking7.Control
