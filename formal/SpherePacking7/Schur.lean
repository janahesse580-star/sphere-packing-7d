module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Fraction-free Schur certificates for integer matrices, with signs interpreted over the reals. -/

@[expose] public noncomputable section

open scoped Classical

namespace SpherePacking7.Schur



abbrev ZMat (n : ℕ) := Fin n → Fin n → ℤ
abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def form (A : ZMat n) (v w : Vec n) : ℝ := ∑ i, ∑ j, v i * w j * (A i j : ℝ)

structure PD (A : ZMat n) : Prop where
  symm : ∀ i j, A i j = A j i
  pos : ∀ v : Vec n, v ≠ 0 → 0 < form A v v

theorem PD.nonneg {A : ZMat n} (h : PD A) (v : Vec n) : 0 ≤ form A v v := by
  rcases eq_or_ne v 0 with h0|h0
  · simp [form,h0]
  · exact (h.pos v h0).le

theorem empty (A : ZMat 0) : PD A where
  symm i := Fin.elim0 i
  pos _v h := False.elim (h (funext fun i => Fin.elim0 i))

def tail (A : ZMat (n+1)) : ZMat n := fun i j => A i.succ j.succ
def rest (v : Vec (n+1)) : Vec n := fun i => v i.succ

def row (A : ZMat (n+1)) (v : Vec n) := ∑ i, (A 0 i.succ : ℝ) * v i

theorem split_form (A : ZMat (n+1)) (h : ∀ i : Fin n, A 0 i.succ = A i.succ 0)
    (v w : Vec (n+1)) :
    form A v w = v 0 * w 0 * A 0 0 + v 0 * row A (rest w) +
      w 0 * row A (rest v) + form (tail A) (rest v) (rest w) := by
  unfold form
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n:=n)]
  rw [Finset.sum_add_distrib]
  unfold row rest tail
  simp only [Finset.mul_sum, ← h, mul_comm,mul_left_comm,mul_assoc]
  ring

theorem PD.tail {A : ZMat (n+1)} (h : PD A) : PD (tail A) where
  symm _ _ := h.symm _ _
  pos v hv := by
    let w : Vec (n+1) := Fin.cons 0 v
    have hw : rest w = v := by ext i; simp [rest,w]
    have hn : w ≠ 0 := by
      intro he
      apply hv
      rw [← hw,he]
      rfl
    have hp := h.pos w hn
    rw [split_form A (fun i => h.symm _ _),hw,show w 0 = 0 by simp [w]] at hp
    simpa using hp

/-- One exact pivot check, including symmetry of the row used. -/
abbrev Step (A : ZMat (n+1)) (d : ℤ) (B : ZMat n) :=
  0 < A 0 0 ∧ 0 < d ∧ (∀ i : Fin n, A 0 i.succ = A i.succ 0) ∧
    ∀ i j : Fin n, A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ = d * B i j

variable {A : ZMat (n+1)} {d : ℤ} {B : ZMat n}

theorem schur_eq (hs : Step A d B) (v : Vec n) :
    (A 0 0:ℝ) * form (tail A) v v - (row A v)^2 = d * form B v v := by
  unfold form row tail
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : (A 0 0:ℝ) * A i.succ j.succ - (A 0 i.succ:ℝ) * A 0 j.succ = d * (B i j:ℝ) :=
    by exact_mod_cast hs.2.2.2 i j
  linear_combination v i * v j * he

theorem completed_square (hs : Step A d B) (v : Vec (n+1)) :
    (A 0 0:ℝ) * form A v v =
      ((A 0 0:ℝ) * v 0 + row A (rest v))^2 + d * form B (rest v) (rest v) := by
  rw [split_form A hs.2.2.1, ← schur_eq hs]
  ring

theorem lift (hs : Step A d B) (hb : PD B) : PD A where
  symm i j := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact Fin.cases rfl (fun l => hs.2.2.1 l) j
    · refine Fin.cases ((hs.2.2.1 k).symm) (fun l => ?_) j
      apply mul_left_cancel₀ (ne_of_gt hs.1)
      have h1 := hs.2.2.2 k l
      have h2 := hs.2.2.2 l k
      rw [hb.symm k l] at h1
      linarith
  pos v hv := by
    have h0 : (0:ℝ) < A 0 0 := by exact_mod_cast hs.1
    have hd : (0:ℝ) < d := by exact_mod_cast hs.2.1
    apply pos_of_mul_pos_right _ h0.le
    rw [completed_square hs]
    by_cases h : rest v = 0
    · have hn : v 0 ≠ 0 := by
        intro hz
        apply hv
        ext i
        exact Fin.cases hz (fun j => congrFun h j) i
      rw [h]
      simp [row,form,h0.ne',hn,sq_pos_of_ne_zero]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (hb.pos _ h))

/-- Auxiliary integer matrices are stored in fixed width offset binary,
least significant field first. No safety property of the encoder is required. -/
def packed (n bits data : ℕ) : ZMat n := fun i j =>
  (((data >>> (bits * (n*i.val+j.val))) % (2^bits) : ℕ) : ℤ) -
    ((2^(bits-1) : ℕ):ℤ)

end SpherePacking7.Schur
