module

public import SpherePacking7.Weights

/-! Kernel evaluation of the weighted radix word of a proposed net. The order agrees with the order of the three real Bernstein evaluations. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

def stack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => stack w f k + (f k <<< (w*k))

def weigh (w n : ℕ) (f : ℕ → ℕ) :=
  stack w (fun i => n.choose i * f i) (n+1)

def word (l : Layout) (b m : ℕ) : ℕ :=
  let d := l.d
  let w := l.bits+1
  weigh (w*(d.z+1)*(d.y+1)) d.x fun i =>
    weigh (w*(d.z+1)) d.y fun j =>
      weigh w d.z fun k => digit (b+2) m (loc d i j k)

def maxMass (d : Dim) (b : ℕ) : ℕ := 2^(d.x+d.y+d.z) * 2^b

theorem stack_eq (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (stack w f n:ℤ) = ∑ i ∈ Finset.range n, (f i:ℤ) * 2^(w*i) := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,Finset.sum_range_succ,Nat.shiftLeft_eq,Nat.cast_add,ih]
    push_cast
    rfl

theorem weigh_eq (w n : ℕ) (f : ℕ → ℕ) :
    (weigh w n f:ℤ) = ∑ i : Fin (n+1), (n.choose i.val:ℤ) * ↑(f i) * 2^(w*i.val) := by
  rw [weigh,stack_eq,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_mul]

def proposed (d : Dim) (b m : ℕ) (a : Idx d) : ℤ :=
  (weight d (toDim a) * digit (b+2) m (loc d a.1 a.2.1 a.2.2) : ℕ)

theorem word_eq (l : Layout) (b m : ℕ) :
    (word l b m:ℤ) = ∑ i : Idx l.d, proposed l.d b m i * power l (toDim i) := by
  simp only [word,weigh_eq,Idx,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,
    proposed,weight,Nat.cast_mul,toDim,power,addr]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have he : (l.bits+1) * loc l.d i j k =
      (l.bits+1)*(l.d.z+1)*(l.d.y+1)*i.val + (l.bits+1)*(l.d.z+1)*j.val +
      (l.bits+1)*k.val := by unfold loc;ring
  rw [he,pow_add,pow_add]
  ring

theorem net_terms (l : Layout) (p : Point) {b m : ℕ} (h : Tame b m) :
    Terms l p l.d (word l b m) (maxMass l.d b) (val l.d b m p) := by
  refine ⟨Idx l.d,inferInstance,toDim,proposed l.d b m,idx_fits,?_,(word_eq l b m).symm,?_⟩
  · rw [maxMass,← weight_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [proposed,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (h _).le
  rw [val_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [proposed,Int.cast_natCast,Nat.cast_mul,Int.cast_mul,entry]

end SpherePacking7.Control
