module

public import SpherePacking7.RootCheck
public import SpherePacking7.LocalEnergy

/-! Computing finite harmonic sums, integral matrix forms and rows in homogeneous coordinates. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical

variable {l : Layout} {p : Point} {n : ℕ}

def addAll (l : Layout) : (n : ℕ) → (Fin n → Node) → Node
  | 0, _ => whole 0
  | n+1, f => Node.add l (f 0) (addAll l n fun i => f i.succ)

theorem constant_zero (l : Layout) (p : Point) : Agree l p (whole 0) 0 := by
  simpa only [Int.cast_zero] using whole_ok l p 0

theorem constant_one (l : Layout) (p : Point) : Agree l p (whole 1) 1 := by
  simpa only [Int.cast_one] using whole_ok l p 1

theorem addAll_ok {f : Fin n → Node} {v : Vec n} (h : ∀ i, Agree l p (f i) (v i)) :
    Agree l p (addAll l n f) (∑ i, v i) := by
  induction n with
  | zero => simpa only [addAll,Finset.univ_eq_empty,Finset.sum_empty] using constant_zero l p
  | succ n ih =>
    rw [Fin.sum_univ_succ, addAll]
    exact (h 0).add (ih (f:=fun i => f i.succ) (v:=fun i => v i.succ) fun i => h i.succ)

def matrix (l : Layout) (D : ZMat n) (f g : Fin n → Node) : Node :=
  (addAll l n fun i => (f i).mul (addAll l n fun j => (g j).smul (D i j))).divide (10^17)

theorem matrix_ok (D : ZMat n) {f g : Fin n → Node} {v w : Vec n}
    (hf : ∀ i, Agree l p (f i) (v i)) (hg : ∀ j, Agree l p (g j) (w j)) :
    Agree l p (matrix l D f g) (bil D v w) := by
  unfold matrix bil scale form
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=10), ← Nat.cast_pow]
  apply Agree.divide _ (by decide)
  apply addAll_ok
  intro i
  have h := (hf i).mul (addAll_ok (v:=fun j => (D i j:ℝ) * w j) fun j => (hg j).smul (D i j))
  rw [Finset.mul_sum] at h
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

def firstRow (l : Layout) (D : ZMat (n+1)) (f : Fin n → Node) : Node :=
  (addAll l n fun j => (f j).smul (D 0 j.succ)).divide (10^17)

theorem firstRow_ok (D : ZMat (n+1)) {f : Fin n → Node} {v : Vec n}
    (hf : ∀ i, Agree l p (f i) (v i)) :
    Agree l p (firstRow l D f) (linear D v) := by
  unfold firstRow linear scale row
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=10), ← Nat.cast_pow]
  apply Agree.divide _ (by decide)
  exact addAll_ok fun j => (hf j).smul (D 0 j.succ)

end SpherePacking7.Control
