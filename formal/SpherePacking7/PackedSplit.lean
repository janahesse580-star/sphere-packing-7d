module

public import SpherePacking7.PackedRows

/-! Full de Casteljau tables. One plane from each stage is placed in the left child and the opposite plane in the right child. -/

@[expose] public section

namespace SpherePacking7.Packed

def lanes (s n r : ℕ) := s*(n+1)*r

def rounds (b s n r : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x => rounds b s n r k (half b (lanes s n r) s x)

def chop (b s n r : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,x => (place (b+2) s n r n x, pick (b+2) s n r 0 x)
  | k+1,x =>
    let p := chop b s n r k (half b (lanes s n r) s x)
    (place (b+2) s n r (n-(k+1)) x ||| p.1, pick (b+2) s n r (k+1) x ||| p.2)

def split (b s n r x : ℕ) := chop b s n r n x

variable {b s n r p i j k x : ℕ}

theorem chop_tame (hx : Tame b x) (s n r k : ℕ) :
    Tame b (chop b s n r k x).1 ∧ Tame b (chop b s n r k x).2 := by
  induction k generalizing x with
  | zero => exact ⟨(hx.and_right _).left _,hx.and_right _⟩
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := ih (half_tame b (lanes s n r) s x)
    exact ⟨((hx.and_right _).left _).or h₁,(hx.and_right _).or h₂⟩

theorem chop_left (b : ℕ) (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n) (x : ℕ) :
    digit (b+2) (chop b s n r k x).1 (index s n p j i) =
      if n-k ≤ i then digit (b+2) (rounds b s n r (i-(n-k)) x) (index s n p j 0)
      else 0 := by
  induction k generalizing x with
  | zero =>
    simp only [chop,digit_place (show 0 < b+2 by omega) hj hi hp (le_refl n),Nat.sub_zero]
    by_cases h : i = n
    · simp [h,rounds]
    simp [h,show ¬n ≤ i by omega]
  | succ k ih =>
    rw [chop]
    dsimp only
    rw [digit_or,digit_place (show 0 < b+2 by omega) hj hi hp (Nat.sub_le _ _),ih (by omega)]
    rcases lt_trichotomy i (n-(k+1)) with h|h|h
    · simp [h.ne,h.not_ge,show ¬n-k ≤ i by omega]
    · simp [h,show ¬n-k ≤ n-(k+1) by omega,rounds]
    · rw [ite_eq_right h.ne',ite_eq_left (by omega),ite_eq_left h.le,
        show i-(n-(k+1)) = i-(n-k)+1 by omega,rounds,Nat.zero_or]

theorem chop_right (b : ℕ) (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n) (x : ℕ) :
    digit (b+2) (chop b s n r k x).2 (index s n p j i) =
      if i ≤ k then digit (b+2) (rounds b s n r (k-i) x) (index s n p j i)
      else 0 := by
  induction k generalizing x with
  | zero =>
    simp [chop,digit_pick (show 0 < b+2 by omega) hj hi hp (Nat.zero_le n),rounds]
  | succ k ih =>
    rw [chop]
    dsimp only
    rw [digit_or,digit_pick (show 0 < b+2 by omega) hj hi hp hk,ih (by omega)]
    rcases lt_trichotomy i (k+1) with h|h|h
    · rw [ite_eq_right h.ne,ite_eq_left (by omega),ite_eq_left h.le,
        show k+1-i = k-i+1 by omega,rounds,Nat.zero_or]
    · simp [h,rounds]
    · simp [h.ne',h.not_ge,show ¬i ≤ k by omega]

theorem left_field (b : ℕ) (hj : j < s) (hi : i ≤ n) (hp : p < r) (x : ℕ) :
    digit (b+2) (split b s n r x).1 (index s n p j i) =
      digit (b+2) (rounds b s n r i x) (index s n p j 0) := by
  simp [split,chop_left b hj hi hp (le_refl n)]

theorem right_field (b : ℕ) (hj : j < s) (hi : i ≤ n) (hp : p < r) (x : ℕ) :
    digit (b+2) (split b s n r x).2 (index s n p j i) =
      digit (b+2) (rounds b s n r (n-i) x) (index s n p j i) := by
  simp [split,chop_right b hj hi hp (le_refl n),hi]

end SpherePacking7.Packed
