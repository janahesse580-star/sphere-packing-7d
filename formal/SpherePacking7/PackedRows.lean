module

public import SpherePacking7.Midpoints

/-! Selection and placement of one plane at a time. The index formula also handles a shift crossing into a preceding block of rows. -/

@[expose] public section

namespace SpherePacking7.Packed

variable {w b x y s n r p i j k : ℕ}

theorem Tame.and_right (h : Tame b x) (y : ℕ) : Tame b (x &&& y) := by
  intro i
  rw [digit_and]
  exact lt_of_le_of_lt Nat.and_le_left (h i)

theorem Tame.or (h : Tame b x) (g : Tame b y) : Tame b (x ||| y) := by
  intro i
  rw [digit_or]
  by_contra! ht
  obtain ⟨k,hk,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow ht
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  simp [Nat.testBit_or,Nat.testBit_lt_two_pow ((h i).trans_le hp),
    Nat.testBit_lt_two_pow ((g i).trans_le hp)] at hb

theorem Tame.left (h : Tame b x) (k : ℕ) : Tame b (x <<< ((b+2)*k)) := by
  intro i
  by_cases hi : i < k
  · rw [digit_left_low hi]
    positivity
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  rw [add_comm k j,digit_left]
  exact h j

theorem digit_head (hw : 0 < w) (hj : j < s) (hi : i ≤ n) (hp : p < r) :
    digit w (x &&& start w s n r) (index s n p j i) =
      if i = 0 then digit w x (index s n p j i) else 0 := by
  rw [digit_and,digit_start hw hj hi hp]
  split
  · exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (digit_lt _ _ _))
  simp

theorem digit_move (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n)
    (h : ∀ p' < r, ∀ m ≤ n, m ≠ 0 → digit w x (index s n p' j m) = 0) :
    digit w (x <<< (w*(s*k))) (index s n p j i) =
      if i = k then digit w x (index s n p j 0) else 0 := by
  rcases le_or_gt k i with hki|hik
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hki
    rw [show index s n p j (k+m) = index s n p j m + s*k by unfold index;ring,digit_left]
    by_cases hz : m = 0
    · simp [hz]
    rw [h p hp m (by omega) hz,ite_eq_right (by omega)]
  rw [ite_eq_right (by omega)]
  cases p with
  | zero =>
    apply digit_left_low
    simp only [index,mul_zero,zero_add]
    have h' : s*(i+1) ≤ s*k := Nat.mul_le_mul_left s hik
    rw [Nat.mul_succ] at h'
    omega
  | succ p =>
    let m := n+1+i-k
    have hm : m+k = n+1+i := Nat.sub_add_cancel (by omega)
    have hx : index s n (p+1) j i = index s n p j m + s*k := by
      unfold index
      nlinarith only [congrArg (fun t : ℕ => s*t) hm]
    rw [hx,digit_left]
    exact h p (by omega) m (by omega) (by omega)

def place (w s n r k x : ℕ) := (x &&& start w s n r) <<< (w*(s*k))
def pick (w s n r k x : ℕ) := x &&& (start w s n r <<< (w*(s*k)))

theorem digit_place (hw : 0 < w) (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n)
    (x : ℕ) : digit w (place w s n r k x) (index s n p j i) =
      if i = k then digit w x (index s n p j 0) else 0 := by
  rw [place,digit_move hj hi hp hk]
  · rw [digit_head hw hj (Nat.zero_le n) hp,ite_eq_left rfl]
  intro q hq m hm hz
  rw [digit_head hw hj hm hq,ite_eq_right hz]

theorem digit_pick (hw : 0 < w) (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n)
    (x : ℕ) : digit w (pick w s n r k x) (index s n p j i) =
      if i = k then digit w x (index s n p j i) else 0 := by
  rw [pick,digit_and,digit_move hj hi hp hk]
  · rw [digit_start hw hj (Nat.zero_le n) hp,ite_eq_left rfl]
    split
    · exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt (digit_lt _ _ _))
    simp
  intro q hq m hm hz
  rw [digit_start hw hj hm hq,ite_eq_right hz]

end SpherePacking7.Packed
