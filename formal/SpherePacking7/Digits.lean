module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Fixed-width fields in a natural number. All bit, shift and no-carry operations are justified inside the logic. -/

@[expose] public section

namespace SpherePacking7.Packed

def digit (w x i : ℕ) := (x >>> (w*i)) % 2^w

variable {w x y i j : ℕ}

theorem digit_lt (w x i : ℕ) : digit w x i < 2^w := Nat.mod_lt _ (by positivity)

theorem digit_div (w x i : ℕ) : digit w x i = x / (2^w)^i % 2^w := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]

@[simp] theorem digit_zero (w i : ℕ) : digit w 0 i = 0 := by simp [digit_div]
@[simp] theorem digit_first (w x : ℕ) : digit w x 0 = x % 2^w := by simp [digit_div]

theorem digit_bit (w x i j : ℕ) :
    (digit w x i).testBit j = (decide (j < w) && x.testBit (w*i+j)) := by
  rw [digit,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_and (w x y i : ℕ) :
    digit w (x &&& y) i = (digit w x i &&& digit w y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit,Nat.testBit_and]
  by_cases h : j < w <;> simp [h]

theorem digit_or (w x y i : ℕ) :
    digit w (x ||| y) i = (digit w x i ||| digit w y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_bit,Nat.testBit_or]
  by_cases h : j < w <;> simp [h]

theorem digit_right (w x s i : ℕ) :
    digit w (x >>> (w*s)) i = digit w x (i+s) := by
  rw [digit,digit,← Nat.shiftRight_add,add_comm i s,mul_add]

theorem digit_left (w x s i : ℕ) :
    digit w (x <<< (w*s)) (i+s) = digit w x i := by
  rw [digit,digit,add_comm i s,mul_add,Nat.shiftRight_add,Nat.shiftLeft_shiftRight]

theorem digit_left_low {s : ℕ} (h : i < s) (w x : ℕ) :
    digit w (x <<< (w*s)) i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,Nat.testBit_shiftLeft]
  by_cases hj : j < w
  · have hl : w*i+j < w*s := lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    simp [not_le.mpr hl]
  simp [hj]

theorem digit_small (h : x < 2^w) : digit w x 0 = x :=
  by rw [digit_first,Nat.mod_eq_of_lt h]

theorem digit_tail (h : x < 2^w) (hi : 0 < i) : digit w x i = 0 := by
  have h' : x < (2^w)^i := lt_of_lt_of_le h (Nat.le_self_pow hi.ne' _)
  rw [digit_div,Nat.div_eq_of_lt h',Nat.zero_mod]

theorem digit_inner {m : ℕ} (hj : j < m) (w x i : ℕ) :
    digit w (digit (w*m) x i) j = digit w x (m*i+j) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit_bit,digit_bit,digit_bit]
  by_cases hk : k < w
  · have hl : w*j+k < w*m := lt_of_lt_of_le (Nat.add_lt_add_left hk _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
    simp [hl, mul_add, mul_assoc, add_assoc]
  simp [hk]

theorem digit_add (h : ∀ j, digit w x j + digit w y j < 2^w) (i : ℕ) :
    digit w (x+y) i = digit w x i + digit w y i := by
  have hd (n : ℕ) : (x+y)/(2^w)^n = x/(2^w)^n + y/(2^w)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := h n
      simp only [digit_div] at ht
      simp only [pow_succ,← Nat.div_div_eq_div_mul,ih]
      rw [Nat.add_div (by positivity),ite_eq_right ht.not_ge,add_zero]
  have ht := h i
  simp only [digit_div] at ht ⊢
  rw [hd,Nat.add_mod,Nat.mod_eq_of_lt ht]

theorem digit_mul (h : ∀ j, digit w x j * y < 2^w) (i : ℕ) :
    digit w (x*y) i = digit w x i * y := by
  induction y generalizing i with
  | zero => simp
  | succ y ih =>
    have hl (j : ℕ) : digit w x j * y < 2^w :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_succ _)) (h j)
    rw [Nat.mul_succ,Nat.mul_succ,digit_add,ih hl]
    intro j
    rw [ih hl,← Nat.mul_succ]
    exact h j

end SpherePacking7.Packed
