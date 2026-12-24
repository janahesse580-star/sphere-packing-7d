module

public import SpherePacking7.Masks

/-! Parallel midpoints rounded toward plus infinity. Two guard bits separate each field. The last mask removes the low bit shifted in from the next field. -/

@[expose] public section

namespace SpherePacking7.Packed

def Tame (b x : ℕ) := ∀ i, digit (b+2) x i < 2^b
def clip (b l : ℕ) := copies (b+2) l (2^b-1)
def half (b l s x : ℕ) :=
  (((x + (x >>> ((b+2)*s)) + ones (b+2) l) >>> 1) &&& clip b l)

variable {b l s x i : ℕ}

theorem guard (b : ℕ) : 2^(b+2) = (2:ℕ)^b*4 := by rw [pow_add];rfl

theorem digit_clip (b l i : ℕ) :
    digit (b+2) (clip b l) i = if i < l then 2^b-1 else 0 := by
  have hp : 0 < (2:ℕ)^b := by positivity
  exact digit_copies (by omega) (by rw [guard];omega) _ _

theorem mask_tame (b l x : ℕ) : Tame b (x &&& clip b l) := by
  intro i
  rw [digit_and,digit_clip]
  have hp : 0 < (2:ℕ)^b := by positivity
  exact lt_of_le_of_lt Nat.and_le_right (by split <;> omega)

theorem half_tame (b l s x : ℕ) : Tame b (half b l s x) := mask_tame _ _ _

theorem halve_digit (hi : i < l) (hx : digit (b+2) x i < 2^(b+1)) :
    digit (b+2) ((x >>> 1) &&& clip b l) i = digit (b+2) x i / 2 := by
  rw [digit_and,digit_clip,ite_eq_left hi,Nat.and_two_pow_sub_one_eq_mod,
    show digit (b+2) x i /2 = digit (b+2) x i >>> 1 by rw [Nat.shiftRight_eq_div_pow,pow_one]]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : j < b
  · have h₁ : j < b+2 := by omega
    have h₂ : 1+j < b+2 := by omega
    simp only [digit_bit,Nat.testBit_shiftRight,h,h₁,h₂,decide_true,Bool.true_and]
    rw [show 1+((b+2)*i+j) = (b+2)*i+(1+j) by omega]
  · have h' : digit (b+2) x i < 2^(1+j) := lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,Nat.testBit_lt_two_pow h']

theorem half_digit (hx : Tame b x) (hi : i < l) (s : ℕ) :
    digit (b+2) (half b l s x) i =
      (digit (b+2) x i + digit (b+2) x (i+s) + 1) / 2 := by
  have h₁ (j : ℕ) : digit (b+2) x j + digit (b+2) (x >>> ((b+2)*s)) j < 2^(b+2) := by
    rw [digit_right,guard]
    have := hx j
    have := hx (j+s)
    omega
  have h₂ (j : ℕ) : digit (b+2) (x + (x >>> ((b+2)*s))) j +
      digit (b+2) (ones (b+2) l) j < 2^(b+2) := by
    rw [digit_add h₁,digit_right,digit_ones (by omega),guard]
    have := hx j
    have := hx (j+s)
    split <;> omega
  rw [half,halve_digit hi] <;> rw [digit_add h₂,digit_add h₁,digit_right,
    digit_ones (by omega),ite_eq_left hi]
  rw [pow_succ]
  have := hx i
  have := hx (i+s)
  omega

theorem tame_of_mask {l : ℕ} (h : x &&& clip b l = x) : Tame b x := by
  rw [← h]
  exact mask_tame _ _ _

end SpherePacking7.Packed
