module

public import SpherePacking7.NetSplit

/-! Lane-wise order and bounds. No comparisons between large packed integers are used as substitutes for simultaneous coefficient inequalities. -/

@[expose] public section

namespace SpherePacking7.Packed

variable {w b l x y i c : ℕ}

def fits (b l x : ℕ) : Bool := (x &&& clip b l) == x
def leFields (b l x y : ℕ) : Bool :=
  ((x + (clip b l ^^^ y)) &&& copies (b+2) l (2^b)) == 0

theorem fits_sound (h : fits b l x) : Tame b x := tame_of_mask (eq_of_beq h)

theorem digit_xor (w x y i : ℕ) :
    digit w (x ^^^ y) i = (digit w x i ^^^ digit w y i) := by
  simp only [digit,Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem complement (hy : y < 2^b) : ((2^b-1) ^^^ y) = 2^b - (y+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ hy]
  by_cases h : i < b
  · simp [h]
  have hh : y < 2^i := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  simp [h,Nat.testBit_lt_two_pow hh]

theorem clip_tame (b l : ℕ) : Tame b (clip b l) := by
  intro i
  rw [digit_clip]
  have : 0 < (2:ℕ)^b := by positivity
  split <;> omega

theorem copies_tame (b l : ℕ) (hc : c < 2^b) : Tame b (copies (b+2) l c) := by
  intro i
  rw [digit_copies (by omega) (hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  split <;> omega

theorem leFields_sound (hx : Tame b x) (hy : Tame b y) (h : leFields b l x y)
    (hi : i < l) : digit (b+2) x i ≤ digit (b+2) y i := by
  have hg : Tame b (clip b l ^^^ y) := by
    intro j
    rw [digit_xor]
    exact Nat.xor_lt_two_pow (clip_tame b l j) (hy j)
  have ha (j : ℕ) : digit (b+2) x j + digit (b+2) (clip b l ^^^ y) j < 2^(b+2) := by
    rw [guard]
    have := hx j
    have := hg j
    omega
  have he := congrArg (fun z => digit (b+2) z i) (eq_of_beq h)
  change digit (b+2) ((x+(clip b l ^^^ y)) &&& copies (b+2) l (2^b)) i =
    digit (b+2) 0 i at he
  have hw : 2^b < (2:ℕ)^(b+2) := by
    rw [guard]
    have : 0 < (2:ℕ)^b := by positivity
    omega
  rw [digit_and,digit_zero,digit_add ha,digit_copies (by omega) hw,
    digit_xor,digit_clip,ite_eq_left hi,ite_eq_left hi,complement (hy i)] at he
  by_contra! ht
  have h₁ := hx i
  have h₂ := hy i
  have hb : (digit (b+2) x i + (2^b-(digit (b+2) y i+1))).testBit b = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by rw [pow_succ]; omega)
  have hb' := congrArg (fun z : ℕ => z.testBit b) he
  simp [Nat.testBit_and,hb,Nat.testBit_two_pow_self] at hb'

def below (b l x c : ℕ) : Bool :=
  decide (c < 2^b) && leFields b l x (copies (b+2) l c)

theorem below_sound (hx : Tame b x) (h : below b l x c) (hi : i < l) :
    digit (b+2) x i ≤ c := by
  rw [below,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := leFields_sound hx (copies_tame b l h.1) h.2 hi
  rwa [digit_copies (by omega) (h.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    ite_eq_left hi] at hh

end SpherePacking7.Packed

namespace SpherePacking7.Net
open Packed

theorem val_le {b m c : ℕ} {p : Point} {d : Dim} (hp : Inside p) (hm : Tame b m)
    (h : below b (size d) m c) : val d b m p ≤ c := by
  rw [val,← tensor_const d p (c:ℝ)]
  refine tensor_mono hp fun i hi j hj k hk => ?_
  unfold entry
  exact_mod_cast below_sound hm h (loc_lt hi hj hk)

end SpherePacking7.Net
