module

public import SpherePacking7.Digits

/-! Repeated fields and regularly spaced masks, computed by exact geometric division. -/

@[expose] public section

namespace SpherePacking7.Packed

variable {w n r x i s : ℕ}

def ones (w n : ℕ) := ((1 <<< (w*n))-1) / ((1 <<< w)-1)
def copies (w n x : ℕ) := ones w n * x

private def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+b*geom b k

private theorem geom_eq {b : ℕ} (hb : 1 < b) (k : ℕ) :
    (b-1)*geom b k + 1 = b^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,pow_succ,← ih]
    have h : b-1+1=b := Nat.sub_add_cancel hb.le
    nlinarith only [congrArg (fun c : ℕ => c) h]

private theorem ones_eq (hw : 0 < w) (n : ℕ) : ones w n = geom (2^w) n := by
  have hp : 1 < (2:ℕ)^w := Nat.one_lt_pow (by omega) (by decide)
  unfold ones
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [← geom_eq hp, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem copies_succ (hw : 0 < w) (n x : ℕ) :
    copies w (n+1) x = x + 2^w*copies w n x := by
  simp only [copies,ones_eq hw,geom]
  ring

theorem digit_copies (hw : 0 < w) (hx : x < 2^w) (n i : ℕ) :
    digit w (copies w n x) i = if i < n then x else 0 := by
  induction n generalizing i with
  | zero => simp [copies,ones_eq hw,geom]
  | succ n ih =>
    rw [copies_succ hw]
    cases i with
    | zero =>
      rw [digit_first,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
      simp
    | succ i =>
      rw [digit_div,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,
        ← digit_div,ih]
      simp

theorem digit_ones (hw : 0 < w) (n i : ℕ) :
    digit w (ones w n) i = if i < n then 1 else 0 := by
  simpa [copies] using digit_copies hw
    (Nat.one_lt_pow (by omega) (by decide) : 1 < (2:ℕ)^w) n i

theorem digit_mask (w s i : ℕ) :
    digit w (2^(w*s)-1) i = if i < s then 2^w-1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit,Nat.testBit_two_pow_sub_one]
  by_cases h : i < s
  · rw [ite_eq_left h,Nat.testBit_two_pow_sub_one]
    by_cases hj : j < w
    · have he : w*i+j < w*s := lt_of_lt_of_le (Nat.add_lt_add_left hj _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
      simp [he]
    simp [hj]
  have he := Nat.mul_le_mul_left w (le_of_not_gt h)
  have h' : ¬ w*i+j < w*s := by omega
  simp [h,h']

def start (w s n r : ℕ) :=
  copies (w*(s*(n+1))) r ((1 <<< (w*s))-1)

def index (s n p j i : ℕ) := s*(n+1)*p + (j+s*i)

theorem index_lt {p j : ℕ} (hj : j < s) (hi : i ≤ n) (hp : p < r) :
    index s n p j i < s*(n+1)*r := by
  have h : j+s*i < s*(n+1) := by nlinarith [Nat.mul_le_mul_left s hi]
  unfold index
  refine lt_of_lt_of_le (Nat.add_lt_add_left h _) ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hp

theorem digit_start {p j : ℕ} (hw : 0 < w) (hj : j < s) (hi : i ≤ n) (hp : p < r) :
    digit w (start w s n r) (index s n p j i) = if i = 0 then 2^w-1 else 0 := by
  have hs : 0 < s := by omega
  have hj' : j+s*i < s*(n+1) := by nlinarith [Nat.mul_le_mul_left s hi]
  have ha : 2^(w*s)-1 < (2:ℕ)^(w*(s*(n+1))) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show w*s ≤ w*(s*(n+1)) by rw [← mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega))
    have : 0 < (2:ℕ)^(w*s) := by positivity
    omega
  rw [index,← digit_inner hj',start,Nat.shiftLeft_eq,one_mul,
    digit_copies (by positivity) ha,ite_eq_left hp,digit_mask]
  by_cases h : i = 0
  · simp [h,hj]
  have h' : s ≤ j+s*i := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < i)) (Nat.le_add_left _ _)
  simp [h,not_lt.mpr h']

end SpherePacking7.Packed
