module

public import SpherePacking7.GridLine

/-! Parallel affine grid generation. Each plane is constructed with an exact repeated digit and masked into its tensor positions. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

def paint (b s n r : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  pick (b+2) s n r k (copies (b+2) (s*(n+1)*r) (f k))

def stripe (b s n r : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => paint b s n r f 0
  | k+1 => stripe b s n r f k ||| paint b s n r f (k+1)

variable {b s n r k p j i : ℕ} {f : ℕ → ℕ}

theorem stripe_digit (hf : ∀ m ≤ n, f m < 2^b)
    (hj : j < s) (hi : i ≤ n) (hp : p < r) (hk : k ≤ n) :
    digit (b+2) (stripe b s n r f k) (index s n p j i) =
      if i ≤ k then f i else 0 := by
  have he (m : ℕ) (hm : m ≤ n) :
      digit (b+2) (paint b s n r f m) (index s n p j i) = if i = m then f i else 0 := by
    rw [paint,digit_pick (by omega) hj hi hp hm,
      digit_copies (by omega) ((hf m hm).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      ite_eq_left (index_lt hj hi hp)]
    split <;> simp_all
  induction k with
  | zero => rw [stripe,he _ hk];simp
  | succ k ih =>
    rw [stripe,digit_or,he _ hk,ih (by omega)]
    split_ifs <;> first | omega | simp

def ramp (b s n r : ℕ) (f : ℕ → ℕ) := stripe b s n r f n

theorem ramp_digit (hf : ∀ m ≤ n, f m < 2^b)
    (hj : j < s) (hi : i ≤ n) (hp : p < r) :
    digit (b+2) (ramp b s n r f) (index s n p j i) = f i := by
  rw [ramp,stripe_digit hf hj hi hp le_rfl,ite_eq_left hi]

def rampX (d : Dim) (b a : ℕ) :=
  ramp b ((d.y+1)*(d.z+1)) d.x 1 (fun i => a*(d.x-i))
def rampY (d : Dim) (b a : ℕ) :=
  ramp b (d.z+1) d.y (d.x+1) (fun j => a*(d.y-j))
def rampZ (d : Dim) (b a : ℕ) :=
  ramp b 1 d.z ((d.x+1)*(d.y+1)) (fun k => a*k)

variable {d : Dim} {a : ℕ}

theorem rampX_digit (ha : a*d.x < 2^b) (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    digit (b+2) (rampX d b a) (loc d i j k) = a*(d.x-i) := by
  have h : (d.z+1)*j+k < (d.y+1)*(d.z+1) := by nlinarith [Nat.mul_le_mul_left (d.z+1) hj]
  rw [show loc d i j k = index ((d.y+1)*(d.z+1)) d.x 0 ((d.z+1)*j+k) i by
    unfold loc index; ring]
  exact ramp_digit (f:=fun q => a*(d.x-q))
    (fun q _ => lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.sub_le _ q)) ha) h hi (by decide)

theorem rampY_digit (ha : a*d.y < 2^b) (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    digit (b+2) (rampY d b a) (loc d i j k) = a*(d.y-j) := by
  rw [show loc d i j k = index (d.z+1) d.y i k j by unfold loc index; ring]
  exact ramp_digit (f:=fun q => a*(d.y-q))
    (fun q _ => lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.sub_le _ q)) ha)
    (Nat.lt_succ_of_le hk) hj (Nat.lt_succ_of_le hi)

theorem rampZ_digit (ha : a*d.z < 2^b) (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    digit (b+2) (rampZ d b a) (loc d i j k) = a*k := by
  have h : (d.y+1)*i+j < (d.x+1)*(d.y+1) := by nlinarith [Nat.mul_le_mul_left (d.y+1) hi]
  rw [show loc d i j k = index 1 d.z ((d.y+1)*i+j) 0 k by unfold loc index; ring]
  exact ramp_digit (f:=fun q => a*q)
    (fun q hq => lt_of_le_of_lt (Nat.mul_le_mul_left a hq) ha) (by decide) hk h

end SpherePacking7.Net
