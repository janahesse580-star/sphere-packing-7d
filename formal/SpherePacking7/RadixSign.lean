module

public import SpherePacking7.ControlTerms

/-! A balanced expansion at a power of two. Nonnegative low fields with no sign bit certify the sign of every coefficient, provided its absolute magnitude is smaller than half the radix. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

def clean (b n : ℕ) (v : ℤ) : Bool :=
  decide (0 ≤ v) && ((v.toNat &&& copies (b+1) n (2^b)) == 0)

variable {b n : ℕ} {v : ℤ}

theorem clean_digits (h : clean b n v) :
    0 ≤ v ∧ ∀ i < n, digit (b+1) v.toNat i < 2^b := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  intro i hi
  have he := congrArg (fun x => digit (b+1) x i) h.2
  have hp : 2^b < (2:ℕ)^(b+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^b := by positivity
    omega
  rw [digit_and,digit_copies (by omega) hp,ite_eq_left hi,digit_zero] at he
  by_contra! hf
  have hb := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hf (digit_lt _ _ _)
  have hh := congrArg (fun x : ℕ => x.testBit b) he
  simp [Nat.testBit_and,hb,Nat.testBit_two_pow_self] at hh

theorem balanced {a c M x y : ℤ} (hm : 0 < M) (ha : -M < a ∧ a < M)
    (hc : 0 ≤ c ∧ c < M) (he : a + 2*M*x = c + 2*M*y) : a = c ∧ x = y := by
  have hx : x = y := by
    rcases lt_trichotomy x y with h|h|h
    · linarith [mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) hm.le]
    · exact h
    · linarith [mul_le_mul_of_nonneg_left (show y+1 ≤ x by omega) hm.le]
  exact ⟨by rw [hx] at he;linarith,hx⟩

def encode (b n : ℕ) (a : ℕ → ℤ) :=
  ∑ i ∈ Finset.range n, a i * (2:ℤ)^((b+1)*i)

theorem encode_succ (b n : ℕ) (a : ℕ → ℤ) :
    encode b (n+1) a = a 0 + 2*2^b*encode b n (fun i => a (i+1)) := by
  rw [encode,Finset.sum_range_succ',encode,Finset.mul_sum,add_comm]
  simp only [mul_zero,pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_succ,pow_add,pow_succ 2 b]
  ring

theorem encode_nonneg (a : ℕ → ℤ) (x : ℕ)
    (he : encode b n a = (x:ℤ)) (hm : ∀ i < n, -(2:ℤ)^b < a i ∧ a i < 2^b)
    (hd : ∀ i < n, digit (b+1) x i < 2^b) : ∀ i < n, 0 ≤ a i := by
  induction n generalizing x a with
  | zero => simp
  | succ n ih =>
    rw [encode_succ] at he
    have hv : (x:ℤ) = digit (b+1) x 0 + 2*(2:ℤ)^b * ↑(x >>> ((b+1)*1)) := by
      rw [digit_first,Nat.shiftRight_eq_div_pow,mul_one]
      have hx := congrArg (fun z : ℕ => (z:ℤ)) (Nat.mod_add_div x (2^(b+1)))
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
      rw [pow_succ' (2:ℤ) b] at hx
      exact hx.symm
    have hc : 0 ≤ (digit (b+1) x 0 : ℤ) ∧ (digit (b+1) x 0 : ℤ) < 2^b :=
      ⟨by positivity,by exact_mod_cast hd 0 (by omega)⟩
    have ht := balanced (by positivity) (hm 0 (by omega)) hc (he.trans hv)
    rintro (_|i) hi
    · rw [ht.1];positivity
    exact ih _ _ ht.2 (fun j hj => hm (j+1) (by omega))
      (fun j hj => by rw [digit_right];exact hd (j+1) (by omega)) _ (by omega)

theorem clean_nonneg {a : ℕ → ℤ} (h : clean b n v) (he : encode b n a = v)
    (hm : ∀ i < n, -(2:ℤ)^b < a i ∧ a i < 2^b) : ∀ i < n, 0 ≤ a i := by
  obtain ⟨hv,hd⟩ := clean_digits h
  exact encode_nonneg a v.toNat (he.trans (Int.toNat_of_nonneg hv).symm) hm hd

end SpherePacking7.Control
