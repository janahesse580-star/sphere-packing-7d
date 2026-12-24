module

public import SpherePacking7.Box

/-! Rational computations with an unreduced positive denominator. Fields are evaluated only by the kernel. Every primitive operation has a map to the ordinary rational numbers. -/

@[expose] public section

namespace SpherePacking7

open Net

structure Frac where
  n : ℤ
  d : ℕ
  hd : 0 < d

namespace Frac

def ofInt (n : ℤ) : Frac := ⟨n,1,by decide⟩
instance : NatCast Frac := ⟨fun n => ofInt n⟩
instance : IntCast Frac := ⟨ofInt⟩
instance (n : ℕ) : OfNat Frac n := ⟨ofInt n⟩
instance : Neg Frac := ⟨fun a => ⟨-a.n,a.d,a.hd⟩⟩
instance : Add Frac := ⟨fun a b =>
  if a.d = b.d then ⟨a.n+b.n,a.d,a.hd⟩
  else ⟨a.n*b.d + b.n*a.d,a.d*b.d,Nat.mul_pos a.hd b.hd⟩⟩
instance : Sub Frac := ⟨fun a b => a + -b⟩
instance : Mul Frac := ⟨fun a b => ⟨a.n*b.n,a.d*b.d,Nat.mul_pos a.hd b.hd⟩⟩
instance : Pow Frac ℕ := ⟨fun a k => ⟨a.n^k,a.d^k,Nat.pow_pos a.hd⟩⟩
instance : Inv Frac := ⟨fun a =>
  if h : 0 < a.n.natAbs then ⟨a.n.sign*a.d,a.n.natAbs,h⟩ else 0⟩
instance : Div Frac := ⟨fun a b => a*b⁻¹⟩

def le (a b : Frac) := decide (a.n*b.d ≤ b.n*a.d)
def lt (a b : Frac) := !(le b a)

instance : Min Frac := ⟨fun a b => if le a b then a else b⟩
instance : Max Frac := ⟨fun a b => if le a b then b else a⟩
def absolute (a : Frac) := max a (-a)

def view (a : Frac) : ℚ := a.n / a.d

variable (a b : Frac)

@[simp] theorem view_nat (n : ℕ) : view n = n := by
  change (n:ℤ) / (1:ℕ) = (n:ℚ)
  simp

@[simp] theorem view_int (n : ℤ) : view n = n := by
  change (n:ℚ) / (1:ℕ) = n
  simp

@[simp] theorem view_lit (n : ℕ) : view (OfNat.ofNat n) = (n:ℚ) := view_nat n

@[simp] theorem view_neg : view (-a) = -view a := by
  change ((-a.n:ℤ):ℚ)/a.d = -((a.n:ℚ)/a.d)
  push_cast
  rw [neg_div]

@[simp] theorem view_add : view (a+b) = view a + view b := by
  change view (if a.d = b.d then ⟨a.n+b.n,a.d,a.hd⟩
    else ⟨a.n*b.d+b.n*a.d,a.d*b.d,Nat.mul_pos a.hd b.hd⟩) = _
  split
  · next h =>
      simp only [view,h,Int.cast_add,add_div]
  · simp only [view,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    have ha : (a.d:ℚ) ≠ 0 := by exact_mod_cast a.hd.ne'
    have hb : (b.d:ℚ) ≠ 0 := by exact_mod_cast b.hd.ne'
    field_simp

@[simp] theorem view_sub : view (a-b) = view a - view b := by
  rw [sub_eq_add_neg (view a)]
  exact (view_add a (-b)).trans (congrArg (view a + ·) (view_neg b))

@[simp] theorem view_mul : view (a*b) = view a * view b := by
  change ((a.n*b.n:ℤ):ℚ)/((a.d*b.d:ℕ):ℚ) = _
  simp only [view,Int.cast_mul,Nat.cast_mul,div_mul_div_comm]

@[simp] theorem view_pow (k : ℕ) : view (a^k) = view a ^ k := by
  change ((a.n^k:ℤ):ℚ)/((a.d^k:ℕ):ℚ) = _
  simp only [view,Int.cast_pow,Nat.cast_pow,div_pow]

@[simp] theorem view_inv : view (a⁻¹) = (view a)⁻¹ := by
  change view (if h : 0 < a.n.natAbs then ⟨a.n.sign*a.d,a.n.natAbs,h⟩ else 0) = _
  split
  · next h =>
      have ha : a.n ≠ 0 := by omega
      have hh : (a.n:ℚ) ≠ 0 := by exact_mod_cast ha
      have hb : (a.n.natAbs:ℚ) ≠ 0 := by exact_mod_cast h.ne'
      have hs : (a.n.sign:ℚ) * a.n = a.n.natAbs := by
        have hi : a.n.sign * a.n = (a.n.natAbs:ℤ) := by
          rw [Int.sign_mul_self]
        rw [← Int.cast_mul,hi,Int.cast_natCast]
      simp only [view,Int.cast_mul,Int.cast_natCast,inv_div]
      field_simp
      rw [mul_comm (a.n.sign:ℚ),mul_assoc,hs]
  · next h =>
      have hz : a.n = 0 := by omega
      rw [view_lit,view,hz]; norm_num

@[simp] theorem view_div : view (a/b) = view a / view b := by
  change view (a*b⁻¹) = _
  rw [view_mul,view_inv,div_eq_mul_inv]

@[simp] theorem le_iff : le a b ↔ view a ≤ view b := by
  have ha : (0:ℚ) < a.d := by exact_mod_cast a.hd
  have hb : (0:ℚ) < b.d := by exact_mod_cast b.hd
  rw [le,decide_eq_true_eq,view,view,div_le_div_iff₀ ha hb]
  exact_mod_cast Iff.rfl

@[simp] theorem lt_iff : lt a b ↔ view a < view b := by
  simp only [lt,Bool.not_eq_true',← Bool.not_eq_true,le_iff,not_le]

@[simp] theorem view_min : view (min a b) = min (view a) (view b) := by
  change view (if le a b then a else b) = _
  simp only [le_iff,apply_ite view,min_def]

@[simp] theorem view_max : view (max a b) = max (view a) (view b) := by
  change view (if le a b then b else a) = _
  simp only [le_iff,apply_ite view,max_def]

@[simp] theorem view_abs : view (absolute a) = |view a| := by
  change view (max a (-a)) = _
  rw [view_max,view_neg,abs_eq_max_neg]

end Frac
end SpherePacking7
