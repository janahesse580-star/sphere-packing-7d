module

public import SpherePacking7.TripleFast
public import SpherePacking7.TripleMinor

/-! An explicit map to real numbers for the executable fraction operations, including checked cancellation of common factors. -/

@[expose] public section

namespace SpherePacking7

open Net

namespace Frac

def simplifyPart (a : Frac) (k : ℕ) : Frac :=
  let z := a.n/(k:ℤ)
  let d := a.d/k
  if h : 0 < d ∧ a.n*d = z*a.d then ⟨z,d,h.1⟩ else a

def trim (a : Frac) := a.simplifyPart (Nat.gcd a.n.natAbs a.d)

noncomputable def real (a : Frac) : ℝ := a.view

variable (a b : Frac)

@[simp] theorem simplify_real (k : ℕ) : (a.simplifyPart k).real = a.real := by
  unfold simplifyPart
  dsimp only
  split
  · next h =>
      unfold real view
      dsimp only
      push_cast
      have h₁ : (0:ℝ) < a.d := by exact_mod_cast a.hd
      have h₂ : (0:ℝ) < (a.d/k:ℕ) := by exact_mod_cast h.1
      rw [div_eq_div_iff h₂.ne' h₁.ne']
      have hh := congrArg (Int.cast (R := ℝ)) h.2.symm
      push_cast at hh
      exact hh
  · rfl

@[simp] theorem real_trim : a.trim.real = a.real := simplify_real a _

@[simp] theorem real_nat (n : ℕ) : real n = n := by simp [real]
@[simp] theorem real_int (n : ℤ) : real n = n := by simp [real]
@[simp] theorem real_add : real (a+b) = a.real + b.real := by simp [real]
@[simp] theorem real_sub : real (a-b) = a.real - b.real := by simp [real]
@[simp] theorem real_mul : real (a*b) = a.real * b.real := by simp [real]
@[simp] theorem real_div : real (a/b) = a.real / b.real := by simp [real]
@[simp] theorem real_inv : real (a⁻¹) = a.real⁻¹ := by simp [real]
@[simp] theorem real_neg : real (-a) = -a.real := by simp [real]
@[simp] theorem real_pow (k : ℕ) : real (a^k) = a.real^k := by simp [real]
theorem le_real : le a b ↔ a.real ≤ b.real := by simp [real]
theorem lt_real : lt a b ↔ a.real < b.real := by simp [real]
@[simp] theorem real_lit0 : real 0 = 0 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit1 : real 1 = 1 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit2 : real 2 = 2 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit3 : real 3 = 3 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit4 : real 4 = 4 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit5 : real 5 = 5 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit6 : real 6 = 6 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit7 : real 7 = 7 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit8 : real 8 = 8 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit9 : real 9 = 9 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit10 : real 10 = 10 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit14 : real 14 = 14 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit15 : real 15 = 15 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit16 : real 16 = 16 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit17 : real 17 = 17 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit18 : real 18 = 18 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit20 : real 20 = 20 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit25 : real 25 = 25 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit50 : real 50 = 50 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit81 : real 81 = 81 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit100 : real 100 = 100 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit105 : real 105 = 105 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit200 : real 200 = 200 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit400 : real 400 = 400 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit500 : real 500 = 500 := by rw [real,view_lit]; norm_num
@[simp] theorem real_lit3141592653589793238 : real 3141592653589793238 = 3141592653589793238 := by rw [real,view_lit]; norm_num

@[simp] theorem real_lo (u : Span) : real (TCheck.Fast.lo u) = u.left := by
  simp [real]

@[simp] theorem real_hi (u : Span) : real (TCheck.Fast.hi u) = u.right := by
  simp [real]

end Frac
end SpherePacking7
