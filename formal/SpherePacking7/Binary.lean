module

public import SpherePacking7.Period

/-! The three-dimensional binary simplex code. All finite proofs reduce
in the kernel. Column i is the nonzero three-bit vector i+1. -/

@[expose] public section

namespace SpherePacking7.E7

abbrev Word := Fin 8

def symbol (u : Word) (i : Axis) : ℕ :=
  let v := i.val + 1
  (u.val % 2 * (v % 2) + u.val / 2 % 2 * (v / 2 % 2) +
    u.val / 4 % 2 * (v / 4 % 2)) % 2

theorem symbol_le (u : Word) (i : Axis) : symbol u i ≤ 1 :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem zero_symbol : ∀ i, symbol 0 i = 0 := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem hamming :
    ∀ (u v : Word), u ≠ v → (∑ i : Axis, if symbol u i ≠ symbol v i then 1 else 0 : ℕ) = 4 := by
  decide

/-- Projection on the coordinate columns 001, 010 and 100 is bijective. -/
theorem signature_inj : ∀ u v : Word, symbol u 0 = symbol v 0 →
    symbol u 1 = symbol v 1 → symbol u 3 = symbol v 3 → u = v := by decide

theorem signature_surj : ∀ a b c : Fin 2, ∃ u : Word,
    symbol u 0 = a.val ∧ symbol u 1 = b.val ∧ symbol u 3 = c.val := by decide

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 10000 in
theorem closed_add : ∀ u v : Word, ∃ w : Word, ∀ i : Axis,
    (symbol u i + symbol v i) % 2 = symbol w i := by
  decide

end SpherePacking7.E7
