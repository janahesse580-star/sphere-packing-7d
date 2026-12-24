module

public import SpherePacking7.Strips
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact univariate arithmetic, finite contractions and composition with a squared variable. -/

@[expose] public section

namespace SpherePacking7.IntPoly

def mul (p q : Coeff) : Coeff :=
  match p with
  | [] => []
  | a::z => add (scale a q) (0::mul z q)

def sum : (m : ℕ) → (Fin m → Coeff) → Coeff
  | 0, _ => []
  | m+1, f => add (f 0) (sum m fun i => f i.succ)

def scalarSum : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | m+1, f => f 0 + scalarSum m fun i => f i.succ

def subSq (a b : ℤ) : Coeff → Coeff
  | [] => []
  | c::p => (c*b^(p.length+1))::0::scale a (subSq a b p)

theorem value_mul (p q : Coeff) (x : ℝ) :
    value (mul p q) x = value p x * value q x := by
  induction p with
  | nil => simp [mul,value]
  | cons c p ih =>
    rw [mul,value_add,value_scale,value,value,ih]
    push_cast
    ring

theorem value_sum (m : ℕ) (f : Fin m → Coeff) (x : ℝ) :
    value (sum m f) x = ∑ i, value (f i) x := by
  induction m with
  | zero => simp [sum,value]
  | succ m ih => rw [sum,value_add,ih,Fin.sum_univ_succ]

theorem scalarSum_cast (m : ℕ) (f : Fin m → ℤ) :
    (scalarSum m f : ℝ) = ∑ i, (f i:ℝ) := by
  induction m with
  | zero => simp [scalarSum]
  | succ m ih => rw [scalarSum,Int.cast_add,ih,Fin.sum_univ_succ]

theorem value_subSq (a b : ℤ) (hb : 0 < b) (p : Coeff) (x : ℝ) :
    value (subSq a b p) x =
      (b:ℝ)^p.length * value p ((a:ℝ)/b * x^2) := by
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  induction p with
  | nil => simp [subSq,value]
  | cons c p ih =>
    simp only [subSq,value,value_scale,ih,List.length_cons]
    push_cast
    rw [pow_succ]
    field_simp
    ring

end SpherePacking7.IntPoly
