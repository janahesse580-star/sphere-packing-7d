module

public import SpherePacking7.IntPoly
public import SpherePacking7.Constants
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! One-variable cone certificates. The coefficient list represents a polynomial in 2100 times the excess squared radius. -/

@[expose] public section

namespace SpherePacking7.Exterior

open IntPoly Set MeasureTheory
open scoped Classical


def grad : Coeff → Coeff
  | [] => []
  | _::p => add p (0::grad p)

theorem value_grad (p : Coeff) (x : ℝ) :
    HasDerivAt (value p) (value (grad p) x) x := by
  induction p with
  | nil => simpa [value,grad] using hasDerivAt_const x (0:ℝ)
  | cons a p ih =>
    have h := (hasDerivAt_const x (a:ℝ)).add ((hasDerivAt_id' x).mul ih)
    simp only [grad,value_add,value,Int.cast_zero,zero_add,one_mul] at h ⊢
    exact h

theorem continuous_value (p : Coeff) : Continuous (value p) :=
  continuous_iff_continuousAt.mpr (fun x => (value_grad p x).continuousAt)

structure Poly where
  coeff : Coeff
  den : ℕ

noncomputable def Poly.eval (p : Poly) (z : ℝ) := value p.coeff z / p.den
noncomputable def Poly.slope (p : Poly) (z : ℝ) := value (grad p.coeff) z / p.den

theorem Poly.deriv (p : Poly) (x : ℝ) : HasDerivAt p.eval (p.slope x) x :=
  (value_grad p.coeff x).div_const _

theorem Poly.cont (p : Poly) : Continuous p.eval :=
  (continuous_value _).div_const _

theorem Poly.slope_cont (p : Poly) : Continuous p.slope :=
  (continuous_value _).div_const _

def Poly.lower (p : Poly) (m : ℕ) (k : ℤ) : Poly :=
  let q := grad p.coeff
  ⟨add (scale m p.coeff) (scale 2 (add (scale k q) (0::q))),m*p.den⟩

theorem Poly.lower_eval (p : Poly) {m : ℕ} (hm : 0 < m) (k : ℤ) (z : ℝ) :
    (p.lower m k).eval z = p.eval z + (2/m) * (z+k) * p.slope z := by
  have hh : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [lower,eval,slope,value_add,value_scale,value,Nat.cast_mul]
  push_cast
  by_cases h : (p.den:ℝ) = 0
  · simp [h]
  field_simp
  ring

end SpherePacking7.Exterior
