module

public import SpherePacking7.XPoly
public import SpherePacking7.FracReal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact integrals of the reference polynomial and its derivative on the last edge. -/

@[expose] public section

namespace SpherePacking7.Exterior

open IntPoly Set MeasureTheory
open scoped Classical


def moment : Coeff → ℕ → Frac
  | [],_ => 0
  | a::p,k => (a:Frac)/((k+1:ℕ):Frac) + moment p (k+2)

theorem moment_eq (p : Coeff) (k : ℕ) :
    (moment p k).real = ∫ t in (0:ℝ)..1, t^k * value p (t^2) := by
  induction p generalizing k with
  | nil => simp [moment,value]
  | cons a p ih =>
    have h : (fun t : ℝ => t^k * value (a::p) (t^2)) =
        fun t => (a:ℝ)*t^k + t^(k+2) * value p (t^2) := by
      funext t
      rw [value,pow_add]
      ring
    rw [h,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,integral_pow,
      moment,Frac.real_add,Frac.real_div,Frac.real_int,Frac.real_nat,ih]
    · simp [div_eq_mul_inv]
    · exact (continuous_const.mul (continuous_id'.pow _)).intervalIntegrable _ _
    · exact ((continuous_id'.pow _).mul ((continuous_value p).comp
        (continuous_id'.pow _))).intervalIntegrable _ _

def integralAt (p : Coeff) (d k : ℕ) :=
  moment (affine 198 100 1 p) k / (d:Frac)

noncomputable def reference (t : ℝ) := 198+100*t^2

theorem integralAt_eq (p : Coeff) (d k : ℕ) :
    (integralAt p d k).real = ∫ t in (0:ℝ)..1, t^k * (value p (reference t) / d) := by
  rw [integralAt,Frac.real_div,Frac.real_nat,moment_eq]
  simp only [value_affine 198 100 1 (by decide),reference,Int.cast_one,one_pow,
    Int.cast_ofNat,div_one,one_mul,← mul_div_assoc,intervalIntegral.integral_div]

def base (p : Poly) := integralAt p.coeff p.den 0
def totalSlope (p : Poly) := integralAt (grad p.coeff) p.den 0
def endSlope (p : Poly) := integralAt (grad p.coeff) p.den 2

theorem base_eq (p : Poly) : (base p).real = ∫ t in (0:ℝ)..1, p.eval (reference t) := by
  simp only [base,integralAt_eq,pow_zero,one_mul,Poly.eval]

theorem totalSlope_eq (p : Poly) :
    (totalSlope p).real = ∫ t in (0:ℝ)..1, p.slope (reference t) := by
  simp only [totalSlope,integralAt_eq,pow_zero,one_mul,Poly.slope]

theorem endSlope_eq (p : Poly) :
    (endSlope p).real = ∫ t in (0:ℝ)..1, t^2 * p.slope (reference t) :=
  integralAt_eq _ _ _

end SpherePacking7.Exterior
