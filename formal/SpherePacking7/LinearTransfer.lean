module

public import SpherePacking7.Potential
public import SpherePacking7.GaussianLift

/-! Linearity of the finite Laguerre expansion, with integrability for each term. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {r : Y → ℝ} {w : Y → ℂ} {b : ℝ}

def radialTerm (r : Y → ℝ) (w : Y → ℂ) (q : Bool) (b : ℝ) (y : Y) :=
  (kernelRad q (b*r y):ℂ)*w y

def radialInt (μ : Measure Y) (r : Y → ℝ) (w : Y → ℂ) (q : Bool) (b : ℝ) :=
  ∫ y, radialTerm r w q b y ∂μ

omit [MeasurableSpace Y] in
theorem radialTerm_sum (r : Y → ℝ) (w : Y → ℂ) (q : Bool) (b : ℝ) :
    radialTerm r w q b =
      fun y => ∑ j ∈ Finset.range 24, (coeff q j:ℂ) * integrand r w j b y := by
  funext y
  rw [radialTerm,kernel_sum,Complex.ofReal_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_mul,mul_assoc,integrand]

theorem Admissible.radial_integrable (h : Admissible μ r w) (q : Bool) (hb : 0 < b) :
    Integrable (radialTerm r w q b) μ := by
  rw [radialTerm_sum]
  exact integrable_finsetSum _ fun j _ => (h.integrable j hb).const_mul (coeff q j:ℂ)

theorem radial_sum (h : Admissible μ r w) (q : Bool) (hb : 0 < b) :
    radialInt μ r w q b =
      ∑ j ∈ Finset.range 24, (coeff q j:ℂ) * transform μ r w j b := by
  rw [radialInt,radialTerm_sum,integral_finsetSum _
    (fun j _ => (h.integrable j hb).const_mul (coeff q j:ℂ))]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem radial_transfer {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    {s : Z → ℝ} {v : Z → ℂ} (h : Admissible μ r w) (h' : Admissible ν s v)
    {C : ℂ} (hp : ∀ j, Paired (transform μ r w) (transform ν s v) C j)
    (hb : 0 < b) :
    radialInt μ r w false b = C * mass b * radialInt ν s v true (1/b) := by
  rw [radial_sum h _ hb,radial_sum h' _ (one_div_pos.mpr hb),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp j _ hb,factor,sign_coeff]
  push_cast
  ring

end SpherePacking7.Spectral
