module

public import SpherePacking7.XMonotone

/-! A single-variable support certificate for the whole family of terminal comparison segments. All geometry is separated from this calculation. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


def H : ℝ := 37/20
def b₀ : ℝ := 5/3
def c₀ : ℝ := 12/7
def q₀ : ℝ := 37/21
def arg (v : ℝ) := 2100*(v-Q)
def along (a b t : ℝ) := a+(b-a)*t^2
def ell (c q : ℝ) := q-q₀+(c-c₀)

theorem arg_range {v : ℝ} (hl : Q ≤ v) (hu : v ≤ H) : arg v ∈ Icc (0:ℝ) 483 := by
  unfold arg
  unfold H at hu
  unfold Q at *
  constructor <;> linarith

theorem along_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0:ℝ) 1) :
    along a b t ∈ Icc a b := by
  unfold along
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg _))
  · have hw := mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith [ht.1,ht.2])
      (sub_nonneg.mpr hab)
    linarith

def tangent (p : Poly) (c q t : ℝ) :=
  p.eval (reference t) + p.slope (reference t) * (2100*(c-c₀)) +
    (t^2 * p.slope (reference t)) * (2100*((q-q₀)-(c-c₀)))

theorem tangent_le {p : Poly} {tree : Cover} (hp : verify (grad (grad p.coeff)) tree)
    {c q t : ℝ} (hc : c₀ ≤ c) (hq : c ≤ q) (hh : q ≤ H) (ht : t ∈ Icc (0:ℝ) 1) :
    tangent p c q t ≤ p.eval (arg (along c q t)) := by
  have hw := along_mem hq ht
  have hl := (show Q ≤ c₀ by norm_num [Q,c₀]).trans (hc.trans hw.1)
  refine le_trans (le_of_eq ?_) (Poly.support hp (ref_range ht) (arg_range hl (hw.2.trans hh)))
  unfold tangent arg along reference Q c₀ q₀
  ring

theorem tangent_eq (p : Poly) (c q : ℝ) :
    (∫ t in (0:ℝ)..1, tangent p c q t) =
    (base p).real + (totalSlope p).real * (2100*(c-c₀)) +
      (endSlope p).real * (2100*((q-q₀)-(c-c₀))) := by
  have hf := p.cont.comp cont_reference
  have hg := p.slope_cont.comp cont_reference
  have hu : Continuous (fun t : ℝ => t^2 * p.slope (reference t)) := (continuous_id'.pow _).mul hg
  unfold tangent
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
    base_eq,totalSlope_eq,endSlope_eq]
  · exact hf.intervalIntegrable _ _
  · exact (hg.mul continuous_const).intervalIntegrable _ _
  · exact (hf.add (hg.mul continuous_const)).intervalIntegrable _ _
  · exact (hu.mul continuous_const).intervalIntegrable _ _

theorem edge_lower {p : Poly} {tree : Cover} (hp : verify (grad (grad p.coeff)) tree)
    (hbase : Fext ≤ (base p).real) (hj : 2*(endSlope p).real ≤ (totalSlope p).real)
    {c q : ℝ} (hc : c₀ ≤ c) (hq : c ≤ q) (hh : q ≤ H) :
    Fext + 2100*(endSlope p).real * ell c q ≤
      ∫ t in (0:ℝ)..1, p.eval (arg (along c q t)) := by
  have ha := p.cont.comp cont_reference
  have hb := p.slope_cont.comp cont_reference
  have hf : Continuous (tangent p c q) := by
    exact (ha.add (hb.mul continuous_const)).add
      (((continuous_id'.pow _).mul hb).mul continuous_const)
  have hg : Continuous (fun t => p.eval (arg (along c q t))) :=
    p.cont.comp (show Continuous (fun t => arg (along c q t)) by unfold arg along;fun_prop)
  apply le_trans _ (intervalIntegral.integral_mono_on zero_le_one
    (hf.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1) fun _ ht => tangent_le hp hc hq hh ht)
  rw [tangent_eq]
  unfold ell
  have h := mul_le_mul_of_nonneg_right hj (sub_nonneg.mpr hc)
  linarith only [h,hbase]

end SpherePacking7.Exterior
