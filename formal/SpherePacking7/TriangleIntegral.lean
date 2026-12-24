module

public import SpherePacking7.TripleGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fubini on a compact triangle and on a rectangle. Boundary conventions are reconciled using that endpoints have measure zero. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

variable {T : ℝ}

def tri (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T-x, f x y (T-x-y)

theorem int_closed {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le h,setIntegral_congr_set Ioc_ae_eq_Icc]

theorem rect_swap {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [int_closed hab,int_closed hcd]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem tri_row {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) (f : ℝ → ℝ) :
    (∫ y in Icc (0:ℝ) T, {y | x+y ≤ T}.indicator f y) =
      ∫ y in (0:ℝ)..T-x, f y := by
  have he : Icc (0:ℝ) T ∩ {y | x+y ≤ T} = Icc 0 (T-x) := by
    ext y
    simp only [mem_inter_iff,mem_Icc,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h,_⟩,hu⟩
      exact ⟨h,by linarith⟩
    · rintro ⟨h,hu⟩
      exact ⟨⟨h,by linarith [hx.1]⟩,by linarith⟩
  rw [setIntegral_indicator (measurableSet_le (by fun_prop) measurable_const),
    he,int_closed (sub_nonneg.mpr hx.2)]

theorem triangle_swap (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T-x, f x y) =
      ∫ y in (0:ℝ)..T, ∫ x in (0:ℝ)..T-y, f x y := by
  let g (x y : ℝ) := {y | x+y ≤ T}.indicator (f x) y
  let μ := (volume:Measure ℝ).restrict (Icc 0 T)
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    have h : IntegrableOn (Function.uncurry f) (Icc 0 T ×ˢ Icc 0 T) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (show Integrable _ _ from h).indicator
      (show MeasurableSet {p : ℝ × ℝ | p.1+p.2 ≤ T} from
        measurableSet_le (by fun_prop) measurable_const)
  rw [int_closed hT,int_closed hT]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Icc fun x hx => (tri_row hx (f x)).symm
  · apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    refine Eq.trans ?_ (tri_row hy (fun x => f x y))
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    simp [g,indicator,add_comm]

theorem tri_swap₁ (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2 (T-p.1-p.2))) :
    tri T f = tri T (fun x y z => f y x z) := by
  unfold tri
  rw [triangle_swap hT (fun x y => f x y (T-x-y)) hf]
  congr 1
  funext y
  congr 1
  funext x
  rw [show T-x-y = T-y-x by ring]

theorem tri_swap₂ (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    tri T f = tri T (fun x y z => f x z y) := by
  unfold tri
  congr 1
  funext x
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=T-x)
    (fun y => f x y (T-x-y)) (T-x)
  simp only [sub_self,sub_zero,sub_sub_cancel] at h
  exact h.symm

theorem tri_scale (T : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    tri T f = T^2 * tri 1 (fun x y z => f (T*x) (T*y) (T*z)) := by
  unfold tri
  rw [pow_two,mul_assoc,← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun x => ∫ y in (0:ℝ)..T-x, f x y (T-x-y)) T
  rw [smul_eq_mul,mul_zero,mul_one] at h
  rw [← h]
  congr 2
  funext x
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1-x)
    (fun y => f (T*x) y (T-T*x-y)) T
  rw [smul_eq_mul,mul_zero,show T*(1-x)=T-T*x by ring] at he
  rw [← he]
  congr 2
  funext y
  rw [← show T*(1-x-y) = T-T*x-T*y by ring]

end SpherePacking7.Triple
