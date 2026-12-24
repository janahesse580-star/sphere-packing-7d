module

public import SpherePacking7.AffineSlice

/-! Disintegration along total and first two individual slacks. Comparing all points on each fiber avoids selecting a measurable family of nearest points. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

variable {D : ℝ}

theorem slice6 {p u v : E 6} {s : Set (E 6)} (hs : MeasurableSet s)
    (hb : SqBound p s) (hg : 0 < gram₂ u v) (a b : ℝ) (hD : 0 ≤ D)
    (G : ℝ → ℝ → ℝ) (hG : Continuous (Function.uncurry G))
    (h : ∀ y ∈ s, slack p u a y ∈ Icc 0 D ∧
      slack p v b y ∈ Icc 0 (D-slack p u a y) ∧
      ∀ z, slack p u a z = slack p u a y → slack p v b z = slack p v b y →
        dist y p^2 - dist z p^2 < G (slack p u a y) (slack p v b y)) :
    √(gram₂ u v) * volume.real s ≤ π^2/2 *
      ∫ x in (0:ℝ)..D, ∫ y in (0:ℝ)..D-x, pos2 (G x y) := by
  obtain ⟨hu,hv,he⟩ := gram₂_split hg
  have hp : Continuous (fun p : ℝ × ℝ => pos2 (G p.1 p.2)) := by
    unfold Function.uncurry at hG
    unfold pos2
    fun_prop
  have hi : Continuous (fun x : ℝ => ∫ y in (0:ℝ)..D-x, pos2 (G x y)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun x y => pos2 (G x y)) hp (by fun_prop)
  rw [he,mul_assoc,← intervalIntegral.integral_const_mul]
  refine affine_slice hu hs hb a hD (norm_nonneg (reduce u v))
    (fun x => π^2/2 * ∫ y in (0:ℝ)..D-x, pos2 (G x y)) (continuous_const.mul hi)
    (fun y hy => (h y hy).1) ?_
  intro t ht
  refine slice5 hv (fiber_measurable p _ hs t) (hb.row _ t) (t*⟪v,unit u⟫+b)
    (sub_nonneg.mpr ht.2) (G (‖u‖*t+a)) (hG.comp (continuous_const.prodMk continuous_id)) ?_
  intro w hw
  obtain ⟨_,h₂,hz⟩ := h (frame p (unit u) (t,w)) hw
  rw [slack_first p hu,slack_rest p hu] at h₂
  refine ⟨h₂,?_⟩
  intro z heq
  have h' := hz (frame p (unit u) (t,z))
    (by rw [slack_first p hu,slack_first p hu])
    (by rw [slack_rest p hu,slack_rest p hu];exact heq)
  rw [← frame_diff,slack_first p hu,slack_rest p hu] at h'
  exact h'

theorem section_cont (G : Field3)
    (hG : Continuous (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2)) :
    Continuous (fun t : ℝ => ∫ x in (0:ℝ)..t, ∫ y in (0:ℝ)..t-x, pos2 (G t x y)) := by
  have hi : Continuous (fun p : ℝ × ℝ => ∫ y in (0:ℝ)..p.1-p.2, pos2 (G p.1 p.2 y)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun (p : ℝ × ℝ) y => pos2 (G p.1 p.2 y)) ?_ (by fun_prop)
    exact (hG.max continuous_const).pow 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun t x => ∫ y in (0:ℝ)..t-x, pos2 (G t x y)) hi continuous_id

theorem slice7 {p u v w : E 7} {s : Set (E 7)} (hs : MeasurableSet s)
    (hb : SqBound p s) (hg : 0 < gram₃ u v w) (a b c : ℝ) (hD : 0 ≤ D)
    (G : Field3) (hG : Continuous (fun p : (ℝ × ℝ) × ℝ => G p.1.1 p.1.2 p.2))
    (h : ∀ y ∈ s, slack p u a y ∈ Icc 0 D ∧
      slack p v b y ∈ Icc 0 (slack p u a y) ∧
      slack p w c y ∈ Icc 0 (slack p u a y-slack p v b y) ∧
      ∀ z, slack p u a z = slack p u a y → slack p v b z = slack p v b y →
        slack p w c z = slack p w c y →
        dist y p^2 - dist z p^2 < G (slack p u a y) (slack p v b y) (slack p w c y)) :
    √(gram₃ u v w) * volume.real s ≤ π^2/2 *
      ∫ t in (0:ℝ)..D, ∫ x in (0:ℝ)..t, ∫ y in (0:ℝ)..t-x, pos2 (G t x y) := by
  obtain ⟨hu,hv,he⟩ := gram₃_split hg
  rw [he,mul_assoc,← intervalIntegral.integral_const_mul]
  refine affine_slice hu hs hb a hD (sqrt_nonneg (gram₂ (reduce u v) (reduce u w)))
    (fun t => π^2/2 * ∫ x in (0:ℝ)..t, ∫ y in (0:ℝ)..t-x, pos2 (G t x y))
    (continuous_const.mul (section_cont G hG)) (fun y hy => (h y hy).1) ?_
  intro t ht
  refine slice6 (fiber_measurable p _ hs t) (hb.row _ t) hv
    (t*⟪v,unit u⟫+b) (t*⟪w,unit u⟫+c) ht.1 (G (‖u‖*t+a)) ?_ ?_
  · exact hG.comp (show Continuous
      (fun q : ℝ × ℝ => ((‖u‖*t+a,q.1),q.2)) by fun_prop)
  intro y hy
  obtain ⟨_,h₂,h₃,hz⟩ := h (frame p (unit u) (t,y)) hy
  rw [slack_first p hu,slack_rest p hu] at h₂
  rw [slack_first p hu,slack_rest p hu,slack_rest p hu] at h₃
  refine ⟨h₂,h₃,?_⟩
  intro z hv' hw'
  have h' := hz (frame p (unit u) (t,z))
    (by rw [slack_first p hu,slack_first p hu])
    (by rw [slack_rest p hu,slack_rest p hu];exact hv')
    (by rw [slack_rest p hu,slack_rest p hu];exact hw')
  rw [← frame_diff,slack_first p hu,slack_rest p hu,slack_rest p hu] at h'
  exact h'

end SpherePacking7.Triple
