module

public import SpherePacking7.Transverse

/-! Integration along an affine functional with an arbitrary continuous majorant. Closed supports include all possible boundary fibers. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

variable {n : ℕ} {D : ℝ}

def SqBound (p : E n) (s : Set (E n)) := ∃ M : ℝ, ∀ y ∈ s, dist y p ^ 2 < M

theorem SqBound.finite {p : E n} {s : Set (E n)} (h : SqBound p s) : volume s ≠ ∞ := by
  obtain ⟨M,hM⟩ := h
  have hb : s ⊆ ball p √M := by
    intro y hy
    rw [mem_ball,Real.lt_sqrt dist_nonneg]
    exact hM y hy
  exact measure_ne_top_of_subset hb (measure_ball_lt_top).ne

theorem SqBound.row {p : E (n+1)} {s : Set (E (n+1))} (h : SqBound p s)
    (u : E (n+1)) (t : ℝ) : SqBound 0 (fiber p u s t) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,?_⟩
  intro w hw
  have h' := hM (frame p u (t,w)) hw
  rw [frame_sq] at h'
  rw [dist_zero_right]
  linarith [sq_nonneg t]

theorem frame_diff (p u : E (n+1)) (t : ℝ) (w z : E n) :
    dist w 0^2 - dist z 0^2 =
      dist (frame p u (t,w)) p^2 - dist (frame p u (t,z)) p^2 := by
  rw [frame_sq,frame_sq,dist_zero_right,dist_zero_right]
  ring

theorem int_affine {a : ℝ} (ha : 0 < a) (b : ℝ) (hD : 0 ≤ D) (G : ℝ → ℝ) :
    a * (∫ t : ℝ, (Icc (-b/a) ((D-b)/a)).indicator (fun t => G (a*t+b)) t) =
      ∫ x in (0:ℝ)..D, G x := by
  have hle : -b/a ≤ (D-b)/a := div_le_div_of_nonneg_right (by linarith) ha.le
  have h₁ : a*(-b/a)+b = 0 := by field_simp;ring
  have h₂ : a*((D-b)/a)+b = D := by field_simp;ring
  rw [integral_indicator measurableSet_Icc,← int_closed hle,
    intervalIntegral.integral_comp_mul_add G ha.ne' b,h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ ha.ne']

theorem affine_slice {p u : E (n+1)} (hu : u ≠ 0) {s : Set (E (n+1))}
    (hs : MeasurableSet s) (hb : SqBound p s) (b : ℝ) (hD : 0 ≤ D)
    {c : ℝ} (hc : 0 ≤ c) (G : ℝ → ℝ) (hg : Continuous G)
    (h : ∀ y ∈ s, slack p u b y ∈ Icc 0 D)
    (ht : ∀ t, ‖u‖*t+b ∈ Icc 0 D →
      c * volume.real (fiber p (unit u) s t) ≤ G (‖u‖*t+b)) :
    ‖u‖ * (c * volume.real s) ≤ ∫ x in (0:ℝ)..D, G x := by
  have ha := norm_pos_iff.mpr hu
  have he (t : ℝ) : t ∈ Icc (-b/‖u‖) ((D-b)/‖u‖) ↔ ‖u‖*t+b ∈ Icc 0 D := by
    rw [mem_Icc,mem_Icc,div_le_iff₀ ha,le_div_iff₀ ha]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1,h'.2]
  rw [real_fibers p (unit u) hs hb.finite,← integral_const_mul,← int_affine ha b hD G]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hcont : Continuous (fun t : ℝ => G (‖u‖*t+b)) := by fun_prop
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg hc measureReal_nonneg)
    ((integrable_indicator_iff measurableSet_Icc).mpr hcont.integrableOn_Icc) ?_
  filter_upwards with t
  by_cases ht' : t ∈ Icc (-b/‖u‖) ((D-b)/‖u‖)
  · rw [indicator_of_mem ht']
    exact ht t ((he t).mp ht')
  have hem : fiber p (unit u) s t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh := h (frame p (unit u) (t,w)) hw
    rw [slack_first p hu] at hh
    exact ht' ((he t).mpr hh)
  simp [hem,indicator_of_notMem ht']

theorem slice5 {p u : E 5} (hu : u ≠ 0) {s : Set (E 5)} (hs : MeasurableSet s)
    (hb : SqBound p s) (b : ℝ) (hD : 0 ≤ D) (G : ℝ → ℝ) (hg : Continuous G)
    (h : ∀ y ∈ s, slack p u b y ∈ Icc 0 D ∧
      ∀ z, slack p u b z = slack p u b y →
        dist y p^2 - dist z p^2 < G (slack p u b y)) :
    ‖u‖ * volume.real s ≤ π^2/2 * ∫ x in (0:ℝ)..D, pos2 (G x) := by
  have hi := affine_slice hu hs hb b hD (c:=1) zero_le_one (fun x => π^2/2 * pos2 (G x))
    (by unfold pos2;fun_prop) (fun y hy => (h y hy).1)
  simp only [one_mul,intervalIntegral.integral_const_mul] at hi
  apply hi
  intro t _
  rw [pos2,← ball_four 0 (le_max_right _ _)]
  apply measureReal_mono _ (measure_ball_lt_top).ne
  intro w hw
  have h' := (h (frame p (unit u) (t,w)) hw).2 (frame p (unit u) (t,0))
    (by rw [slack_first p hu,slack_first p hu])
  rw [slack_first p hu,← frame_diff,dist_zero_right,dist_self] at h'
  rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
  exact lt_of_lt_of_le (by simpa using h') (le_max_left _ _)

end SpherePacking7.Triple
