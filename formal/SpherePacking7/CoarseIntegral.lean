module

public import SpherePacking7.SlackGram

/-! A three-slack simplex times a four-ball. Successive integration gives the factor 1/(2·3·4·5), with the full three-normal Jacobian. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Slice

open Real

variable {M : ℝ}

theorem ball_four (x : E 4) (hm : 0 ≤ M) :
    volume.real (ball x √M) = π^2/2 * M^2 := by
  rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp) x,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (sqrt_nonneg _),
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hm,mul_comm]

theorem slack5 {p u : E 5} {s : Set (E 5)} (hs : MeasurableSet s)
    (hu : u ≠ 0) (hm : 0 ≤ M) (a : ℝ)
    (h : ∀ y ∈ s, 0 ≤ slack p u a y ∧ dist y p^2 + slack p u a y < M) :
    ‖u‖ * volume.real s ≤ π^2/6 * M^3 := by
  have hi := slack_step hu hs hm a (c:=1) zero_le_one (π^2/2) 2 h
  simp only [one_mul] at hi
  refine le_trans (hi ?_) (by norm_num; exact le_of_eq (by ring))
  intro t _ ht
  rw [← ball_four 0 (sub_nonneg.mpr ht.le)]
  apply measureReal_mono _ (measure_ball_lt_top).ne
  intro w hw
  have h' := (h (frame p (unit u) (t,w)) hw).2
  rw [slack_first p hu,frame_sq] at h'
  rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
  linarith [sq_nonneg t]

theorem slack6 {p u v : E 6} {s : Set (E 6)} (hs : MeasurableSet s)
    (hg : 0 < gram₂ u v) (hm : 0 ≤ M) (a b : ℝ)
    (h : ∀ y ∈ s, 0 ≤ slack p u a y ∧ 0 ≤ slack p v b y ∧
      dist y p^2 + slack p u a y + slack p v b y < M) :
    √(gram₂ u v) * volume.real s ≤ π^2/24 * M^4 := by
  obtain ⟨hu,hv,he⟩ := gram₂_split hg
  rw [he,mul_assoc]
  have h₁ (y) (hy : y ∈ s) :
      0 ≤ slack p u a y ∧ dist y p^2 + slack p u a y < M := by
    obtain ⟨hl,hr,ht⟩ := h y hy
    exact ⟨hl,by linarith⟩
  refine le_trans (slack_step hu hs hm a (norm_nonneg (reduce u v)) (π^2/6) 3 h₁ ?_)
    (by norm_num; exact le_of_eq (by ring))
  intro t _ ht
  refine slack5 (p:=0) (fiber_measurable p _ hs t) hv (sub_nonneg.mpr ht.le)
    (t*⟪v,unit u⟫+b) ?_
  intro w hw
  obtain ⟨_,hr,h'⟩ := h (frame p (unit u) (t,w)) hw
  rw [slack_rest p hu] at hr
  rw [slack_first p hu,slack_rest p hu,frame_sq] at h'
  rw [dist_zero_right,reduce]
  exact ⟨hr,by linarith [sq_nonneg t]⟩

theorem slack7 {p u v w : E 7} {s : Set (E 7)} (hs : MeasurableSet s)
    (hg : 0 < gram₃ u v w) (hm : 0 ≤ M) (a b c : ℝ)
    (h : ∀ y ∈ s, 0 ≤ slack p u a y ∧ 0 ≤ slack p v b y ∧ 0 ≤ slack p w c y ∧
      dist y p^2 + slack p u a y + slack p v b y + slack p w c y < M) :
    √(gram₃ u v w) * volume.real s ≤ π^2/120 * M^5 := by
  obtain ⟨hu,hv,he⟩ := gram₃_split hg
  rw [he,mul_assoc]
  have h₁ (y) (hy : y ∈ s) :
      0 ≤ slack p u a y ∧ dist y p^2 + slack p u a y < M := by
    obtain ⟨hl,hr,hw,ht⟩ := h y hy
    exact ⟨hl,by linarith⟩
  refine le_trans (slack_step hu hs hm a (sqrt_nonneg (gram₂ (reduce u v) (reduce u w)))
    (π^2/24) 4 h₁ ?_) (by norm_num; exact le_of_eq (by ring))
  intro t _ ht
  refine slack6 (p:=0) (fiber_measurable p _ hs t) hv (sub_nonneg.mpr ht.le)
    (t*⟪v,unit u⟫+b) (t*⟪w,unit u⟫+c) ?_
  intro z hz
  obtain ⟨_,hr,hw,h'⟩ := h (frame p (unit u) (t,z)) hz
  rw [slack_rest p hu] at hr hw
  rw [slack_first p hu,slack_rest p hu,slack_rest p hu,frame_sq] at h'
  rw [dist_zero_right,reduce,reduce]
  exact ⟨hr,hw,by linarith [sq_nonneg t]⟩

end SpherePacking7.Slice
