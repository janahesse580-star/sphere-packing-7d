module

public import SpherePacking7.SingleCap

/-! One integration in an affine slack variable. The Jacobian is kept on the left throughout, without a division by a possibly vanishing determinant. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Slice

open Real

variable {a b M : ℝ} {n : ℕ}

def band (a b M : ℝ) := Ico (-b/a) ((M-b)/a)

theorem in_band (ha : 0 < a) {t : ℝ} :
    t ∈ band a b M ↔ 0 ≤ a*t+b ∧ a*t+b < M := by
  rw [band,mem_Ico,div_le_iff₀ ha,lt_div_iff₀ ha]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem integral_band (ha : 0 < a) (b : ℝ) (hm : 0 ≤ M) (C : ℝ) (k : ℕ) :
    a * (∫ t : ℝ, (band a b M).indicator (fun t => C * (M-b-a*t)^k) t) =
      C * M^(k+1) / (k+1:ℝ) := by
  have hle : -b/a ≤ (M-b)/a :=
    div_le_div_of_nonneg_right (by linarith) ha.le
  rw [band,integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hle,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_mul (fun x => x^k) ha.ne' (M-b)]
  have h0 : M-b-a*((M-b)/a) = 0 := by field_simp; ring
  have h1 : M-b-a*(-b/a) = M := by field_simp; ring
  rw [h0,h1,integral_pow,zero_pow (Nat.succ_ne_zero k),sub_zero,smul_eq_mul]
  field_simp

def unit (u : E n) := ‖u‖⁻¹ • u

theorem norm_unit {u : E n} (hu : u ≠ 0) : ‖unit u‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem unit_mul {u : E n} (hu : u ≠ 0) : ‖u‖ • unit u = u := by
  rw [unit,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu),one_smul]

def slack (p u : E n) (b : ℝ) (y : E n) := ⟪y-p,u⟫ + b

theorem slack_first (p : E (n+1)) {u : E (n+1)} (hu : u ≠ 0)
    (b t : ℝ) (w : E n) :
    slack p u b (frame p (unit u) (t,w)) = ‖u‖*t+b := by
  have h := congrArg (fun z : ℝ => ‖u‖ * z) (frame_axis p (norm_unit hu) t w)
  rw [← real_inner_smul_right,unit_mul hu] at h
  rw [slack,h]

theorem slack_rest (p : E (n+1)) {u : E (n+1)} (hu : u ≠ 0)
    (v : E (n+1)) (c t : ℝ) (w : E n) :
    slack p v c (frame p (unit u) (t,w)) =
      slack 0 (residue (unit u) v) (t*⟪v,unit u⟫+c) w := by
  rw [slack,frame_inner _ (norm_unit hu),slack,sub_zero]
  ring

theorem fiber_measurable (p u : E (n+1)) {s : Set (E (n+1))} (hs : MeasurableSet s)
    (t : ℝ) : MeasurableSet (fiber p u s t) :=
  (measurable_const.prodMk measurable_id) ((frame_preserving p u).measurable hs)

theorem slack_step {p u : E (n+1)} (hu : u ≠ 0) {s : Set (E (n+1))}
    (hs : MeasurableSet s) (hm : 0 ≤ M) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (C : ℝ) (k : ℕ)
    (h : ∀ y ∈ s, 0 ≤ slack p u b y ∧ dist y p ^ 2 + slack p u b y < M)
    (ht : ∀ t, 0 ≤ ‖u‖*t+b → ‖u‖*t+b < M →
      c * volume.real (fiber p (unit u) s t) ≤ C * (M-(‖u‖*t+b))^k) :
    ‖u‖ * (c * volume.real s) ≤ C * M^(k+1) / (k+1:ℝ) := by
  have ha := norm_pos_iff.mpr hu
  have hb : s ⊆ ball p √M := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := h y hy
    rw [mem_ball,Real.lt_sqrt dist_nonneg]
    linarith
  have hf : volume s ≠ ∞ := measure_ne_top_of_subset hb (measure_ball_lt_top).ne
  rw [real_fibers p (unit u) hs hf,← integral_const_mul,
    ← integral_band ha b hm C k]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hcont : Continuous (fun t : ℝ => C*(M-b-‖u‖*t)^k) := by fun_prop
  refine integral_mono_of_nonneg (Eventually.of_forall fun t => mul_nonneg hc measureReal_nonneg)
    ((integrable_indicator_iff measurableSet_Ico).mpr
      (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self)) ?_
  filter_upwards with t
  by_cases ht' : t ∈ band ‖u‖ b M
  · rw [indicator_of_mem ht']
    obtain ⟨hl,hr⟩ := (in_band ha).mp ht'
    rw [show M-b-‖u‖*t = M-(‖u‖*t+b) by ring]
    exact ht t hl hr
  · have he : fiber p (unit u) s t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hl,hr⟩ := h (frame p (unit u) (t,w)) hw
      rw [slack_first p hu] at hl hr
      exact ht' ((in_band ha).mpr ⟨hl,lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) hr⟩)
    simp [he,indicator_of_notMem ht']

end SpherePacking7.Slice
