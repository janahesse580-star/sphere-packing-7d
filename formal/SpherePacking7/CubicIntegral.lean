module

public import SpherePacking7.TriangleCenter

/-! The degree-three integrated upper estimate for the positive-part profile. Integration is exact, and only a terminal interval is subtracted from the full square. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def J (w : ℝ) := ∫ t in (0:ℝ)..1, 30*t^2 * (max (1-t-w*t^2) 0)^2
def last (w : ℝ) := w/(1+2*w)
def rebate (w : ℝ) := (10 - 5*last w + last w^2)/(1+2*w)

def cubic (C w : ℝ) := 1 - 2*w + 30/7*w^2 - C*w^3

def qPrim (a b c t : ℝ) :=
  10*a^2*t^3 + 15*a*b*t^4 + 6*(b^2+2*a*c)*t^5 + 10*b*c*t^6 + 30/7*c^2*t^7

theorem qPrim_deriv (a b c t : ℝ) :
    HasDerivAt (qPrim a b c) (30*t^2 * (a+b*t+c*t^2)^2) t := by
  have h := hasDerivAt_id' t
  unfold qPrim
  convert (((((h.pow 3).const_mul (10*a^2)).add ((h.pow 4).const_mul (15*a*b))).add
    ((h.pow 5).const_mul (6*(b^2+2*a*c)))).add ((h.pow 6).const_mul (10*b*c))).add
    ((h.pow 7).const_mul (30/7*c^2)) using 1
  norm_num
  ring

theorem int_quadratic (a b c l u : ℝ) :
    (∫ t in l..u, 30*t^2 * (a+b*t+c*t^2)^2) = qPrim a b c u - qPrim a b c l :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => qPrim_deriv a b c t)
    ((by fun_prop : Continuous (fun t : ℝ => 30*t^2 * (a+b*t+c*t^2)^2)).intervalIntegrable _ _)

theorem full_square (w : ℝ) :
    (∫ t in (0:ℝ)..1, 30*t^2*(1-t-w*t^2)^2) = 1-2*w+30/7*w^2 := by
  have h := int_quadratic 1 (-1) (-w) 0 1
  simp only [neg_mul,one_mul,← sub_eq_add_neg] at h
  rw [h]
  unfold qPrim
  ring

theorem last_square (r d : ℝ) :
    (∫ t in 1-r..1, 30*t^2*(d*(t-(1-r)))^2) = d^2*r^3*(10-5*r+r^2) := by
  refine Eq.trans ?_ ((int_quadratic (-d*(1-r)) d 0 (1-r) 1).trans ?_)
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  unfold qPrim
  ring

variable {w v t : ℝ}

theorem last_mul (hw : 0 ≤ w) : (1+2*w)*last w = w := by
  rw [last,mul_div_cancel₀ _ (by positivity)]

theorem last_bounds (hw : 0 ≤ w) : 0 ≤ last w ∧ last w ≤ 1 := by
  rw [last]
  exact ⟨by positivity,(div_le_one (by positivity : 0 < 1+2*w)).mpr (by linarith)⟩

theorem rebate_anti (hw : 0 ≤ w) (hv : w ≤ v) : rebate v ≤ rebate w := by
  have hv0 := hw.trans hv
  obtain ⟨h₁,h₂⟩ := last_bounds hw
  obtain ⟨h₃,h₄⟩ := last_bounds hv0
  have h : last w ≤ last v := by
    rw [last,last,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply div_le_div₀ _ _ (by positivity) (by linarith : 1+2*w ≤ 1+2*v)
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5-last w-last v by linarith)]
  · nlinarith

theorem last_eval (hw : 0 ≤ w) :
    (1+2*w)^2 * (last w)^3 * (10-5*last w+(last w)^2) = rebate w * w^3 := by
  have hp : 0 < 1+2*w := by positivity
  rw [rebate]
  field_simp
  linear_combination (10-5*last w+last w^2) * congrArg (fun z : ℝ => z^3) (last_mul hw)

theorem tail_cut (hw : 0 ≤ w) (ht : 1-last w ≤ t) :
    30*t^2*(max (1-t-w*t^2) 0)^2 + 30*t^2*((1+2*w)*(t-(1-last w)))^2 ≤
       30*t^2*(1-t-w*t^2)^2 := by
  have hl : 0 ≤ (1+2*w)*(t-(1-last w)) := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  have hu : (1+2*w)*(t-(1-last w)) ≤ -(1-t-w*t^2) := by
    linarith [last_mul hw,mul_nonneg hw (sq_nonneg (1-t))]
  rw [max_eq_right (by linarith : 1-t-w*t^2 ≤ 0),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := pow_le_pow_left₀ hl hu 2
  simpa only [neg_sq] using he

theorem J_le (hw : 0 ≤ w) (hv : w ≤ v) : J w ≤ cubic (rebate v) w := by
  let a := 1-last w
  let f (t : ℝ) := 30*t^2 * (max (1-t-w*t^2) 0)^2
  let g (t : ℝ) := 30*t^2 * (1-t-w*t^2)^2
  let h (t : ℝ) := 30*t^2 * ((1+2*w)*(t-a))^2
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have hh : Continuous h := by unfold h;fun_prop
  have ha := last_bounds hw
  have hl : (∫ t in (0:ℝ)..a, f t) ≤ ∫ t in (0:ℝ)..a, g t := by
    apply intervalIntegral.integral_mono_on (sub_nonneg.mpr ha.2)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    intro t _
    unfold f g
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total (1-t-w*t^2) 0 with h'|h'
    · rw [max_eq_right h']
      simpa using sq_nonneg (1-t-w*t^2)
    rw [max_eq_left h']
  have hr : (∫ t in a..1, f t + h t) ≤ ∫ t in a..1, g t :=
    intervalIntegral.integral_mono_on (sub_le_self _ ha.1)
      ((hf.add hh).intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun _ ht =>
        tail_cut hw ht.1
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _)] at hr
  have ht : (∫ t in a..1, h t) = rebate w * w^3 :=
    (last_square (last w) (1+2*w)).trans (last_eval hw)
  have he : (∫ t in (0:ℝ)..1, g t) = 1-2*w+30/7*w^2 := full_square w
  have hs (F : ℝ → ℝ) (hF : Continuous F) :=
    intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 a (μ:=volume))
      (hF.intervalIntegrable a 1)
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [cubic]
  linarith only [hl,hr,ht,he,hs f hf,hs g hg,
    mul_le_mul_of_nonneg_right (rebate_anti hw hv) (pow_nonneg hw 3)]

end SpherePacking7.Triple
