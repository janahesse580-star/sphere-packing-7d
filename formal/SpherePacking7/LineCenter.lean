module

public import SpherePacking7.TriangleIntegral

/-! An even decreasing profile has larger interval integral when moved toward the center. The comparison follows from two translated end segments, including shifts greater than the interval length. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

variable {T a b : ℝ} {F : ℝ → ℝ}

def line (T a : ℝ) (F : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..T, F ((x-(T/2+a))^2)

theorem line_sub (T a : ℝ) (F : ℝ → ℝ) :
    line T a F = ∫ x in (-T/2-a)..(T/2-a), F (x^2) := by
  rw [line,intervalIntegral.integral_comp_sub_right (fun x => F (x^2)),
    show (0:ℝ)-(T/2+a) = -T/2-a by ring,show T-(T/2+a) = T/2-a by ring]

theorem line_even (T a : ℝ) (F : ℝ → ℝ) : line T (-a) F = line T a F := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=T)
    (fun x => F ((x-(T/2+a))^2)) T
  rw [sub_self,sub_zero] at h
  refine Eq.trans ?_ h
  unfold line
  congr 1
  funext x
  rw [show (x-(T/2 + -a))^2 = (T-x-(T/2+a))^2 by ring]

theorem line_abs (T a : ℝ) (F : ℝ → ℝ) : line T |a| F = line T a F := by
  rcases abs_choice a with h|h
  · rw [h]
  rw [h,line_even]

theorem line_mono_pos (hT : 0 ≤ T) (hab : b ≤ a) (hb : 0 ≤ b)
    (hc : Continuous F) (hm : Antitone F) : line T a F ≤ line T b F := by
  let f (x : ℝ) := F (x^2)
  have hf : Continuous f := hc.comp (by fun_prop : Continuous (fun x : ℝ => x^2))
  have hi : ∀ x y, IntervalIntegrable f volume x y := hf.intervalIntegrable
  have hl : (∫ x in (-T/2-a)..(-T/2-b), f x) ≤
      ∫ x in (-T/2-a)..(-T/2-b), f (x+T) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hi _ _)
      ((by fun_prop : Continuous (fun x => f (x+T))).intervalIntegrable _ _) ?_
    intro x hx
    apply hm
    have h : 0 ≤ -(2*x+T) := by linarith [hx.2]
    nlinarith [mul_nonneg h hT]
  rw [intervalIntegral.integral_comp_add_right f T,show -T/2-a+T = T/2-a by ring,
    show -T/2-b+T = T/2-b by ring] at hl
  rw [line_sub,line_sub]
  change (∫ x in (-T/2-a)..(T/2-a), f x) ≤ ∫ x in (-T/2-b)..(T/2-b), f x
  linarith only [hl,intervalIntegral.integral_add_adjacent_intervals
    (hi (-T/2-a) (-T/2-b)) (hi _ (T/2-b)),
    intervalIntegral.integral_add_adjacent_intervals
    (hi (-T/2-a) (T/2-a)) (hi _ (T/2-b))]

theorem line_mono (hT : 0 ≤ T) (hab : |b| ≤ |a|) (hc : Continuous F) (hm : Antitone F) :
    line T a F ≤ line T b F := by
  rw [← line_abs T a,← line_abs T b]
  exact line_mono_pos hT hab (abs_nonneg _) hc hm

theorem row_line (D U b c : ℝ) (F : ℝ → ℝ) :
    (∫ x in (0:ℝ)..D, F (U + (x-b)^2 + (D-x-c)^2)) =
      line D ((b-c)/2) (fun r => F (U + (D-(b+c))^2/2 + 2*r)) := by
  unfold line
  congr 1
  funext x
  exact congrArg F (by ring)

end SpherePacking7.Triple
