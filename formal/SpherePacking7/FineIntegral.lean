module

public import SpherePacking7.ThreeSlices

/-! Apply centering on each total-slack triangle and bound the resulting profile integral. The moving center may be any continuous curve with the prescribed sum. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def fineFn (A B r l : ℝ) (U V W : ℝ → ℝ) (t x y : ℝ) :=
  A-B*t-r*t^2 - l * norm3 (x-U t) (y-V t) (t-x-y-W t)

theorem fineFn_cont (A B r l : ℝ) {U V W : ℝ → ℝ} (hu : Continuous U)
    (hv : Continuous V) (hw : Continuous W) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => fineFn A B r l U V W p.1.1 p.1.2 p.2) := by
  unfold fineFn norm3
  fun_prop

theorem fine_integral {A B r l : ℝ} {U V W : ℝ → ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hu : Continuous U) (hv : Continuous V) (hw : Continuous W)
    (hs : ∀ t, U t + V t + W t = t) :
    (∫ t in (0:ℝ)..A/B, ∫ x in (0:ℝ)..t,
      ∫ y in (0:ℝ)..t-x, pos2 (fineFn A B r l U V W t x y)) ≤ shape A B r l / 60 := by
  let f := fun t : ℝ => t/3
  have hf : Continuous f := by unfold f;fun_prop
  refine le_trans ?_ (centered_integral ha hb hr hl)
  have hi := section_cont _ (fineFn_cont A B r l hu hv hw)
  have hj := section_cont _ (fineFn_cont A B r l hf hf hf)
  refine intervalIntegral.integral_mono_on (div_nonneg ha hb.le)
    (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _) ?_
  intro t ht
  let F := fun s : ℝ => pos2 (A-B*t-r*t^2-l*s)
  have hc : Continuous F := by unfold F pos2; fun_prop
  have hm : Antitone F := by
    intro z w h
    exact pos2_mono (sub_le_sub_left (mul_le_mul_of_nonneg_left h hl) _)
  exact centering ht.1 hc hm (hs t)

theorem fine_compare {p u v w : Space} {s : Set Space} (hs : MeasurableSet s)
    (hb : SqBound p s) (hg : 0 < gram₃ u v w) (a b c : ℝ)
    {A B r l : ℝ} {U V W : ℝ → ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hr : 0 ≤ r) (hl : 0 ≤ l) (hu : Continuous U) (hv : Continuous V) (hw : Continuous W)
    (hc : ∀ t, U t + V t + W t = t)
    (h : ∀ y ∈ s, slack p u a y ∈ Icc 0 (A/B) ∧
      slack p v b y ∈ Icc 0 (slack p u a y) ∧
      slack p w c y ∈ Icc 0 (slack p u a y-slack p v b y) ∧
      ∀ z, slack p u a z = slack p u a y → slack p v b z = slack p v b y →
        slack p w c z = slack p w c y →
        dist y p^2 - dist z p^2 <
          fineFn A B r l U V W (slack p u a y) (slack p v b y) (slack p w c y)) :
    √(gram₃ u v w) * volume.real s ≤ π^2/120 * shape A B r l := by
  refine le_trans (slice7 hs hb hg a b c (div_nonneg hA hB.le) _
    (fineFn_cont A B r l hu hv hw) h) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (fine_integral hA hB hr hl hu hv hw hc)
    (by positivity : 0 ≤ π^2/2)) (le_of_eq (by ring))

end SpherePacking7.Triple
