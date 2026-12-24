module

public import SpherePacking7.TripleMinor
public import SpherePacking7.FineTriple

/-! Bounds for the excess, loss, width, and parallel direction which hold simultaneously on a box. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

variable {x y z d e f t : ℝ} {B : Box} {s : ℕ} {v : Span} {p : Point}

theorem pos_le (h : t ∈ Set.Icc v.left v.right) : (pos v:ℝ) ≤ over t := by
  unfold pos over
  push_cast
  exact max_le_max (sub_le_sub h.1 le_rfl) le_rfl

theorem neg_le (h : t ∈ Set.Icc v.left v.right) : (neg v:ℝ) ≤ under t := by
  unfold neg under
  push_cast
  exact max_le_max (sub_le_sub_left h.2 _) le_rfl

theorem dev_le (h : t ∈ Set.Icc v.left v.right) : |t-1/2| ≤ (dev v:ℝ) := by
  unfold dev
  push_cast
  apply abs_le.mpr
  constructor
  · have hh := le_max_left |v.left-1/2| |v.right-1/2|
    linarith [neg_le_abs (v.left-1/2),h.1]
  · have hh := le_max_right |v.left-1/2| |v.right-1/2|
    linarith [le_abs_self (v.right-1/2),h.2]

theorem ps_le (h : B.Contains p) : (ps B:ℝ) ≤ over p.x + over p.y + over p.z := by
  unfold ps
  push_cast
  exact add_le_add (add_le_add (pos_le h.1) (pos_le h.2.1)) (pos_le h.2.2)

theorem ns_le (h : B.Contains p) : (ns B:ℝ) ≤ under p.x + under p.y + under p.z := by
  unfold ns
  push_cast
  exact add_le_add (add_le_add (neg_le h.1) (neg_le h.2.1)) (neg_le h.2.2)

theorem dev_upper (h : B.Contains p) : deviation p.x p.y p.z ≤ (upper B:ℝ) := by
  unfold deviation upper
  push_cast
  linarith [h.1.2,h.2.1.2,h.2.2.2]

theorem spread_upper (h : B.Contains p) : 1/2 + spread p.x p.y p.z ≤ (widthBound B:ℝ) := by
  unfold spread widthBound
  push_cast
  linarith [dev_le h.1,dev_le h.2.1,dev_le h.2.2]

theorem spread_lower (h : B.Contains p) : (ps B:ℝ) + ns B ≤ spread p.x p.y p.z := by
  unfold spread
  linarith only [ps_le h,ns_le h,(over_under p.x).2,(over_under p.y).2,(over_under p.z).2]

theorem shift_gap {d : ℝ} (hd : 0 ≤ shift d) : (gap (shell d).val:ℝ) ≤ shift d := by
  unfold shell
  split_ifs <;> norm_num [gap,shift,E₁,E₂,E₃] at * <;> linarith

theorem one_large (h : Config d e f x y z) (hr : s = Control.ring₃ d e f) :
    (gap s:ℝ) ≤ shift d ∨ (gap s:ℝ) ≤ shift e ∨ (gap s:ℝ) ≤ shift f := by
  rw [hr,Control.ring₃]
  rcases max_choice (shell d).val (max (shell e).val (shell f).val) with h₁|h₁
  · rw [h₁]; exact .inl (shift_gap h.d0)
  rw [h₁]
  rcases max_choice (shell e).val (shell f).val with h₂|h₂
  · rw [h₂]; exact .inr (.inl (shift_gap h.e0))
  · rw [h₂]; exact .inr (.inr (shift_gap h.f0))

theorem largest_le (h : Config d e f p.x p.y p.z) (hb : B.Contains p) :
    2*(largest B:ℝ) ≤ excess d e f := by
  unfold largest excess
  rw [Rat.cast_max,Rat.cast_max,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
    mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le (by linarith [pos_le hb.1,h.de,h.f0])
    (max_le (by linarith [pos_le hb.2.1,h.df,h.e0]) (by linarith [pos_le hb.2.2,h.ef,h.d0]))

theorem gap_smallest (h : Config d e f p.x p.y p.z) (hb : B.Contains p)
    (hr : s = Control.ring₃ d e f) : (gap s:ℝ) + 2*smallest B ≤ excess d e f := by
  have hl : (smallest B:ℝ) ≤ (pos B.x:ℝ) := by exact_mod_cast min_le_left _ _
  have hm : (smallest B:ℝ) ≤ (pos B.y:ℝ) := by
    exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
  have ht : (smallest B:ℝ) ≤ (pos B.z:ℝ) := by
    exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
  unfold excess
  rcases one_large h hr with H|H|H
  · linarith [h.ef,pos_le hb.2.2]
  · linarith [h.df,pos_le hb.2.1]
  · linarith [h.de,pos_le hb.1]

theorem radial_le (h : Config d e f p.x p.y p.z) (hb : B.Contains p)
    (hr : s = Control.ring₃ d e f) : (radial s B:ℝ) ≤ excess d e f := by
  unfold radial
  push_cast
  exact max_le ((ps_le hb).trans h.excess_lower)
    (max_le (largest_le h hb) (gap_smallest h hb hr))

end SpherePacking7.TCheck
