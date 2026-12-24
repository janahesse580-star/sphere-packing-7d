module

public import SpherePacking7.FanCosts
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A single side crossing the cut compensates the total possible loss at all low endpoints, by angular measure. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


def credit := s.angle/1160 + ∑ i : Bool, s.term i

theorem credit_eq (i : Bool) (hs : s.Short i) (hp : F.Foot p) :
    s.credit = s.beta i/1160+s.term i + (s.beta (!i)/1160+s.term (!i)) := by
  rw [credit,← hs.angle_eq hp,Fintype.sum_bool,Fintype.sum_bool]
  cases i <;> simp only [Bool.not_false,Bool.not_true] <;> ring

theorem credit_nonneg (hp : F.Foot p) : 0 ≤ s.credit := by
  by_cases he : ∃ i, s.Short i
  · obtain ⟨i,hi⟩ := he
    rw [s.credit_eq i hi hp]
    refine add_nonneg (hi.cover hp) ?_
    by_cases hj : s.Short (!i)
    · exact hj.cover hp
    exact add_nonneg (div_nonneg (s.beta_nonneg _) (by norm_num))
      (s.cost_nonneg (fun hl => hj hl.short))
  apply add_nonneg (div_nonneg s.angle_nonneg (by norm_num))
  exact Finset.sum_nonneg fun i _ => s.cost_nonneg (fun hl => he ⟨i,hl.short⟩)

variable {s} {i j : Bool}

theorem Short.c_max (hi : s.Short i) : s.c ≤ 68/37 := by
  apply hi.c_hi.trans
  rw [sub_le_comm,le_div_iff₀ (show 0 < s.q i by linarith [s.q_low i])]
  have h : s.q i < 37/20 := hi
  linarith

theorem Short.long_cost (hi : s.Short i) (hj : ¬ s.Short j) (hp : F.Foot p)
    (hb : F.radiusSq p ≤ 27/16) : 271/50000 ≤ s.term j := by
  have hq : 37/20 ≤ s.q j := le_of_not_gt hj
  have hc := hi.c_max
  have hw := hi.weight_sq hp j
  have hn := s.w_nonneg j
  have hg := hi.gap hp hb
  have he : s.term j = s.w j * (37/20-37/21+(s.c-12/7)) := by
    rw [term,cHat,qHat,min_eq_left (show s.c ≤ H by unfold H;linarith),
        min_eq_right (show H ≤ s.q j from hq)]
    rfl
  rw [he]
  rcases le_total s.c (44/25) with hl|hl
  · have hm := mul_le_mul hg (show 9/100 ≤ s.q j-s.c by linarith) (by norm_num)
      (by linarith)
    have hf : 77/1250 ≤ s.w j := by nlinarith
    have hu : 12/7 ≤ s.c := s.c_low
    have hd := mul_le_mul hf (show 37/20-37/21 ≤ 37/20-37/21+(s.c-12/7) by linarith)
      (by norm_num) hn
    linarith only [hd]
  · have hm := mul_le_mul (sub_le_sub_left hb s.c) (sub_le_sub_right hq s.c)
      (by linarith) (by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hc)
    have hf : 21/500 ≤ s.w j := by nlinarith only [hw,hm,hl,hc,hs,hn]
    have hd := mul_le_mul hf
      (show 37/20-37/21+(44/25-12/7) ≤ 37/20-37/21+(s.c-12/7) by linarith)
      (by norm_num) hn
    linarith only [hd]

end Side

def Crossing (F : Face C 2) (p : E 2) := ∃ s : Side F p, ∃ i, s.Short i ∧ ¬ s.Short (!i)

theorem Crossing.balance (h : Crossing F p) (hp : F.Foot p)
    (hb : F.radiusSq p ≤ 27/16) : Balance F p := by
  obtain ⟨s,i,hi,hj⟩ := h
  have hc : 271/50000 ≤ s.credit := by
    rw [s.credit_eq i hi hp]
    linarith only [hi.cover hp,hi.long_cost hj hp hb,s.beta_nonneg (!i)]
  have hh := hc.trans (Finset.single_le_sum (f:=fun t : Side F p => t.credit)
    (fun t _ => t.credit_nonneg hp) (Finset.mem_univ s))
  simp only [Side.credit,Finset.sum_add_distrib,← Finset.sum_div,angle_sum hp.inside] at hh
  unfold Balance
  linarith only [hh, Real.pi_lt_d4]

end SpherePacking7.Fan
