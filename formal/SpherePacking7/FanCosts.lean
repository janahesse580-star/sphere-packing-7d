module

public import SpherePacking7.FanBeta
public import SpherePacking7.FanReduce

/-! Basic bounds on the actual triangular weights and on the signed linear costs of the incidences. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


theorem face_floor (F : Face C 2) (p : E 2) : 5/3 ≤ F.radiusSq p := by
  have h := F.lower p
  norm_num [radius] at h
  exact h

theorem cost_nonneg {i : Bool} (hn : ¬ s.Low i) : 0 ≤ s.term i := by
  have h : q₀ ≤ s.qHat i := le_min (le_of_not_gt hn) (by norm_num [q₀,H])
  exact mul_nonneg (s.w_nonneg i) (add_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr s.c_hat))

variable {s} {i : Bool}

theorem Short.gap (hs : s.Short i) (hp : F.Foot p) (hb : F.radiusSq p ≤ 27/16) :
    25/592 ≤ s.c - F.radiusSq p := by
  have h := hs.c_adj hp
  by_contra! hc
  have he := mul_lt_mul_of_pos_left
    (show s.c < F.radiusSq p+25/592 by linarith) (show 0 < 4 - F.radiusSq p by linarith)
  nlinarith [sq_nonneg (F.radiusSq p-27/16)]

theorem Short.tip_gap (hs : s.Short i) :
    (2-s.q i)^2 ≤ s.q i * (s.q i-s.c) := by
  have h : 4 ≤ (4-s.c)*s.q i := s.seg.adjacent i hs.lt
  linarith only [h]

theorem Short.z_lower (hs : s.Short i) (hp : F.Foot p) :
    (2-s.q i)^2 ≤ s.z i^2 * (s.q i * (s.q i-5/3)) := by
  apply hs.tip_gap.trans
  rw [← hs.z_link hp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (face_floor F p) _)
      (by linarith [s.q_low i])) (sq_nonneg _)

theorem Short.weight_hi (hs : s.Short i) (hp : F.Foot p) :
    s.w i ≤ (s.q i-5/3)/2 := by
  have hw := hs.weight_sq hp i
  have ha : s.w i ≤ (s.q i-F.radiusSq p)/2 := by
    have hb : F.radiusSq p ≤ s.c := by nlinarith [hs.c_eq hp]
    nlinarith only [hw,sq_nonneg ((s.c-F.radiusSq p)-(s.q i-s.c)), hb,s.cq i]
  linarith only [ha, face_floor F p]

theorem Low.weight_hi (hs : s.Low i) (hp : F.Foot p) : s.w i ≤ 1/21 := by
  have h : s.q i < 37/21 := hs
  linarith [hs.short.weight_hi hp]

theorem Low.cost_floor (hs : s.Low i) (hp : F.Foot p) : -(1/2016) ≤ s.term i := by
  have h : s.q i < 37/21 := hs
  have he : 0 ≤ s.c - 12/7 := sub_nonneg.mpr s.c_low
  have hw := mul_le_mul_of_nonneg_right (hs.short.weight_hi hp)
    (show 0 ≤ 37/21-s.q i by linarith)
  have ht := mul_nonneg (sub_nonneg.mpr (s.q_low i))
    (show 0 ≤ s.q i+7/4-5/3-37/21 by linarith [s.q_low i])
  rw [hs.short.term_eq]
  unfold ell q₀ c₀
  linarith only [hw,ht,mul_nonneg (s.w_nonneg i) he]

theorem Low.beta_floor (hs : s.Low i) (hp : F.Foot p) : 29/50 ≤ s.beta i := by
  apply le_trans _ (s.z_le_beta i)
  have h : s.q i < 37/21 := hs
  have hn := s.q_low i
  by_contra! hz
  have hz' := pow_le_pow_left₀ (s.z_nonneg i) hz.le 2
  have ht := mul_le_mul h.le (sub_le_sub_right h.le (5/3:ℝ)) (by linarith) (by norm_num)
  have ha := mul_le_mul hz' ht (mul_nonneg (by linarith) (by linarith))
    (sq_nonneg _)
  linarith only [hs.short.z_lower hp,ha,pow_le_pow_left₀ (show (0:ℝ) ≤ 2-37/21 by norm_num)
    (sub_le_sub_left h.le 2) 2]

theorem Short.cover (_hs : s.Short i) (hp : F.Foot p) :
    0 ≤ s.beta i/1160+s.term i := by
  by_cases hl : s.Low i
  · linarith [hl.beta_floor hp,hl.cost_floor hp]
  exact add_nonneg (div_nonneg (s.beta_nonneg i) (by norm_num)) (s.cost_nonneg hl)

end Side
end SpherePacking7.Fan
