module

public import SpherePacking7.FanWeight

/-! Rational pointwise estimates for the many-sided case. A quartic inequality in q supplies a line in sin β, followed by two cubic inequalities. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


def ramp (z : ℝ) := 93/50-17/100*z
def cubicLine (z : ℝ) := 2*ramp z-(ramp z-5/3)*z^2-37/21-12/7

theorem tip_poly {q : ℝ} (hl : 7/4 ≤ q) (hu : q ≤ 37/20) :
    q*(q-5/3)*(93/50-q)^2 ≤ (17/100)^2*(2-q)^2 := by
  let t := q-44/25
  have ht : -1/100 ≤ t := by unfold t;linarith
  have hh : t ≤ 9/100 := by unfold t;linarith
  have hs : 0 ≤ 2253/10000-124/75*t-t^2 := by
    nlinarith only [ht,hh,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hh)]
  have hp := mul_nonneg (sq_nonneg t) hs
  unfold t at hp ht
  linarith only [hp,ht]

theorem line_poly {z : ℝ} (hl : 0 ≤ z) (hu : z ≤ 13/20) :
    5/16*(589/1000-z) ≤ cubicLine z ∧ 21/100*(589/1000-z) ≤ cubicLine z := by
  let t := 13/20-z
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have hp := mul_nonneg (sq_nonneg t) (show 0 ≤ 829/6000-17/100*t by unfold t;linarith)
  unfold t at ht hp
  unfold cubicLine ramp
  constructor <;> linarith only [ht,hp]

variable {s} {i : Bool}

theorem Short.ramp_le (h : s.Short i) (hp : F.Foot p) :
    ramp (s.z i) ≤ s.q i := by
  have hl := s.q_low i
  have hu : s.q i ≤ 37/20 := le_of_lt h
  have hh := tip_poly hl hu
  have hz := mul_le_mul_of_nonneg_left (h.z_lower hp) (sq_nonneg (17/100:ℝ))
  have hs : (93/50-s.q i)^2 ≤ (17/100*s.z i)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < s.q i*(s.q i-5/3) from
      mul_pos (by linarith) (by linarith))
    linarith only [hh,hz]
  unfold ramp
  nlinarith only [hs,s.z_nonneg i]

theorem Short.cubicLine_le (h : s.Short i) (hp : F.Foot p) :
    cubicLine (s.z i) ≤ ell s.c (s.q i) := by
  have hs : 0 ≤ 2-s.z i^2 := by nlinarith only [s.z_nonneg i,s.z_le i]
  have hr := mul_nonneg (sub_nonneg.mpr (h.ramp_le hp)) hs
  have ht := mul_nonneg (sub_nonneg.mpr (face_floor F p)) (sq_nonneg (s.z i))
  unfold cubicLine ell q₀ c₀
  linarith only [hr,ht,h.z_link hp]

theorem Short.lines (h : s.Short i) (hp : F.Foot p) :
    5/16*(589/1000-s.z i) ≤ ell s.c (s.q i) ∧
    21/100*(589/1000-s.z i) ≤ ell s.c (s.q i) := by
  rcases le_total (s.z i) (13/20) with hl|hl
  · obtain ⟨ha,hb⟩ := line_poly (s.z_nonneg i) hl
    exact ⟨ha.trans (h.cubicLine_le hp),hb.trans (h.cubicLine_le hp)⟩
  have hc : 12/7 ≤ s.c := s.c_low
  unfold ell q₀ c₀
  constructor <;> linarith only [hl,s.q_low i,hc]

theorem Short.sine_cost (h : s.Short i) (hp : F.Foot p) (hb : F.radiusSq p ≤ 27/16) :
    (589/1000-s.z i)/100 ≤ s.term i := by
  obtain ⟨ha,hc⟩ := h.lines hp
  rcases le_total (s.z i) (589/1000) with hl|hl
  · have hw := mul_le_mul (h.weight_lo hp hb) ha (by linarith) (s.w_nonneg i)
    rw [h.term_eq]
    linarith only [hw]
  by_cases hn : s.Low i
  · have hw := mul_le_mul_of_nonpos_right (hn.weight_hi hp)
      (show 21/100*(589/1000-s.z i) ≤ 0 by linarith)
    have he := mul_le_mul_of_nonneg_left hc (s.w_nonneg i)
    rw [h.term_eq]
    linarith only [he,hw]
  linarith only [s.cost_nonneg hn,hl]

end Side
end SpherePacking7.Fan
