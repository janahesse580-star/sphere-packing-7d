module

public import SpherePacking7.FanCases

/-! Uniform positive area for a short incidence when the face contains a low vertex. The three cases use the radius of the edge foot only. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


variable {s} {i : Bool}

theorem Short.shift_tip (h : s.Short i) {u : ℝ} (hc : s.c ≤ u) (hu : u ≤ 2) :
    (2-u)^2 ≤ (4-u)*(s.q i-s.c) := by
  have ha : 4 ≤ (4-s.c)*s.q i := s.seg.adjacent i h.lt
  linarith only [ha,mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ 4-u-s.q i by linarith [h.lt])]

theorem Short.weight_at (h : s.Short i) (hp : F.Foot p)
    {u d : ℝ} (hu : s.c ≤ u) (ht : u ≤ 2) (hd : d ≤ s.c-F.radiusSq p)
    (hn : 0 ≤ d) (ha : (4/125)^2*(4-u) ≤ d*(2-u)^2) : 4/125 ≤ s.w i := by
  have hh := mul_le_mul hd (h.shift_tip hu ht) (sq_nonneg _) (hn.trans hd)
  have he : (4/125)^2 ≤ s.w i^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 4-u by linarith)
    rw [h.weight_sq hp i]
    linarith only [ha,hh]
  nlinarith only [he,s.w_nonneg i]

theorem Short.weight_lo (h : s.Short i) (hp : F.Foot p) (hb : F.radiusSq p ≤ 27/16) :
    4/125 ≤ s.w i := by
  rcases le_total s.c (353/200) with h₁|h₁
  · exact h.weight_at hp h₁ (by norm_num) (h.gap hp hb) (by norm_num) (by norm_num)
  rcases le_total s.c (89/50) with h₂|h₂
  · exact h.weight_at hp h₂ (by norm_num) (sub_le_sub h₁ hb) (by norm_num) (by norm_num)
  exact h.weight_at hp h.c_max (by norm_num) (sub_le_sub h₂ hb) (by norm_num) (by norm_num)

end Side
end SpherePacking7.Fan
