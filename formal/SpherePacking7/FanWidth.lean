module

public import SpherePacking7.FanCases

/-! The least squared height forced by adjacent centers and the resulting cubic lower bound in the tangent coordinate. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


def widthSq (B : ℝ) := (2-B)^2/(4-B)

theorem width_ge {B : ℝ} (h : B < 2) : 0 ≤ widthSq B :=
  div_nonneg (sq_nonneg _) (by linarith)

theorem width_sum {B : ℝ} (hl : 5/3 ≤ B) (h : B < 2) :
    q₀ ≤ B+2*widthSq B := by
  unfold widthSq q₀
  rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ (by linarith : 0 < 4-B)]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ B-4/7 by linarith)]

theorem h_ratio (i : Bool) : s.h * s.ratio i = s.len i :=
  mul_div_cancel₀ _ s.h_pos.ne'

theorem w_ratio (i : Bool) : s.w i = s.h^2*s.ratio i := by
  rw [w,pow_two,mul_assoc,s.h_ratio]

variable {s} {i : Bool}

theorem Short.min_width (hs : s.Short i) (hp : F.Foot p) :
    widthSq (F.radiusSq p) ≤ s.h^2 := by
  rw [widthSq,div_le_iff₀ (by linarith [hp.small] : 0 < 4-F.radiusSq p)]
  have h := hs.c_adj hp
  rw [hs.c_eq hp] at h
  linarith only [h]

theorem Short.q_ratio (hs : s.Short i) (hp : F.Foot p) :
    s.q i = F.radiusSq p+s.h^2*(1+s.ratio i^2) := by
  rw [mul_add,mul_one,← mul_pow,s.h_ratio,hs.length_sq hp,hs.c_eq hp]
  ring

theorem cubic_algebra {x d t : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) (ht : 0 ≤ t) :
    d^2*(t^3-t) ≤ x*t*(x*(1+t^2)-2*d) := by
  have hu : 0 ≤ t*((x-d)^2 + (x-d)*(x+d)*t^2) :=
    mul_nonneg ht (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx)
        (add_nonneg (hd.trans hx) hd)) (sq_nonneg _)))
  linarith only [hu]

theorem Short.cubic (hs : s.Short i) (hp : F.Foot p) :
    widthSq (F.radiusSq p)^2*(s.ratio i^3-s.ratio i) ≤ s.term i := by
  apply (cubic_algebra (width_ge hp.small) (hs.min_width hp) (s.ratio_nonneg i)).trans
  rw [← s.w_ratio i,hs.term_eq]
  apply mul_le_mul_of_nonneg_left _ (s.w_nonneg i)
  unfold ell
  linarith only [width_sum (face_floor F p) hp.small,s.c_low,hs.q_ratio hp]

end Side
open Real
theorem AllShort.linear (h : AllShort F p) (hp : F.Foot p) (a b : ℝ)
    (hs : 0 ≤ a*(2*π - (Fintype.card (Side F p) : ℝ)*(2*b)))
    (hl : ∀ s : Side F p, ∀ i, a*(s.beta i-b) ≤ s.term i) : Balance F p := by
  have he : ∑ s : Side F p, ∑ i : Bool, a*(s.beta i-b) =
      a*(2*π - (Fintype.card (Side F p) : ℝ)*(2*b)) := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib,h.angles hp,Finset.sum_const,
      Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [← he] at hs
  exact hs.trans (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => hl s i)

end SpherePacking7.Fan
