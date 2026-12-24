module

public import SpherePacking7.FanAngular
public import SpherePacking7.FanShort

/-! Splitting an angular width at the foot on a side with a short endpoint. The geometry identities always retain the actual lengths. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


open Real

def ratio (b : Bool) := s.len b / s.h
def beta (b : Bool) := arctan (s.ratio b)
def z (b : Bool) := sin (s.beta b)
theorem len_nonneg (b : Bool) : 0 ≤ s.len b := abs_nonneg _
theorem ratio_nonneg (b : Bool) : 0 ≤ s.ratio b := div_nonneg (s.len_nonneg b) s.h_pos.le
theorem beta_nonneg (b : Bool) : 0 ≤ s.beta b := arctan_nonneg.mpr (s.ratio_nonneg b)
theorem beta_lt (b : Bool) : s.beta b < π/2 := arctan_lt_pi_div_two _
theorem z_nonneg (b : Bool) : 0 ≤ s.z b :=
  sin_nonneg_of_nonneg_of_le_pi (s.beta_nonneg b) (by linarith [s.beta_lt b,pi_pos])
theorem z_le (b : Bool) : s.z b ≤ 1 := sin_le_one _
theorem z_le_beta (b : Bool) : s.z b ≤ s.beta b := sin_le (s.beta_nonneg b)

theorem z_sq (b : Bool) : s.z b ^ 2 * (s.h^2 + s.len b ^ 2) = s.len b ^ 2 := by
  have hh := s.h_pos
  rw [z,beta,sin_arctan,div_pow,sq_sqrt (by positivity)]
  unfold ratio
  have ht : 0 < 1+(s.len b / s.h)^2 := by positivity
  rw [div_mul_eq_mul_div,div_eq_iff ht.ne']
  field_simp

variable {s} {b : Bool}

theorem Short.angle_eq (h : s.Short b) (hp : F.Foot p) :
    ∑ i : Bool, s.beta i = s.angle := by
  have he := h.bracket hp
  have hl : s.len false = -s.l := by
    change |s.l-s.m| = _
    rw [h.m_zero hp,sub_zero,abs_of_neg he.1]
  have hr : s.len true = s.r := by
    change |s.r-s.m| = _
    rw [h.m_zero hp,sub_zero,abs_of_pos he.2]
  rw [Fintype.sum_bool,beta,beta,angle,ratio,ratio,hl,hr,neg_div,arctan_neg,sub_eq_add_neg]

theorem Short.length_sq (h : s.Short b) (hp : F.Foot p) (i : Bool) :
    s.len i ^ 2 = s.q i - s.c := by
  change |s.tip i-s.m|^2 = _
  rw [h.m_zero hp,sub_zero,sq_abs,s.vertex hp,h.c_eq hp]
  ring

theorem Short.weight_sq (h : s.Short b) (hp : F.Foot p) (i : Bool) :
    s.w i ^ 2 = (s.c-F.radiusSq p)*(s.q i-s.c) := by
  rw [w,mul_pow,h.length_sq hp,h.c_eq hp]
  ring

theorem Short.z_link (h : s.Short b) (hp : F.Foot p) :
    s.z b ^ 2 * (s.q b-F.radiusSq p) = s.q b - s.c := by
  have hw := s.z_sq b
  rw [h.length_sq hp] at hw
  rwa [show s.h^2 + (s.q b-s.c) = s.q b-F.radiusSq p by linarith [h.c_eq hp]] at hw

theorem Short.term_eq (h : s.Short b) : s.term b = s.w b * ell s.c (s.q b) := by
  rw [term,cHat,qHat,min_eq_left ((s.cq b).trans (show s.q b ≤ H from le_of_lt h)),
    min_eq_left (show s.q b ≤ H from le_of_lt h)]

end Side
end SpherePacking7.Fan
