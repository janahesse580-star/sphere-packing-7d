module

public import SpherePacking7.FanSides

/-! The incidence geometry near a short endpoint. On its entire side the foot is interior and the chosen coordinate is zero there. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


theorem face_radius (t : ℝ) :
    s.face.radiusSq (line t) = F.radiusSq (s.point t) := rfl

theorem point_radius (hp : F.Foot p) (t : ℝ) :
    s.face.radiusSq (line t) = F.radiusSq p + (s.h^2+t^2) := by
  rw [s.face_radius,hp.sq (s.point t),s.sq_point]

theorem c_eq : s.c = s.face.radiusSq (line s.m) := rfl

theorem q_eq (b : Bool) : s.q b = s.face.radiusSq (line (s.tip b)) := rfl

theorem tip_upper (b : Bool) : s.c ≤ s.q b := s.cq b

theorem vertex (hp : F.Foot p) (b : Bool) :
    s.q b = F.radiusSq p + (s.h^2 + (s.tip b)^2) := by
  rw [s.q_eq,s.point_radius hp]

theorem tip_fresh (b : Bool) : ¬ s.face.Interior (line (s.tip b)) := s.seg.tip_boundary b

variable {s} {b : Bool}

theorem Low.short (h : s.Low b) : s.Short b :=
  lt_trans h (show q₀ < H by norm_num [q₀,H])

theorem Short.lt (h : s.Short b) : s.q b < 2 :=
  lt_trans h (show H < 2 by norm_num [H])

theorem Short.foot (h : s.Short b) (hp : F.Apex p) : F.Foot p :=
  hp.foot (z:=s.point (s.tip b)) h.lt

theorem Short.edgeFoot (h : s.Short b) : s.face.Foot (line s.m) :=
  s.seg.apex.foot (z:=line (s.tip b)) h.lt

theorem Short.m_zero (h : s.Short b) (hp : F.Foot p) : s.m = 0 := by
  have he := h.edgeFoot.sq (line 0)
  rw [s.point_radius hp 0,s.point_radius hp s.m,line_dist,sq_abs] at he
  nlinarith

theorem Short.bracket (h : s.Short b) (hp : F.Foot p) : s.l < 0 ∧ 0 < s.r := by
  have hi := h.edgeFoot.inside
  rw [h.m_zero hp] at hi
  have hl := s.lm
  have hr := s.mr
  rw [h.m_zero hp] at hl hr
  constructor
  · exact hl.lt_of_ne fun he => s.tip_fresh false
      (by rw [show s.tip false = s.l from rfl,he]; exact hi)
  · exact hr.lt_of_ne fun he => s.tip_fresh true
      (by rw [show s.tip true = s.r from rfl,← he]; exact hi)

theorem Short.c_eq (h : s.Short b) (hp : F.Foot p) : s.c = F.radiusSq p + s.h^2 := by
  rw [s.c_eq,s.point_radius hp,h.m_zero hp]
  ring

theorem Short.c_hi (h : s.Short b) : s.c ≤ 4-4/s.q b := by
  have hq : 0 < s.q b := by linarith [s.q_low b]
  rw [le_sub_comm,div_le_iff₀ hq]
  exact s.seg.adjacent b h.lt

theorem Short.c_adj (_h : s.Short b) (hp : F.Foot p) :
    4 ≤ (4-F.radiusSq p)*s.c := by
  rw [s.c_eq,s.face_radius]
  exact hp.next s.mem (score_wall p s.ne _)

theorem Low.face_le (h : s.Low b) (hp : F.Foot p) : F.radiusSq p ≤ 27/16 := by
  have hj : s.c ≤ 64/37 := by
    apply h.short.c_hi.trans
    rw [sub_le_comm,le_div_iff₀ (show 0 < s.q b by linarith [s.q_low b])]
    have hv : s.q b < 37/21 := h
    linarith
  have hh := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4-F.radiusSq p by linarith [hp.small])
  linarith [h.short.c_adj hp]

end Side
end SpherePacking7.Fan
