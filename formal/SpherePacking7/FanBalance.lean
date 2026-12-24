module

public import SpherePacking7.FanEnvelope
public import SpherePacking7.FanAngles
public import SpherePacking7.FanWidth

/-! The planar estimate, including non-simple Voronoi faces, followed by the exterior volume estimate for every saturated packing. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Real

variable {C : Cell} {F : Face C 2} {p : E 2}

theorem AllShort.few (h : AllShort F p) (hp : F.Foot p)
    (hk : Fintype.card (Side F p) ≤ 4) : Balance F p := by
  let d := Side.widthSq (F.radiusSq p)
  apply h.linear hp (4*d^2) (π/4)
  · have ht : (Fintype.card (Side F p) : ℝ) ≤ 4 := by exact_mod_cast hk
    apply mul_nonneg (by positivity)
    linarith only [mul_le_mul_of_nonneg_right ht pi_pos.le]
  intro s i
  have ha : 4*(s.beta i-π/4) ≤ s.ratio i^3-s.ratio i :=
    arctan_support (s.ratio_nonneg i)
  apply le_trans _ ((h s i).cubic hp)
  change 4*d^2*(s.beta i-π/4) ≤ d^2*(s.ratio i^3-s.ratio i)
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg d)]

theorem AllShort.many (h : AllShort F p) (hp : F.Foot p) (hb : F.radiusSq p ≤ 27/16)
    (hk : 5 ≤ Fintype.card (Side F p)) : Balance F p := by
  apply h.linear hp (-(cos (π/5))/100) (π/5)
  · have ht : (5:ℝ) ≤ Fintype.card (Side F p) := by exact_mod_cast hk
    have hc : 0 ≤ cos (π/5) := cos_nonneg_of_mem_Icc (by constructor <;> linarith [pi_pos])
    apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    linarith only [mul_le_mul_of_nonneg_right ht pi_pos.le]
  intro s i
  apply le_trans _ ((h s i).sine_cost hp hb)
  have ha := sin_support (s.beta_nonneg i) (y:=π/5) (by positivity)
    (by linarith [s.beta_lt i,pi_pos]) (by linarith [pi_pos])
  unfold Side.z
  linarith only [ha,fifth_bound]

theorem balance (hp : F.Apex p) : Balance F p := by
  rcases dichotomy hp with h|⟨hf,hb,h⟩
  · exact h
  rcases le_or_gt (Fintype.card (Side F p)) 4 with hk|hk
  · exact h.few hf hk
  exact h.many hf hb hk

theorem planar (C : Cell) : Planar C := by
  intro F
  by_cases h : F.region.Nonempty
  · obtain ⟨p,hp⟩ := F.apex_exists h
    exact (balance hp).good hp
  exact F.empty_good h

theorem exterior_bound {X : Set Space} (hX : IsPacking X) (hs : Saturated X)
    (x : Space) (hx : x ∈ X) :
    Fext * volume.real (vor X x) ≤ volume.real (vor X x \ ball x R) :=
  (planar ⟨X,x,hX,hs,hx⟩).exterior

end SpherePacking7.Fan
