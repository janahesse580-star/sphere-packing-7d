module

public import SpherePacking7.ControlNode

/-! Entry test for every root box. The proposed packed coefficients may be rounded, so the comparison is one-sided. Both the field bound and the error polynomial are checked. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

def majorizes (l : Layout) (b m : ℕ) (s : Node) : Bool :=
  fits b (size l.d) m && decide (fitsDim s.deg l.d) &&
    (let y := s.promote l l.d
     decide (s.den * maxMass l.d b + y.mass < 2^l.bits) &&
       clean l.bits (size l.d) ((s.den : ℤ)*word l b m + (-1)*y.num))

def adjust (l : Layout) (offset scale : ℕ) (s : Node) :=
  Node.add l (whole offset) (s.smul scale)

def check (l : Layout) (b m offset scale : ℕ) (s : Node) :=
  majorizes l b m (adjust l offset scale s)

variable {l : Layout} {b m offset scale : ℕ} {s : Node} {p : Point} {x : ℝ}

theorem majorizes_sound (hm : majorizes l b m s) (hp : Inside p) (h : Agree l p s x) :
    Tame b m ∧ x ≤ val l.d b m p := by
  simp only [majorizes,Bool.and_eq_true,decide_eq_true_eq] at hm
  have ht := fits_sound hm.1.1
  refine ⟨ht,?_⟩
  have hv := (net_terms l p ht).smul s.den
  have he := (h.2.lift hm.1.2).smul (-1)
  have hs := hv.add he
  simp only [Int.cast_natCast,Int.natAbs_natCast,Int.natAbs_neg,Int.natAbs_one,one_mul,
    Int.cast_neg,Int.cast_one,neg_one_mul ((s.den:ℝ)*x)] at hs
  have hu := hs.nonneg hp hm.2.1 hm.2.2
  have hd : 0 < (s.den:ℝ) := by exact_mod_cast h.1
  apply (mul_le_mul_iff_right₀ hd).mp
  linarith only [hu]

theorem check_sound (hm : check l b m offset scale s) (hp : Inside p) (h : Agree l p s x) :
    Tame b m ∧ (offset:ℝ) + scale*x ≤ val l.d b m p := by
  have hh := (whole_ok l p offset).add (h.smul scale)
  rw [Int.cast_natCast,Int.cast_natCast] at hh
  exact majorizes_sound hm hp hh

end SpherePacking7.Control
