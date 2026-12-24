module

public import SpherePacking7.ControlSpot

/-! The piecewise price polynomial and its exact reduction on a closed angular sector. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical

variable {l : Layout} {p : Point} {a b t : Node} {x y u : ℝ} {j k s : ℕ}

def Sector (s j : ℕ) (u : ℝ) :=
  (if j = 7 then 1/2 ≤ u else u ≤ 1/2) ∧ (s = 0 → Bands j u)

def excess (l : Layout) (j : ℕ) (t : Node) :=
  if j = 7 then Node.sub l t (rat 1 2) else whole 0

theorem excess_ok (h : Sector s j u) (ht : Agree l p t u) :
    Agree l p (excess l j t) (max (u-1/2) 0) := by
  have hh := h.1
  unfold excess
  split <;> rename_i e
  · rw [ite_eq_left e] at hh
    rw [max_eq_left (sub_nonneg.mpr hh)]
    exact ht.sub (by simpa using rat_ok l p 1 (d:=2) (by decide))
  · rw [ite_eq_right e] at hh
    rw [max_eq_right (sub_nonpos.mpr hh)]
    exact constant_zero _ _

def rate : Family → Node :=
  ![rat 10728844546931 (10^17),rat 1138490672993 (10^17),rat 2400645909 (2*10^16)]

theorem rate_ok (l : Layout) (p : Point) (f : Family) :
    Agree l p (rate f) (price f) := by
  fin_cases f
  · have q := rat_ok l p 10728844546931 (d:=10^17) (by decide)
    norm_num [rate,price] at q ⊢
    exact q
  · have q := rat_ok l p 1138490672993 (d:=10^17) (by decide)
    norm_num [rate,price] at q ⊢
    exact q
  · have q := rat_ok l p 2400645909 (d:=2*10^16) (by decide)
    norm_num [rate,price] at q ⊢
    exact q

def fee (l : Layout) (f : Family) (j : ℕ) (t : Node) :=
  Node.add l ((rate f).mul (excess l j t))
    (if f = 0 then (rat 126622183 (10^17)).mul (prof₀ l j t) else whole 0)

theorem fee_ok {f : Family} (hs : s ≤ f.val) (h : Sector s j u) (ht : Agree l p t u) :
    Agree l p (fee l f j t) (toll f u) := by
  unfold fee toll
  apply ((rate_ok _ _ f).mul (excess_ok h ht)).add
  split
  · next hf =>
      subst f
      have hz : s = 0 := Nat.eq_zero_of_le_zero hs
      have q := rat_ok l p 126622183 (d:=10^17) (by decide)
      norm_num at q
      exact Agree.mul (by norm_num [bump]; exact q)
        (prof₀_ok (h.2 hz) ht)
  · exact constant_zero _ _

def avg (l : Layout) (a b t : Node) := (Node.add l (Node.add l a b) t).divide 3

theorem avg_ok (ha : Agree l p a x) (hb : Agree l p b y) (ht : Agree l p t u) :
    Agree l p (avg l a b t) ((x+y+u)/3) := by
  simpa only [Nat.cast_ofNat,avg] using ((ha.add hb).add ht).divide (d:=3) (by decide)

end SpherePacking7.Control
