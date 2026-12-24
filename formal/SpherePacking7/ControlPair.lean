module

public import SpherePacking7.ControlTriple

/-! Node expressions for the radial basis and the pair component of the angular energy. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical


variable {l : Layout} {p : Point} {a b t : Node} {x y u : ℝ} {j : ℕ}

def phiN (l : Layout) (s : Shell) (a : Node) (i : Fin 14) :=
  if off s ≤ i.val ∧ i.val < off s + len s then leg l 3 (i.val-off s) a else whole 0

theorem phiN_ok {s : Shell} (ha : Agree l p a (node s x)) (i : Fin 14) :
    Agree l p (phiN l s a i) (phiAt s x i) := by
  unfold phiN phiAt
  split
  · exact leg_ok (by decide) _ ha
  · exact constant_zero _ _

def kN (l : Layout) (s r : Shell) (a b t : Node) :=
  addAll l 15 fun w => (leg l 7 w.val t).mul (matrix l (A w) (phiN l s a) (phiN l r b))

theorem kN_ok (ha : Agree l p a (node (shell x) x))
    (hb : Agree l p b (node (shell y) y)) (ht : Agree l p t u) :
    Agree l p (kN l (shell x) (shell y) a b t) (K₂ x y u) := by
  unfold kN K₂ phi
  exact addAll_ok fun w => (leg_ok (by decide) w.val ht).mul
    (matrix_ok (A w) (phiN_ok ha) (phiN_ok hb))

def starN (l : Layout) (j : ℕ) (t : Node) :=
  (Node.add l ((firstRow l M0 (localized l j t)).smul 2)
    (locK l j j t t (whole 1))).divide 3

theorem starN_ok (hj : Bands j u) (ht : Agree l p t u) :
    Agree l p (starN l j t) (starP u) := by
  have hh := (((firstRow_ok M0 (localized_ok hj ht)).smul 2).add
    (locK_ok hj hj ht ht (constant_one l p))).divide (d:=3) (by decide)
  push_cast at hh
  exact hh

def ancLinN (l : Layout) (f : Family) (t : Node) :=
  firstRow l (Bplus f) (fun i => leg l 3 i.val t)

theorem ancLinN_ok (f : Family) (ht : Agree l p t u) :
    Agree l p (ancLinN l f t) (anchorLin f u) :=
  firstRow_ok (Bplus f) fun i => leg_ok (by decide) i.val ht

def layerN (l : Layout) (f : Family) (t : Node) :=
  Node.add l (avg l (anc l f (whole 1) t t) (anc l f t t (whole 1)) (anc l f t (whole 1) t))
    ((rat 2 3).mul (ancLinN l f t))

theorem layerN_ok (f : Family) (ht : Agree l p t u) :
    Agree l p (layerN l f t) (layerP f u) := by
  have ho := constant_one l p
  have h : Agree l p (rat 2 3) (2/3) := by
    simpa using rat_ok l p 2 (d:=3) (by decide)
  exact (avg_ok (anc_ok f ho ht ht) (anc_ok f ht ht ho) (anc_ok f ht ho ht)).add
    (h.mul (ancLinN_ok f ht))

def pairFee (l : Layout) (f : Family) (j : ℕ) (t : Node) :=
  (fee l f j t).smul ((quota f:ℤ)-2)

theorem pairFee_ok {f : Family} {s : ℕ} (hs : s ≤ f.val) (h : Sector s j u)
    (ht : Agree l p t u) : Agree l p (pairFee l f j t) (pricePair f u) := by
  have h' := (fee_ok hs h ht).smul ((quota f:ℤ)-2)
  push_cast at h'
  exact h'

def pairN (l : Layout) (s r : Shell) (j : ℕ) (a b t : Node) :=
  Node.add l (Node.add l (kN l s r a b t)
    (if s = 0 ∧ r = 0 then starN l j t else whole 0))
    (addAll l 3 fun f =>
      if s.val ≤ f.val ∧ r.val ≤ f.val then
        Node.add l (layerN l f t) (pairFee l f j t) else whole 0)

theorem pairN_ok (ha : Agree l p a (node (shell x) x))
    (hb : Agree l p b (node (shell y) y)) (ht : Agree l p t u)
    (hj : Sector (shell y).val j u) :
    Agree l p (pairN l (shell x) (shell y) j a b t) (chargeP x y u) := by
  unfold pairN chargeP star₂ pay₂
  apply Agree.add
  · apply (kN_ok ha hb ht).add
    split
    · next hs => exact starN_ok (hj.2 (by rw [hs.2];rfl)) ht
    · exact constant_zero _ _
  · apply addAll_ok
    intro f
    split
    · next hs => exact (layerN_ok f ht).add (pairFee_ok hs.2 hj ht)
    · exact constant_zero _ _

end SpherePacking7.Control
