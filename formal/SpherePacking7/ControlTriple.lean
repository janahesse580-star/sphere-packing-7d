module

public import SpherePacking7.ControlToll
public import SpherePacking7.Box

/-! From R140.chargeT to the exact three-variable polynomial used on each top-level box. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical

variable {l : Layout} {p : Point} {a b t : Node} {x y u : ℝ} {j k i s : ℕ}

noncomputable def tri (s : ℕ) (x y u : ℝ) :=
  (if s = 0 then starT x y u else 0) +
    ∑ f : Family, if s ≤ f.val then layerT f x y u - priceTriple f x y u else 0

noncomputable def ring₃ (d e r : ℝ) := max (shell d).val (max (shell e).val (shell r).val)

theorem charge_eq (d e r x y u : ℝ) :
    chargeT d e r x y u = tri (ring₃ d e r) x y u := by
  have h : ring₃ d e r = 0 ↔ shell d = 0 ∧ shell e = 0 ∧ shell r = 0 := by
    unfold ring₃
    simp only [← Nat.le_zero, max_le_iff, Fin.ext_iff, Fin.val_zero]
  simp only [chargeT,star₃,pay₃,zero_add,tri,h]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by simp only [ring₃, max_le_iff]

theorem tri_swap (s : ℕ) (x y u : ℝ) : tri s x y u = tri s y x u := by
  unfold tri
  congr 1
  · split
    · rw [starT,mean_six localK_symm,mean_six localK_symm]
      ring
    · rfl
  · apply Finset.sum_congr rfl
    intro f _
    split
    · rw [layerT,mean_six (anchor_symm f),mean_six (anchor_symm f)]
      unfold priceTriple
      ring
    · rfl

theorem tri_turn (s : ℕ) (x y u : ℝ) : tri s x y u = tri s y u x := by
  unfold tri
  congr 1
  · split
    · unfold starT mean3
      ring
    · rfl
  · apply Finset.sum_congr rfl
    intro f _
    split
    · unfold layerT mean3 priceTriple
      ring
    · rfl

def perLayer (l : Layout) (f : Family) (j k i : ℕ) (a b t : Node) :=
  Node.sub l (avg l (anc l f a b t) (anc l f b t a) (anc l f t a b))
    (Node.add l (Node.add l (fee l f j a) (fee l f k b)) (fee l f i t))

def triExpr (l : Layout) (s j k i : ℕ) (a b t : Node) : Node :=
  Node.add l (if s = 0 then avg l (locK l j k a b t) (locK l k i b t a)
    (locK l i j t a b) else whole 0)
    (addAll l 3 fun f => if s ≤ f.val then perLayer l f j k i a b t else whole 0)

theorem triExpr_ok (hj : Sector s j x) (hk : Sector s k y) (hi : Sector s i u)
    (ha : Agree l p a x) (hb : Agree l p b y) (ht : Agree l p t u) :
    Agree l p (triExpr l s j k i a b t) (tri s x y u) := by
  unfold triExpr tri
  apply Agree.add
  · split
    · next hs =>
        exact avg_ok (locK_ok (hj.2 hs) (hk.2 hs) ha hb ht)
          (locK_ok (hk.2 hs) (hi.2 hs) hb ht ha)
          (locK_ok (hi.2 hs) (hj.2 hs) ht ha hb)
    · exact constant_zero _ _
  · apply addAll_ok
    intro f
    split
    · next hs =>
        exact (avg_ok (anc_ok f ha hb ht) (anc_ok f hb ht ha) (anc_ok f ht ha hb)).sub
          (((fee_ok hs hj ha).add (fee_ok hs hk hb)).add (fee_ok hs hi ht))
    · exact constant_zero _ _

end SpherePacking7.Control
