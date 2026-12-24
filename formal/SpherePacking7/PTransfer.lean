module

public import SpherePacking7.PSeed
public import SpherePacking7.PLeaf

/-! Identification of the opposite-edge bucket, the transfer polynomial and the legality polynomial at an actual triple of centers. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control

noncomputable def bucket (v : ℝ) := if v < E₄ then (shell v).val else 4

variable {l : Layout} {p : Point} {a b c : Node} {x y u : ℝ} {k : ℕ}

theorem widthN_ok (ha : Agree l p a x) (hb : Agree l p b y) (hc : Agree l p c u) :
    Agree l p (widthN l a b c) (width x y u) := by
  have h := ((ha.pow 2).add (hb.pow 2)).sub (((hc.mul ha).mul hb).smul 2)
  push_cast at h
  simpa only [widthN,width,squareSum,mul_assoc] using h

theorem legal_ok (ha : Agree l p a x) (hb : Agree l p b y) (hc : Agree l p c u) :
    Agree l p (legal l k a b c) (width x y u - edge k^2) := by
  have hh := rat_ok l p (edgeF k).n (edgeF k).hd
  have he : edge k = ((edgeF k).n:ℝ)/(edgeF k).d := by simp [edge,Frac.real,Frac.view]
  rw [he]
  exact (widthN_ok ha hb hc).sub (hh.pow 2)

noncomputable def valueH (s r : Shell) (k : ℕ) (x y u : ℝ) :=
  let v := transfer s r k
  ((v.1:ℝ) + v.2 * (x^2+y^2-2*width x y u))/10^14

theorem adjustH_ok (s r : Shell) (k : ℕ)
    (ha : Agree l p a x) (hb : Agree l p b y) (hc : Agree l p c u) :
    Agree l p (adjustH l s r k a b c) (valueH s r k x y u) := by
  have h := ((ha.pow 2).add (hb.pow 2)).sub ((widthN_ok ha hb hc).smul 2)
  have g := ((whole_ok l p (transfer s r k).1).add
    (h.smul (transfer s r k).2)).divide (d:=10^14) (by decide)
  norm_num [valueH,adjustH,squareSum] at g ⊢
  exact g

theorem valueH_eq {o i j : Space} (hi : dist o i < E₄) (hj : dist o j < E₄) :
    valueH (shell (dist o i)) (shell (dist o j)) (bucket (dist i j))
      (dist o i) (dist o j) (cosine o i j) = triH o i j := by
  unfold triH Redistribution.H valueH
  rw [width_eq]
  by_cases h : dist i j < E₄
  · simp only [bucket,ite_eq_left h,transfer,dite_eq_left (shell (dist i j)).isLt,Fin.eta,
      ite_eq_left (show dist o i < E₄ ∧ dist o j < E₄ ∧ dist i j < E₄ from ⟨hi,hj,h⟩)]
    rfl
  · simp [bucket,h,transfer]

theorem expr_ok {o i j : Space} {a' b' : Node} {n : ℕ}
    (hi : dist o i < E₄) (hj : dist o j < E₄)
    (ha : Agree l p a (dist o i)) (hb : Agree l p b (dist o j))
    (hc : Agree l p c (cosine o i j))
    (hv : Agree l p a' (R140.node (shell (dist o i)) (dist o i)))
    (hw : Agree l p b' (R140.node (shell (dist o j)) (dist o j)))
    (hs : Sector (shell (dist o j)).val n (cosine o i j)) :
    Agree l p (Node.sub l (pairN l (shell (dist o i)) (shell (dist o j)) n a' b' c)
      (adjustH l (shell (dist o i)) (shell (dist o j)) (bucket (dist i j)) a b c))
      (R140.cost₂ o i j - triH o i j) := by
  rw [← valueH_eq hi hj]
  exact (pairN_ok hv hw hc hs).sub (adjustH_ok _ _ _ ha hb hc)

end SpherePacking7.PCheck
