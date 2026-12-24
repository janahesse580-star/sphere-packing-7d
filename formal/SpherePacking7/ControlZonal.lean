module

public import SpherePacking7.ControlSum

/-! Exact rational recurrence for zonal kernels, including the projected inner product kernel. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical

variable {l : Layout} {p : Point} {a b t s : Node} {x y u v : ℝ}

def zone (l : Layout) (n : ℕ) (t s : Node) : ℕ → Node
  | 0 => whole 1
  | 1 => t
  | j+2 => (Node.sub l ((t.mul (zone l n t s (j+1))).smul (n+2*j:ℕ))
      ((s.mul (zone l n t s j)).smul (j+1:ℕ))).divide (n+j-1)

theorem zone_ok {n : ℕ} (hn : 3 ≤ n) (ht : Agree l p t u) (hs : Agree l p s v)
    (j : ℕ) : Agree l p (zone l n t s j) (gegen n u v j) := by
  induction j using Nat.twoStepInduction with
  | zero => rw [zone,gegen]; exact constant_one l p
  | one => rw [zone,gegen]; exact ht
  | more j h g =>
    rw [zone,gegen]
    have e := (((ht.mul g).smul (n+2*j:ℕ)).sub
      ((hs.mul h).smul (j+1:ℕ))).divide (d:=n+j-1) (by omega)
    refine Eq.mp (congrArg (Agree l p _) ?_) e
    unfold c d
    rw [Nat.cast_sub (by omega : 1 ≤ n+j)]
    push_cast
    rw [show (n:ℝ) + (j+1) - 2 = n+j-1 by ring]
    ring

def leg (l : Layout) (n j : ℕ) (a : Node) := zone l n a (whole 1) j

theorem leg_ok {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (ha : Agree l p a x) :
    Agree l p (leg l n j a) (P n j x) :=
  zone_ok hn ha (constant_one _ _) j

def projectedK (l : Layout) (j : ℕ) (a b t : Node) :=
  zone l 6 (Node.sub l t (a.mul b))
    ((Node.sub l (whole 1) (a.pow 2)).mul (Node.sub l (whole 1) (b.pow 2))) j

theorem projectedK_ok (j : ℕ) (ha : Agree l p a x) (hb : Agree l p b y)
    (ht : Agree l p t u) :
    Agree l p (projectedK l j a b t) (W j x y u) :=
  zone_ok (n:=6) (by decide) (ht.sub (ha.mul hb))
    (((constant_one _ _).sub (ha.pow 2)).mul ((constant_one _ _).sub (hb.pow 2))) j

def anc (l : Layout) (f : Family) (a b t : Node) :=
  addAll l (width f) fun j => (projectedK l j.val a b t).mul
    (matrix l (B f j) (fun i => leg l 3 i.val a) fun i => leg l 3 i.val b)

theorem anc_ok (f : Family) (ha : Agree l p a x) (hb : Agree l p b y)
    (ht : Agree l p t u) :
    Agree l p (anc l f a b t) (anchor f x y u) :=
  addAll_ok fun j => (projectedK_ok j.val ha hb ht).mul
    (matrix_ok (B f j) (fun i => leg_ok (n:=3) (by decide) i.val ha)
      fun i => leg_ok (n:=3) (by decide) i.val hb)

end SpherePacking7.Control
