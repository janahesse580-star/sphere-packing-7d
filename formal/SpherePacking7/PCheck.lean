module

public import SpherePacking7.PPass
public import SpherePacking7.PackedDual

/-! Five independently checked leaf types for the pair inequality. The endpoint test only discards a box after proving the opposite side is too long. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open TCheck.Fast

def edgeF : ℕ → Frac
  | 0 => 2
  | 1 => 401/200
  | 2 => 107/50
  | 3 => 471/200
  | _ => 1273/500

def widthF (x y z : Frac) := x^2+y^2-2*z*x*y

def away (k : ℕ) (B : Box) :=
  decide (k < 4) && Frac.le 2 (lo B.x) && Frac.le 2 (lo B.y) &&
  Frac.le (hi B.z * hi B.x) 2 && Frac.le (hi B.z * hi B.y) 2 &&
  Frac.lt (edgeF (k+1)^2) (widthF (lo B.x) (lo B.y) (hi B.z))

inductive Mark where
  | zero
  | dual (u v : ℕ)
  | infeasible
  | outside
  | affine (n c e : ℕ) (l : Net.Line) (u v : ℕ)

def test (d : Dim) (k : ℕ) (j : Job) : Mark → Bool
  | .zero => below bits (size d) j.m bias
  | .dual u v => decide (0 < u) && Net.dual d bits (2^96-1) j.m j.g u v ((u+v)*bias)
  | .infeasible => below bits (size d) j.g (bias-1)
  | .outside => away k j.box
  | .affine n c e l u v =>
    decide (0 < u) && lineTest d bits (2^96-1) j.m j.g u v (l.price u v bias) &&
      testPlane d j.box (reference j.box n c e) l

def inspectTree (d : Dim) (k : ℕ) (j : Job) (t : Net.Tree Mark) :=
  verify d bits (test d k) j t

def step (d : Dim) (a : Net.Axis) (q : Bool) (z : Job) := child d bits z a q

def Checked (d : Dim) (k : ℕ) (z : Job) :=
  ∀ P : Target, (∀ j c, test d k j c → Proved d bits j P) → Proved d bits z P

variable {d : Dim} {k : ℕ} {j : Job}

theorem Checked.tree (t : Net.Tree Mark) (h : inspectTree d k j t) : Checked d k j := by
  intro P hP
  exact verify_sound hP t h

theorem Checked.split (a : Net.Axis) (h₀ : Checked d k (step d a false j))
    (h₁ : Checked d k (step d a true j)) : Checked d k j := by
  intro P hP
  exact fork a (h₀ P hP) (h₁ P hP)

end SpherePacking7.PCheck
