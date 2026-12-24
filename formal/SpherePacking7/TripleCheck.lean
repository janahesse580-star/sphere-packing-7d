module

public import SpherePacking7.TripleFast
public import SpherePacking7.PackedDual

/-! The seven kinds of leaf. An input tree proposes a label and any small multipliers or threshold. It cannot set an inequality or a geometric bound. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Control Net Packed
open scoped Classical

inductive Mark where
  | left
  | right
  | infeasible
  | empty
  | price (u v : ℕ)
  | coarse (v : ℕ)
  | fine (v : ℕ)

def limit (s : ℕ) (z : Job) (v : ℕ) :=
  decide (v ≤ bias) && below bits (size (dim s)) z.m (bias-v)

def test (s : ℕ) (z : Job) : Mark → Bool
  | .left => Frac.lt (Fast.hi z.box.y) (Fast.lo z.box.x)
  | .right => Frac.lt (Fast.hi z.box.z) (Fast.lo z.box.y)
  | .infeasible => below bits (size (dim s)) z.g (bias-1)
  | .empty => below bits (size (dim s)) z.m bias && Fast.trivialBox s z.box
  | .price u v => decide (0 < u) &&
      dual (dim s) bits (2^96-1) z.m z.g u v ((u+v)*bias) && Fast.trivialBox s z.box
  | .coarse v => limit s z v && Frac.le 0 (Fast.space s z.box) &&
      Fast.compareQ z.box v ((Fast.space s z.box)^5)
  | .fine v => limit s z v && Frac.le 0 (Fast.alpha s z.box) &&
      Fast.compareQ z.box v (Fast.refined s z.box)

def inspectTree (s : ℕ) (j : Job) (t : Net.Tree Mark) := verify (dim s) bits (test s) j t

def step (s : ℕ) (a : Net.Axis) (q : Bool) (z : Job) := child (dim s) bits z a q

end SpherePacking7.TCheck
