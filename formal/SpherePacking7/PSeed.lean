module

public import SpherePacking7.PCheck
public import SpherePacking7.ControlPair

/-! Exact polynomials at the 71 roots, including both the redistribution polynomial and the legality inequality. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control R140

def transfer (s r : Shell) (k : ℕ) : ℤ × ℤ :=
  if h : k < 4 then Redistribution.coeff s r ⟨k,h⟩ else (0,0)

def squareSum (l : Layout) (x y : Node) := Node.add l (x.pow 2) (y.pow 2)
def widthN (l : Layout) (x y z : Node) :=
  Node.sub l (squareSum l x y) (((z.mul x).mul y).smul 2)
def adjustH (l : Layout) (s r : Shell) (k : ℕ) (x y z : Node) :=
  let c := transfer s r k
  let v := Node.sub l (squareSum l x y) ((widthN l x y z).smul 2)
  (Node.add l (whole c.1) (v.smul c.2)).divide (10^14)

def expr (l : Layout) (s r : Shell) (k j : ℕ) (x y z : Node) :=
  Node.sub l (pairN l s r j (lerp l dx (-1) 1 1) (lerp l dy (-1) 1 1) z)
    (adjustH l s r k x y z)

def legal (l : Layout) (k : ℕ) (x y z : Node) :=
  Node.sub l (widthN l x y z) ((rat (edgeF k).n (edgeF k).d).pow 2)

def seed (s r : Shell) (k j : ℕ) (d : Dim) (w : ℕ) (t : Job) : Bool :=
  let l := (⟨d,w⟩:Layout)
  let x := TCheck.coord l dx t.box.x
  let y := TCheck.coord l dy t.box.y
  let z := TCheck.coord l dz t.box.z
  check l bits t.m bias factor (expr l s r k j x y z) &&
    check l bits t.g bias factor (legal l k x y z)

end SpherePacking7.PCheck
