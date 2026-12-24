module

public import SpherePacking7.ControlTriple
public import SpherePacking7.BoxTree
public import SpherePacking7.TripleData

/-! Top-level certificates for the triple inequality. The two packed words are upper approximations, each justified independently in the kernel. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Control Net Packed
open scoped Classical

def bits : ℕ := 126
def bias : ℕ := 2^94
def factor : ℕ := 2^80

def rank (s : ℕ) : ℕ := if s = 2 then 6 else 10
def dim (s : ℕ) : Dim := ⟨rank s, rank s, rank s⟩
def layout (s w : ℕ) : Layout := ⟨dim s,w⟩

def seg : ℕ → ℕ → Span
  | 0,0 => ⟨-5,-3,5⟩
  | 0,1 => ⟨-3,-2,5⟩
  | 0,2 => ⟨-4,-1,10⟩
  | 0,3 => ⟨-5,-2,50⟩
  | 0,4 => ⟨-1,0,25⟩
  | 0,5 => ⟨0,1,20⟩
  | 0,6 => ⟨1,10,20⟩
  | 0,_ => ⟨160801,161602,321602⟩
  | _,0 => ⟨-2,1,2⟩
  | 1,_ => ⟨11449,12898,22898⟩
  | _,_ => ⟨221841,283682,443682⟩

def tag (s i : ℕ) := if s = 0 then i else 7*i
def top (s i j k : ℕ) : Box := ⟨seg s i, seg s j, seg s k⟩
def job (s i j k m g : ℕ) : Job := ⟨top s i j k,m,g⟩

def coord (l : Layout) (d : Dim) (v : Span) := lerp l d v.a v.b v.d

def gExpr (l : Layout) (x y z : Node) :=
  Node.sub l (Node.add l (whole 1) (((x.mul y).mul z).smul 2))
    (Node.add l (Node.add l (x.pow 2) (y.pow 2)) (z.pow 2))

def start (s i j k w m g : ℕ) : Bool :=
  let l := layout s w
  let x := coord l dx (seg s i)
  let y := coord l dy (seg s j)
  let z := coord l dz (seg s k)
  check l bits m bias factor (triExpr l s (tag s i) (tag s j) (tag s k) x y z) &&
    check l bits g bias factor (gExpr l x y z)

theorem gExpr_ok {l : Layout} {p : Point} {x y z : Node} {a b c : ℝ}
    (hx : Agree l p x a) (hy : Agree l p y b) (hz : Agree l p z c) :
    Agree l p (gExpr l x y z) (Triple.determinant a b c) := by
  have H := ((constant_one l p).add (((hx.mul hy).mul hz).smul 2)).sub
    (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2))
  unfold gExpr
  refine Eq.mp (congrArg (Agree l p _) ?_) H
  unfold Triple.determinant Slice.det₃
  push_cast
  ring

end SpherePacking7.TCheck
