module

public import SpherePacking7.TripleSeed

/-! Exact rational tests for an angular box. These are ordinary definitions over ℚ, reduced by the Lean kernel. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Control Net Packed
open scoped Classical

def lo (v : Span) : ℚ := v.a / v.d
def hi (v : Span) : ℚ := v.b / v.d

def pos (v : Span) := max (lo v-1/2) 0
def neg (v : Span) := max (1/2-hi v) 0
def dev (v : Span) := max |lo v-1/2| |hi v-1/2|

def ps (B : Box) := pos B.x + pos B.y + pos B.z
def ns (B : Box) := neg B.x + neg B.y + neg B.z
def upper (B : Box) := (hi B.x-1/2) + (hi B.y-1/2) + (hi B.z-1/2)
def lengthSq (B : Box) := 6 + 2*upper B
def widthBound (B : Box) := 1/2 + dev B.x + dev B.y + dev B.z

def gap (s : ℕ) : ℚ := if s = 0 then 0 else if s = 1 then 1/400 else 7/100
def smallest (B : Box) := min (pos B.x) (min (pos B.y) (pos B.z))
def largest (B : Box) := max (pos B.x) (max (pos B.y) (pos B.z))
def radial (s : ℕ) (B : Box) :=
  max (ps B) (max (2*largest B) (gap s + 2*smallest B))

def space (s : ℕ) (B : Box) :=
  min (3/25 - (ps B + ns B)/2) (3/25 + upper B/2 - radial s B)
def margin (s : ℕ) (B : Box) := max (ns B) (radial s B - upper B)
def alpha (s : ℕ) (B : Box) := space s B - margin s B ^ 2 / lengthSq B
def beta (s : ℕ) (B : Box) := 1 + 2*margin s B / lengthSq B

def detQ (a b c : ℚ) := 1 + 2*a*b*c - a^2 - b^2 - c^2
def rowMin (B : Box) (a b : ℚ) := min (detQ a b (lo B.z)) (detQ a b (hi B.z))
def planeMin (B : Box) (a : ℚ) := min (rowMin B a (lo B.y)) (rowMin B a (hi B.y))
def minor (B : Box) := min (planeMin B (lo B.x)) (planeMin B (hi B.x))

def rebateQ (w : ℚ) :=
  let y := w/(1+2*w)
  (10-5*y+y^2)/(1+2*w)

def shapeQ (a b r l : ℚ) :=
  let z := a/b^2
  let c := rebateQ (z * (r+l*(2/3)))
  let j := r+l/6
  let k := j^2+l^2/60
  let h := r^3+r^2*l/2+2*r*l^2/15+29*l^3/1890
  a^5/b^3 * (1-2*z*j+30/7*z^2*k-c*z^3*h)

def refined (s : ℕ) (B : Box) :=
  shapeQ (alpha s B) (beta s B) (1/lengthSq B) (1/widthBound B)

def trivialBox (s : ℕ) (B : Box) :=
  decide (space s B ≤ 0) || decide (alpha s B ≤ 0)

def compareQ (B : Box) (v : ℕ) (t : ℚ) :=
  decide (0 < minor B) &&
    decide ((987/12000*t)^2 ≤ (v/(factor:ℚ))^2 * minor B)

end SpherePacking7.TCheck
