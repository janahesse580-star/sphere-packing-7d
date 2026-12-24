module

public import SpherePacking7.TripleArith
public import SpherePacking7.Fraction

/-! Executable fractions and their exact correspondence with the rational box tests. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Control Net Packed
open scoped Classical

namespace Fast

@[simp] theorem lit0 : Frac.view 0 = 0 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit1 : Frac.view 1 = 1 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit2 : Frac.view 2 = 2 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit3 : Frac.view 3 = 3 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit5 : Frac.view 5 = 5 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit6 : Frac.view 6 = 6 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit7 : Frac.view 7 = 7 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit10 : Frac.view 10 = 10 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit15 : Frac.view 15 = 15 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit25 : Frac.view 25 = 25 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit29 : Frac.view 29 = 29 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit30 : Frac.view 30 = 30 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit60 : Frac.view 60 = 60 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit100 : Frac.view 100 = 100 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit400 : Frac.view 400 = 400 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit987 : Frac.view 987 = 987 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit1890 : Frac.view 1890 = 1890 := by rw [Frac.view_lit]; norm_num
@[simp] theorem lit12000 : Frac.view 12000 = 12000 := by rw [Frac.view_lit]; norm_num

def lo (v : Span) : Frac := (v.a : Frac) / (v.d : Frac)
def hi (v : Span) : Frac := (v.b : Frac) / (v.d : Frac)

def pos (v : Span) := max (lo v-1/2) 0
def neg (v : Span) := max (1/2-hi v) 0
def dev (v : Span) := max (Frac.absolute (lo v-1/2)) (Frac.absolute (hi v-1/2))

def ps (B : Box) := pos B.x + pos B.y + pos B.z
def ns (B : Box) := neg B.x + neg B.y + neg B.z
def upper (B : Box) := (hi B.x-1/2) + (hi B.y-1/2) + (hi B.z-1/2)
def lengthSq (B : Box) := 6 + 2*upper B
def widthBound (B : Box) := 1/2 + dev B.x + dev B.y + dev B.z

def gap (s : ℕ) : Frac := if s = 0 then 0 else if s = 1 then 1/400 else 7/100
def smallest (B : Box) := min (pos B.x) (min (pos B.y) (pos B.z))
def largest (B : Box) := max (pos B.x) (max (pos B.y) (pos B.z))
def radial (s : ℕ) (B : Box) :=
  max (ps B) (max (2*largest B) (gap s + 2*smallest B))

def space (s : ℕ) (B : Box) :=
  min (3/25 - (ps B + ns B)/2) (3/25 + upper B/2 - radial s B)
def margin (s : ℕ) (B : Box) := max (ns B) (radial s B - upper B)
def alpha (s : ℕ) (B : Box) := space s B - margin s B ^ 2 / lengthSq B
def beta (s : ℕ) (B : Box) := 1 + 2*margin s B / lengthSq B

def detQ (a b c : Frac) := 1 + 2*a*b*c - a^2 - b^2 - c^2
def rowMin (B : Box) (a b : Frac) := min (detQ a b (lo B.z)) (detQ a b (hi B.z))
def planeMin (B : Box) (a : Frac) := min (rowMin B a (lo B.y)) (rowMin B a (hi B.y))
def minor (B : Box) := min (planeMin B (lo B.x)) (planeMin B (hi B.x))

def rebateQ (w : Frac) :=
  let y := w/(1+2*w)
  (10-5*y+y^2)/(1+2*w)

def shapeQ (a b r l : Frac) :=
  let z := a/b^2
  let c := rebateQ (z * (r+l*(2/3)))
  let j := r+l/6
  let k := j^2+l^2/60
  let h := r^3+r^2*l/2+2*r*l^2/15+29*l^3/1890
  a^5/b^3 * (1-2*z*j+30/7*z^2*k-c*z^3*h)

def refined (s : ℕ) (B : Box) :=
  shapeQ (alpha s B) (beta s B) (1/lengthSq B) (1/widthBound B)

def trivialBox (s : ℕ) (B : Box) :=
  Frac.le (space s B) 0 || Frac.le (alpha s B) 0

def compareQ (B : Box) (v : ℕ) (t : Frac) :=
  Frac.lt 0 (minor B) &&
    Frac.le ((987/12000*t)^2) (((v:Frac)/(factor:Frac))^2 * minor B)

@[simp] theorem view_lo (v : Span) :
    Frac.view (lo v) = TCheck.lo v := by
  simp [lo,TCheck.lo]

@[simp] theorem view_hi (v : Span) :
    Frac.view (hi v) = TCheck.hi v := by
  simp [hi,TCheck.hi]

@[simp] theorem view_pos (v : Span) :
    Frac.view (pos v) = TCheck.pos v := by
  simp [pos,TCheck.pos]

@[simp] theorem view_neg (v : Span) :
    Frac.view (neg v) = TCheck.neg v := by
  simp [neg,TCheck.neg]

@[simp] theorem view_dev (v : Span) :
    Frac.view (dev v) = TCheck.dev v := by
  simp [dev,TCheck.dev]

@[simp] theorem view_ps (B : Box) :
    Frac.view (ps B) = TCheck.ps B := by
  simp [ps,TCheck.ps]

@[simp] theorem view_ns (B : Box) :
    Frac.view (ns B) = TCheck.ns B := by
  simp [ns,TCheck.ns]

@[simp] theorem view_upper (B : Box) :
    Frac.view (upper B) = TCheck.upper B := by
  simp [upper,TCheck.upper]

@[simp] theorem view_lengthSq (B : Box) :
    Frac.view (lengthSq B) = TCheck.lengthSq B := by
  simp [lengthSq,TCheck.lengthSq]

@[simp] theorem view_widthBound (B : Box) :
    Frac.view (widthBound B) = TCheck.widthBound B := by
  simp [widthBound,TCheck.widthBound]

@[simp] theorem view_gap (s : ℕ) :
    Frac.view (gap s) = TCheck.gap s := by
  unfold gap TCheck.gap; split_ifs <;> simp

@[simp] theorem view_smallest (B : Box) :
    Frac.view (smallest B) = TCheck.smallest B := by
  simp [smallest,TCheck.smallest]

@[simp] theorem view_largest (B : Box) :
    Frac.view (largest B) = TCheck.largest B := by
  simp [largest,TCheck.largest]

@[simp] theorem view_radial (s : ℕ) (B : Box) :
    Frac.view (radial s B) = TCheck.radial s B := by
  simp [radial,TCheck.radial]

@[simp] theorem view_space (s : ℕ) (B : Box) :
    Frac.view (space s B) = TCheck.space s B := by
  simp [space,TCheck.space]

@[simp] theorem view_margin (s : ℕ) (B : Box) :
    Frac.view (margin s B) = TCheck.margin s B := by
  simp [margin,TCheck.margin]

@[simp] theorem view_alpha (s : ℕ) (B : Box) :
    Frac.view (alpha s B) = TCheck.alpha s B := by
  simp [alpha,TCheck.alpha]

@[simp] theorem view_beta (s : ℕ) (B : Box) :
    Frac.view (beta s B) = TCheck.beta s B := by
  simp [beta,TCheck.beta]

@[simp] theorem view_detQ (a : Frac) (b : Frac) (c : Frac) :
    Frac.view (detQ a b c) = TCheck.detQ (Frac.view a) (Frac.view b) (Frac.view c) := by
  simp [detQ,TCheck.detQ]

@[simp] theorem view_rowMin (B : Box) (a : Frac) (b : Frac) :
    Frac.view (rowMin B a b) = TCheck.rowMin B (Frac.view a) (Frac.view b) := by
  simp [rowMin,TCheck.rowMin]

@[simp] theorem view_planeMin (B : Box) (a : Frac) :
    Frac.view (planeMin B a) = TCheck.planeMin B (Frac.view a) := by
  simp [planeMin,TCheck.planeMin]

@[simp] theorem view_minor (B : Box) :
    Frac.view (minor B) = TCheck.minor B := by
  simp [minor,TCheck.minor]

@[simp] theorem view_rebateQ (w : Frac) :
    Frac.view (rebateQ w) = TCheck.rebateQ (Frac.view w) := by
  simp [rebateQ,TCheck.rebateQ]

@[simp] theorem view_shapeQ (a : Frac) (b : Frac) (r : Frac) (l : Frac) :
    Frac.view (shapeQ a b r l) = TCheck.shapeQ (Frac.view a) (Frac.view b) (Frac.view r) (Frac.view l) := by
  simp [shapeQ,TCheck.shapeQ]

@[simp] theorem view_refined (s : ℕ) (B : Box) :
    Frac.view (refined s B) = TCheck.refined s B := by
  simp [refined,TCheck.refined]

@[simp] theorem trivial_eq (s : ℕ) (B : Box) :
    trivialBox s B ↔ TCheck.trivialBox s B := by
  simp [trivialBox,TCheck.trivialBox]

@[simp] theorem compare_eq (B : Box) (v : ℕ) (t : Frac) :
    compareQ B v t ↔ TCheck.compareQ B v (Frac.view t) := by
  simp [compareQ,TCheck.compareQ]

end Fast
end SpherePacking7.TCheck
