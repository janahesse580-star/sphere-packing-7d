module

public import SpherePacking7.FracReal
public import SpherePacking7.LensCorner
public import SpherePacking7.GridDual

/-! Executable versions of the two diagonal sums, the central binomial coefficients, and the slopes of a supporting plane. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open TCheck.Fast

def q : Frac := 81/50
def piMin : Frac := 3141592653589793238/10^18
def chordF (t : Frac) := (q-t^2).trim
def commonF (t r u : Frac) := (q-(t^2+r^2-2*u*t*r)/(1-u^2)).trim
def squareF (t v : Frac) := (8*piMin^2/105/q*t*v^4)^2*v/chordF t

def centralF : ℕ → Frac
  | 0 => 1
  | n+1 => (centralF n * (2*n+1:Frac) / (2*n+2:Frac)).trim

def diagF (x y : Frac) : ℕ → Frac
  | 0 => 1
  | n+1 => (x * diagF x y n + centralF (n+1) * y^(n+1)).trim

def momentF (x y : Frac) : ℕ → Frac
  | 0 => 0
  | n+1 => (x * momentF x y n + (n+1:Frac) * centralF (n+1) * y^(n+1)).trim

def addUp (f : ℕ → Frac) : ℕ → Frac
  | 0 => f 0
  | n+1 => (addUp f n + f (n+1)).trim

def polyF (t v : Frac) (n : ℕ) :=
  addUp (fun j => diagF (v/q).trim (v/chordF t).trim j / (2*j+9:Frac)) n
def weightF (t v : Frac) (n : ℕ) :=
  addUp (fun j => momentF (v/q).trim (v/chordF t).trim j / (2*j+9:Frac)) n
def riseF (t v : Frac) (n : ℕ) :=
  (q/(t*chordF t) * polyF t v n + 2*t/chordF t * weightF t v n).trim
def climbF (t v : Frac) (n : ℕ) :=
  (addUp (diagF (v/q).trim (v/chordF t).trim) n / (2*v)).trim
def approxF (t v h w : Frac) (n : ℕ) :=
  (polyF t v n + riseF t v n*(h-t) + climbF t v n*(w-v)).trim

variable (t r u v h w x y : Frac) (n : ℕ)

@[simp] theorem real_q : q.real = Q := by simp [q,Q]
@[simp] theorem real_piMin : piMin.real = Comparison.piLo := by
  simp [piMin,Comparison.piLo]
@[simp] theorem real_chordF : (chordF t).real = chord t.real := by simp [chordF,chord]
@[simp] theorem real_commonF : (commonF t r u).real = common t.real r.real u.real := by
  simp [commonF,common]
@[simp] theorem real_squareF : (squareF t v).real = lowerSquare t.real v.real := by
  simp [squareF,lowerSquare]
@[simp] theorem real_centralF : (centralF n).real = central n := by
  induction n with
  | zero => simp [centralF,central]
  | succ n ih => simp [centralF,central,ih]

@[simp] theorem real_diagF : (diagF x y n).real = diag x.real y.real n := by
  induction n with
  | zero => simp [diagF,diag]
  | succ n ih => rw [diagF,diag]; simp [ih]

@[simp] theorem real_momentF : (momentF x y n).real = moment x.real y.real n := by
  induction n with
  | zero => simp [momentF,moment]
  | succ n ih => rw [momentF,moment]; simp [ih]

@[simp] theorem real_addUp (f : ℕ → Frac) :
    (addUp f n).real = ∑ j ∈ Finset.range (n+1), (f j).real := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,Finset.sum_range_succ (n := n+1)]; simp only [Frac.real_trim,Frac.real_add,ih]

@[simp] theorem real_polyF : (polyF t v n).real = polynomial t.real v.real n := by
  simp [polyF,polynomial]

@[simp] theorem real_weightF : (weightF t v n).real = weighted t.real v.real n := by
  simp [weightF,weighted]

@[simp] theorem real_riseF : (riseF t v n).real = rise t.real v.real n := by
  simp [riseF,rise]

@[simp] theorem real_climbF : (climbF t v n).real = climb t.real v.real n := by
  simp [climbF,climb,blockSum]

@[simp] theorem real_approxF :
    (approxF t v h w n).real = approximation t.real v.real h.real w.real n := by
  simp [approxF,approximation]

end SpherePacking7.PCheck
