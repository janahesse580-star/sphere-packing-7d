module

public import SpherePacking7.PSeries

/-! The reference configuration and the two certified multiplier bounds. Their derivation does not require a lower estimate of a difference of two small integrals. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open TCheck.Fast
abbrev bits := TCheck.bits
abbrev bias := TCheck.bias
abbrev factor := TCheck.factor

structure Ref where
  t : Frac
  r : Frac
  v : Frac
  c : Frac
  e : Frac
  n : ℕ

def reference (B : Box) (n c e : ℕ) : Ref :=
  let a := ((lo B.x + hi B.x)/4).trim
  let b := ((lo B.y + hi B.y)/4).trim
  let u := ((lo B.z + hi B.z)/2).trim
  ⟨a,b,commonF a b u,(c:Frac)/factor,(e:Frac)/factor,n⟩

def rangeF (t : Frac) := Frac.le 1 t && Frac.lt 0 (chordF t)
def Ref.valid (m : Ref) :=
  rangeF m.t && rangeF m.r && Frac.lt 0 m.v &&
  Frac.le 0 m.c && Frac.le (m.c^2) (squareF m.t m.v) &&
  Frac.le 0 m.e && Frac.le (m.e^2) (squareF m.r m.v)

def window (B : Box) :=
  Frac.le 2 (lo B.x) && Frac.le 2 (lo B.y) &&
  Frac.lt 0 (chordF (hi B.x/2)) && Frac.lt 0 (chordF (hi B.y/2)) &&
  Frac.lt (-1) (lo B.z) && Frac.lt (hi B.z) 1 &&
  Frac.le (hi B.z*hi B.x) 2 && Frac.le (hi B.z*hi B.y) 2

noncomputable def Ref.model (m : Ref) : Model :=
  ⟨m.t.real,m.r.real,m.v.real,m.c.real,m.e.real,m.n⟩

def Ref.bound (m : Ref) (x y w : Frac) :=
  m.c * approxF m.t m.v (x/2) w m.n + m.e * approxF m.r m.v (y/2) w m.n

variable (m : Ref) (B : Box) (t : Frac)

theorem rangeF_iff : rangeF t ↔ InRange t.real := by
  rw [rangeF,Bool.and_eq_true,Frac.le_real,Frac.lt_real,real_chordF,Frac.real_lit0,Frac.real_lit1]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.lower,h.chord_pos⟩⟩

theorem Ref.valid_iff : m.valid ↔ m.model.Valid := by
  simp only [valid,model,Model.Valid,Bool.and_eq_true,rangeF_iff,Frac.le_real,Frac.lt_real,
    Frac.real_lit0,Frac.real_pow,real_squareF,and_assoc]

theorem window_iff : window B ↔ Window B := by
  simp only [window,Window,Bool.and_eq_true,Frac.le_real,Frac.lt_real,Frac.real_lit0,
    Frac.real_lit1,Frac.real_lit2,Frac.real_neg,Frac.real_lo,Frac.real_hi,
    real_chordF,Frac.real_div,Frac.real_mul,and_assoc]

theorem Ref.real_bound (x y z w : Frac) :
    (m.bound x y w).real = m.model.support ⟨x.real,y.real,z.real⟩ w.real := by
  simp [bound,model,Model.support]

end SpherePacking7.PCheck
