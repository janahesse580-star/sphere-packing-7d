module

public import SpherePacking7.PModel

/-! The eight exact comparisons for one affine leaf, with their implication for every geometric configuration in the box. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open TCheck.Fast

def endpoint (u : Span) (x : Bool) := if x then hi u else lo u

def compareAt (d : Dim) (B : Box) (m : Ref) (l : Net.Line) (a b c : Bool) :=
  let x := endpoint B.x a
  let y := endpoint B.y b
  let z := endpoint B.z c
  let w := commonF (x/2) (y/2) z
  let v := l.atIdx d (if a then d.x else 0) (if b then d.y else 0) (if c then d.z else 0)
  Frac.lt 0 w && Frac.le (v:Frac) ((bias:Frac)+(factor:Frac)*m.bound x y w)

def both (p : Bool → Bool) := p false && p true

def testPlane (d : Dim) (B : Box) (m : Ref) (l : Net.Line) :=
  window B && m.valid && both fun x => both fun y => both (compareAt d B m l x y)

theorem both_iff (f : Bool → Bool) : both f ↔ ∀ b, f b = true := by
  rw [both,Bool.and_eq_true]
  constructor
  · rintro ⟨h,g⟩ b
    cases b <;> assumption
  · exact fun h => ⟨h false,h true⟩

theorem endpoint_real (u : Span) (x : Bool) : (endpoint u x).real = u.atVal (Net.bit x) := by
  cases x <;> simp [endpoint,Span.at_eq,Net.bit]

variable {B : Box} {d : Dim} {m : Ref} {l : Net.Line} {p : Point}

theorem compareAt_iff (a b c : Bool) :
    compareAt d B m l a b c ↔
    Pass m.model l d B bias factor (vertex a b c) (commonAt (B.atVal (vertex a b c))) := by
  rw [Pass,Line.at_vertex]
  simp only [compareAt,Bool.and_eq_true,Frac.lt_real,Frac.le_real,Frac.real_lit0,
    Frac.real_nat,Frac.real_add,Frac.real_mul,Ref.real_bound _ _ _ (endpoint B.z c),
    real_commonF,Frac.real_div,Frac.real_lit2,endpoint_real,
    commonAt,Box.atVal,vertex]

theorem plane_sound (hr : B.Valid) (hp : Inside p) (h : testPlane d B m l)
    {x i j : Space} (hi : x ≠ i) (hj : x ≠ j) (he : B.atVal p = actual x i j) :
    l.atPoint d p ≤ (bias:ℝ) + factor * cap₂ x i j := by
  simp only [testPlane,Bool.and_eq_true,window_iff,Ref.valid_iff,both_iff,compareAt_iff] at h
  have hh := extend hr h.1.1 h.1.2 h.2 hp
  have hw := h.1.1.geometry (hr.contains hp) hh.1
  rw [he] at hw
  have ht := hh.2
  rw [he] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (plane_lower h.1.2 hi hj hw) (Nat.cast_nonneg _)))

end SpherePacking7.PCheck
