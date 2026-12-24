module

public import SpherePacking7.GridRamp
public import SpherePacking7.GridEval
public import SpherePacking7.PackedDual

/-! The common word for an affine function. Two guard bits suffice for the sum of four nonnegative fields. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

def Line.ink (l : Line) (d : Dim) (b : ℕ) :=
  copies (b+2) (size d) l.r + rampX d b l.x + rampY d b l.y + rampZ d b l.z

def Line.good (l : Line) (d : Dim) (b : ℕ) :=
  decide (l.r + l.x*d.x + l.y*d.y + l.z*d.z < 2^b) &&
  fits b (size d) (rampX d b l.x) && fits b (size d) (rampY d b l.y) &&
  fits b (size d) (rampZ d b l.z) && fits b (size d) (l.ink d b)

variable {b a x y z : ℕ} {d : Dim} {l : Line}

theorem four (ha : Tame b a) (hx : Tame b x) (hy : Tame b y) (hz : Tame b z) (i : ℕ) :
    digit (b+2) (a+x+y+z) i = digit (b+2) a i + digit (b+2) x i +
      digit (b+2) y i + digit (b+2) z i := by
  have h₁ (j : ℕ) : digit (b+2) a j + digit (b+2) x j < 2^(b+2) := by
    rw [guard];have := ha j;have := hx j;omega
  have h₂ (j : ℕ) : digit (b+2) (a+x) j + digit (b+2) y j < 2^(b+2) := by
    rw [digit_add h₁,guard]
    have := ha j;have := hx j;have := hy j;omega
  have h₃ (j : ℕ) : digit (b+2) (a+x+y) j + digit (b+2) z j < 2^(b+2) := by
    rw [digit_add h₂,digit_add h₁,guard]
    have := ha j;have := hx j;have := hy j;have := hz j;omega
  rw [digit_add h₃,digit_add h₂,digit_add h₁]

theorem Line.tame (h : l.good d b) : Tame b (l.ink d b) := by
  rw [good,Bool.and_eq_true] at h
  exact fits_sound h.2

theorem Line.digit_ink (h : l.good d b) {i j k : ℕ} (hi : i ≤ d.x) (hj : j ≤ d.y)
    (hk : k ≤ d.z) : digit (b+2) (l.ink d b) (loc d i j k) = l.atIdx d i j k := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hh,hx⟩,hy⟩,hz⟩,_⟩ := h
  have he : l.r < 2^b := by omega
  rw [ink,four (copies_tame _ _ he) (fits_sound hx) (fits_sound hy) (fits_sound hz),
    digit_copies (by omega) (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    ite_eq_left (loc_lt hi hj hk),rampX_digit (by omega) hi hj hk,
    rampY_digit (by omega) hi hj hk,rampZ_digit (by omega) hi hj hk]
  rfl

def Line.price (l : Line) (u v c : ℕ) : Line :=
  ⟨u*l.r+v*c,u*l.x,u*l.y,u*l.z⟩

theorem Line.priced (l : Line) (u v c : ℕ) (d : Dim) (p : Point) :
    (l.price u v c).atPoint d p = u*l.atPoint d p + (v:ℝ)*c := by
  unfold price atPoint
  dsimp only
  push_cast
  ring

end SpherePacking7.Net
