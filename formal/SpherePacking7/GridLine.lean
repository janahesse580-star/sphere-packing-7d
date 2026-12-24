module

public import SpherePacking7.BoxTree

/-! Nonnegative integer affine data, using reversed indices on the two distance axes. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

structure Line where
  r : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def Line.atIdx (l : Line) (d : Dim) (i j k : ℕ) :=
  l.r + l.x*(d.x-i) + l.y*(d.y-j) + l.z*k

noncomputable def Line.atPoint (l : Line) (d : Dim) (p : Point) : ℝ :=
  l.r + (l.x:ℝ)*d.x*(1-p.x) + (l.y:ℝ)*d.y*(1-p.y) + (l.z:ℝ)*d.z*p.z

noncomputable def mixPoint (p q : Point) (t : ℝ) : Point :=
  ⟨(1-t)*p.x+t*q.x, (1-t)*p.y+t*q.y, (1-t)*p.z+t*q.z⟩

noncomputable def bit (b : Bool) : ℝ := if b then 1 else 0
noncomputable def vertex (x y z : Bool) : Point := ⟨bit x, bit y, bit z⟩

def Vex (P : Point → Prop) :=
  ∀ p q, P p → P q → ∀ t ∈ Set.Icc (0:ℝ) 1, P (mixPoint p q t)

theorem vertex_inside (x y z : Bool) : Inside (vertex x y z) := by
  cases x <;> cases y <;> cases z <;> norm_num [Inside,vertex,bit]

theorem vertices {P : Point → Prop} (hm : Vex P) (hv : ∀ a b c, P (vertex a b c))
    {p : Point} (hp : Inside p) : P p := by
  have hx (b c : Bool) : P ⟨p.x,bit b,bit c⟩ := by
    have h := hm _ _ (hv false b c) (hv true b c) p.x hp.1
    simpa only [vertex,mixPoint,show bit true = 1 by rfl,show bit false = 0 by rfl,
      mul_zero,zero_add,mul_one,← add_mul,sub_add_cancel,one_mul] using h
  have hy (c : Bool) : P ⟨p.x,p.y,bit c⟩ := by
    have h := hm _ _ (hx false c) (hx true c) p.y hp.2.1
    simpa only [mixPoint,show bit true = 1 by rfl,show bit false = 0 by rfl,
      mul_zero,zero_add,mul_one,← add_mul,sub_add_cancel,one_mul] using h
  have h := hm _ _ (hy false) (hy true) p.z hp.2.2
  simpa only [mixPoint,show bit true = 1 by rfl,show bit false = 0 by rfl,
    mul_zero,zero_add,mul_one,← add_mul,sub_add_cancel,one_mul] using h

theorem Line.at_vertex (l : Line) (d : Dim) (x y z : Bool) :
    l.atPoint d (vertex x y z) =
      l.atIdx d (if x then d.x else 0) (if y then d.y else 0) (if z then d.z else 0) := by
  cases x <;> cases y <;> cases z <;> simp [Line.atPoint,Line.atIdx,vertex,bit]

theorem Line.mix (l : Line) (d : Dim) (p q : Point) (t : ℝ) :
    l.atPoint d (mixPoint p q t) = (1-t)*l.atPoint d p + t*l.atPoint d q := by
  unfold Line.atPoint mixPoint
  dsimp only
  ring

theorem Box.mix (B : Box) (p q : Point) (t : ℝ) :
    B.atVal (mixPoint p q t) = mixPoint (B.atVal p) (B.atVal q) t := by
  simp only [atVal,mixPoint,Span.at_eq]
  congr 1 <;> ring

end SpherePacking7.Net
