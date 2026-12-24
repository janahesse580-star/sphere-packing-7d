module

public import SpherePacking7.RootCheck

/-! Rational closed intervals with an exact affine parametrization of each child, including zero-width intervals. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

structure Span where
  a : ℤ
  b : ℤ
  d : ℕ
  deriving DecidableEq

structure Box where
  x : Span
  y : Span
  z : Span
  deriving DecidableEq

def Span.Valid (s : Span) := 0 < s.d ∧ s.a ≤ s.b
def Box.Valid (B : Box) := B.x.Valid ∧ B.y.Valid ∧ B.z.Valid

instance (s : Span) : Decidable s.Valid := by unfold Span.Valid;infer_instance
instance (B : Box) : Decidable B.Valid := by unfold Box.Valid;infer_instance

noncomputable def Span.left (s : Span) : ℝ := s.a/s.d
noncomputable def Span.right (s : Span) : ℝ := s.b/s.d
noncomputable def Span.atVal (s : Span) (t : ℝ) := (s.a*(1-t)+s.b*t)/s.d

def Span.cut (s : Span) (q : Bool) : Span :=
  if q then ⟨s.a+s.b,2*s.b,2*s.d⟩ else ⟨2*s.a,s.a+s.b,2*s.d⟩

noncomputable def Box.atVal (B : Box) (p : Point) : Point :=
  ⟨B.x.atVal p.x,B.y.atVal p.y,B.z.atVal p.z⟩

def Box.cut (B : Box) (q : Bool) : Axis → Box
  | .first => ⟨B.x.cut q,B.y,B.z⟩
  | .second => ⟨B.x,B.y.cut q,B.z⟩
  | .third => ⟨B.x,B.y,B.z.cut q⟩

def Box.Contains (B : Box) (p : Point) :=
  p.x ∈ Set.Icc B.x.left B.x.right ∧
  p.y ∈ Set.Icc B.y.left B.y.right ∧ p.z ∈ Set.Icc B.z.left B.z.right

variable {s : Span} {B : Box} {p : Point}

theorem Span.at_eq (s : Span) (t : ℝ) : s.atVal t = s.left + (s.right-s.left)*t := by
  unfold atVal right left
  ring

theorem Span.Valid.order (h : s.Valid) : s.left ≤ s.right :=
  div_le_div_of_nonneg_right (by exact_mod_cast h.2) (by positivity)

theorem Span.Valid.inside (h : s.Valid) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    s.atVal t ∈ Set.Icc s.left s.right := by
  rw [Span.at_eq]
  have ha := sub_nonneg.mpr h.order
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha ht.1)
  linarith [mul_le_mul_of_nonneg_left ht.2 ha]

theorem Span.preimage {v : ℝ} (hv : v ∈ Set.Icc s.left s.right) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, s.atVal t = v := by
  obtain ⟨hl,hr⟩ := hv
  rcases (hl.trans hr).eq_or_lt with he|he
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [at_eq];linarith⟩
  have h := sub_pos.mpr he
  refine ⟨(v-s.left)/(s.right-s.left),
    ⟨div_nonneg (sub_nonneg.mpr hl) h.le,(div_le_one h).mpr (by linarith)⟩,?_⟩
  rw [at_eq,mul_div_cancel₀ _ h.ne']
  ring

theorem Span.Valid.cut (h : s.Valid) (q : Bool) : (s.cut q).Valid := by
  obtain ⟨h₁,h₂⟩ := h
  cases q <;> simp only [Span.cut,Span.Valid,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> omega

theorem Span.sub_at (s : Span) (q : Bool) (t : ℝ) :
    s.atVal (sub q t) = (s.cut q).atVal t := by
  cases q <;> simp [Span.cut,Span.atVal,sub] <;> ring

theorem Box.sub_at (B : Box) (q : Bool) (p : Point) (a : Axis) :
    B.atVal (pull q p a) = (B.cut q a).atVal p := by
  cases a <;> simp [Box.atVal,Box.cut,pull,Span.sub_at]

theorem Box.Valid.cut (h : B.Valid) (q : Bool) (a : Axis) : (B.cut q a).Valid := by
  cases a
  · exact ⟨h.1.cut q,h.2⟩
  · exact ⟨h.1,h.2.1.cut q,h.2.2⟩
  · exact ⟨h.1,h.2.1,h.2.2.cut q⟩

theorem Box.Valid.contains (h : B.Valid) (hp : Inside p) : B.Contains (B.atVal p) :=
  ⟨h.1.inside hp.1,h.2.1.inside hp.2.1,h.2.2.inside hp.2.2⟩

theorem Box.Contains.preimage (h : B.Contains p) : ∃ r, Inside r ∧ B.atVal r = p := by
  obtain ⟨x,hx,ex⟩ := Span.preimage h.1
  obtain ⟨y,hy,ey⟩ := Span.preimage h.2.1
  obtain ⟨z,hz,ez⟩ := Span.preimage h.2.2
  exact ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,by simp [Box.atVal,ex,ey,ez]⟩

end SpherePacking7.Net
