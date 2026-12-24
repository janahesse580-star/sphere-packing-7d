module

public import SpherePacking7.LensWidth

/-! Two simultaneous sector planes, parameterized by a reference configuration and two rounded nonnegative multipliers. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

open Net

structure Model where
  t : ℝ
  r : ℝ
  v : ℝ
  c : ℝ
  e : ℝ
  n : ℕ

def Model.Valid (m : Model) := InRange m.t ∧ InRange m.r ∧ 0 < m.v ∧
  0 ≤ m.c ∧ m.c^2 ≤ lowerSquare m.t m.v ∧ 0 ≤ m.e ∧ m.e^2 ≤ lowerSquare m.r m.v

def Model.support (m : Model) (p : Point) (w : ℝ) :=
  m.c * approximation m.t m.v (p.x/2) w m.n +
    m.e * approximation m.r m.v (p.y/2) w m.n

variable {x i j : Space} {p : Point} {m : Model} {w z : ℝ}

theorem Model.Valid.mono (hm : m.Valid) (p : Point) (h : w ≤ z) :
    m.support p w ≤ m.support p z := by
  unfold Model.support approximation
  rcases hm with ⟨ht,hr,hv,hc,_,he,_⟩
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
        (climb_nonneg ht hv m.n))) hc
  · exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
        (climb_nonneg hr hv m.n))) he

theorem plane_lower (hm : m.Valid) (hi : x ≠ i) (hj : x ≠ j)
    (hg : geometric (actual x i j)) :
    m.support (actual x i j) (commonAt (actual x i j)) ≤ cap₂ x i j := by
  rcases hm with ⟨hT,hr,hv,hc,hc',he,he'⟩
  rcases hg with ⟨hx,hy,hu,h₁,h₂,hw⟩
  change InRange (ht x i) at hx
  change InRange (ht x j) at hy
  change |cosine x i j| < 1 at hu
  change cosine x i j * ht x i ≤ ht x j at h₁
  change cosine x i j * ht x j ≤ ht x i at h₂
  change 0 < common (ht x i) (ht x j) (cosine x i j) at hw
  have ha := lower_sector hi hj hT hx hu h₁ hw hv hc hc' m.n
  rw [common_swap,← cosine_swap x i j] at hw
  rw [← cosine_swap x i j] at hu h₂
  have hb := lower_sector hj hi hr hy hu h₂ hw hv he he' m.n
  rw [common_swap,cosine_swap x i j] at hb
  exact (add_le_add ha hb).trans (sectors hi hj)

end SpherePacking7.Lens
