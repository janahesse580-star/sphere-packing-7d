module

public import SpherePacking7.OuterTriple

/-! Separation constraints and angular deviations for three unit normals. Positive remaining squared radius forces positive definiteness, including when degeneracy has not been ruled out a priori. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def shift (d : ℝ) := d/2-1
def excess (d e f : ℝ) := shift d + shift e + shift f
def over (a : ℝ) := max (a-1/2) 0
def under (a : ℝ) := max (1/2-a) 0
def deviation (a b c : ℝ) := (a-1/2) + (b-1/2) + (c-1/2)
def spread (a b c : ℝ) := |a-1/2| + |b-1/2| + |c-1/2|
def budget (d e f a b c : ℝ) := Q - 3/2 + deviation a b c/2 - excess d e f
def radialLoss (d e f a b c : ℝ) := excess d e f - deviation a b c
def determinant (a b c : ℝ) := det₃ 1 1 1 a b c

structure Config (d e f a b c : ℝ) : Prop where
  d0 : 0 ≤ shift d
  e0 : 0 ≤ shift e
  f0 : 0 ≤ shift f
  de : 2*over a ≤ shift d + shift e
  df : 2*over b ≤ shift d + shift f
  ef : 2*over c ≤ shift e + shift f

variable {d e f a b c : ℝ}

theorem shift_nonneg (hd : 2 ≤ d) : 0 ≤ shift d := by unfold shift; linarith

theorem pair_over {x i j : Space} (hi : 2 ≤ dist x i) (hj : 2 ≤ dist x j)
    (hij : 2 ≤ dist i j) : 2*over (cosine x i j) ≤ shift (dist x i) + shift (dist x j) := by
  have hi' := dist_pos.mp (by linarith : 0 < dist x i)
  have hj' := dist_pos.mp (by linarith : 0 < dist x j)
  have h := (cosine_bound hi' hj' (sep_sq hij)).trans (angleBound_linear hi hj)
  unfold over shift
  rcases le_total (cosine x i j-1/2) 0 with hl|hl
  · rw [max_eq_right hl]
    linarith
  rw [max_eq_left hl]
  linarith

theorem Separated.config {x i j k : Space} (h : Separated x i j k) :
    Config (dist x i) (dist x j) (dist x k) (cosine x i j) (cosine x i k) (cosine x j k) :=
  ⟨shift_nonneg h.xi,shift_nonneg h.xj,shift_nonneg h.xk,
   pair_over h.xi h.xj h.ij,pair_over h.xi h.xk h.ik,pair_over h.xj h.xk h.jk⟩

theorem over_under (a : ℝ) :
    over a - under a = a-1/2 ∧ over a + under a = |a-1/2| := by
  unfold over under
  rcases le_total a (1/2) with h|h
  · rw [max_eq_right (by linarith : a-1/2 ≤ 0),max_eq_left (by linarith : 0 ≤ 1/2-a),
      abs_of_nonpos (by linarith)]
    constructor <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ a-1/2),max_eq_right (by linarith : 1/2-a ≤ 0),
    abs_of_nonneg (by linarith)]
  constructor <;> linarith

theorem Config.excess_lower (h : Config d e f a b c) :
    over a + over b + over c ≤ excess d e f := by
  unfold excess
  linarith [h.de,h.df,h.ef]

theorem Config.loss (h : Config d e f a b c) :
    under a + under b + under c ≤ radialLoss d e f a b c := by
  unfold radialLoss deviation
  linarith [h.excess_lower,(over_under a).1,(over_under b).1,(over_under c).1]

theorem Config.loss_nonneg (h : Config d e f a b c) : 0 ≤ radialLoss d e f a b c :=
  le_trans (by unfold under; positivity) h.loss

theorem Config.budget_le (h : Config d e f a b c) :
    budget d e f a b c ≤ 3/25 - spread a b c/2 := by
  unfold budget deviation spread Q
  linarith [h.excess_lower,(over_under a).1,(over_under b).1,(over_under c).1,
    (over_under a).2,(over_under b).2,(over_under c).2]

theorem Config.spread_lt (h : Config d e f a b c) (hm : 0 < budget d e f a b c) :
    spread a b c < 6/25 := by linarith [h.budget_le]

theorem det_pos (hs : spread a b c < 6/25) : 0 < determinant a b c := by
  let x := a-1/2
  let y := b-1/2
  let z := c-1/2
  change |x| + |y| + |z| < 6/25 at hs
  have sx : |x| ≤ 1/4 := by linarith [abs_nonneg y,abs_nonneg z]
  have sy : |y| ≤ 1/4 := by linarith [abs_nonneg x,abs_nonneg z]
  have sz : |z| ≤ 1/4 := by linarith [abs_nonneg x,abs_nonneg y]
  have sq {t : ℝ} (ht : |t| ≤ 1/4) : t^2 ≤ 1/16 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hh
    linarith
  have hu : |x*y*z| ≤ 1/4*(1/4)*(1/4) := by rw [abs_mul,abs_mul];gcongr
  have hd : determinant a b c = 1/2 - (x+y+z)/2 - 3/2*(x^2+y^2+z^2) +
      (x+y+z)^2/2 + 2*x*y*z := by
    unfold determinant det₃ x y z
    ring
  rw [hd]
  linarith [sq sx,sq sy,sq sz,(abs_le.mp hu).1,sq_nonneg (x+y+z),
    le_abs_self x,le_abs_self y,le_abs_self z]

end SpherePacking7.Triple
