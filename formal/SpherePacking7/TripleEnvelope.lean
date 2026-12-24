module

public import SpherePacking7.TripleWidths

/-! Application of the box estimates to actual cap triples and to the transversal integral bound. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

def angles (x i j k : Space) : Point := ⟨cosine x i j,cosine x i k,cosine x j k⟩
def shellOf (x i j k : Space) := Control.ring₃ (dist x i) (dist x j) (dist x k)

variable {B : Box} {s : ℕ} {p : Point} {d e f : ℝ} {x i j k : Space}

theorem space_upper (h : Config d e f p.x p.y p.z) (hb : B.Contains p)
    (hr : s = Control.ring₃ d e f) : budget d e f p.x p.y p.z ≤ (space s B:ℝ) := by
  unfold space
  push_cast
  apply le_min
  · linarith only [h.budget_le,spread_lower hb]
  · unfold budget Q
    linarith only [dev_upper hb,radial_le h hb hr]

theorem margin_lower (h : Config d e f p.x p.y p.z) (hb : B.Contains p)
    (hr : s = Control.ring₃ d e f) : (margin s B:ℝ) ≤ radialLoss d e f p.x p.y p.z := by
  unfold margin
  push_cast
  refine max_le ((ns_le hb).trans h.loss) ?_
  exact sub_le_sub (radial_le h hb hr) (dev_upper hb)

theorem margin_nonneg (s : ℕ) (B : Box) : 0 ≤ (margin s B:ℝ) := by
  unfold margin
  rw [Rat.cast_max]
  apply le_max_of_le_left
  unfold ns neg
  push_cast
  positivity

theorem envelope (h : Separated x i j k) (hb : B.Contains (angles x i j k))
    (hr : s = shellOf x i j k) :
    Envelope x i j k (space s B) (margin s B) (lengthSq B) (widthBound B) := by
  refine ⟨space_upper h.config hb hr,margin_nonneg s B,margin_lower h.config hb hr,?_,?_⟩
  · rw [normals_sq h,lengthSq]
    push_cast
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (dev_upper hb) (by norm_num))
  · exact spread_upper hb

theorem alpha_real (s : ℕ) (B : Box) :
    (alpha s B:ℝ) = coeffA (space s B) (margin s B) (lengthSq B) := by
  unfold alpha coeffA
  push_cast
  rfl

theorem beta_real (s : ℕ) (B : Box) :
    (beta s B:ℝ) = coeffB (margin s B) (lengthSq B) := by
  unfold beta coeffB
  push_cast
  rfl

theorem shape_real (a b r l : ℚ) :
    (shapeQ a b r l:ℝ) = shape a b r l := by
  unfold shapeQ shape correction rebateQ rebate Triple.last mean1 mean2 mean3
  push_cast
  rfl

theorem zero_volume (h : Separated x i j k) (hb : B.Contains (angles x i j k))
    (hr : s = shellOf x i j k) (hz : trivialBox s B) : cap₃ x i j k = 0 := by
  have e := envelope h hb hr
  simp only [trivialBox,Bool.or_eq_true,decide_eq_true_eq] at hz
  rcases hz with h₁|h₂
  · exact no_overlap h (e.upper.trans (by exact_mod_cast h₁))
  · apply e.no_cap h
    rw [← alpha_real]
    exact_mod_cast h₂

theorem coarse_volume (h : Separated x i j k) (hb : B.Contains (angles x i j k))
    (hr : s = shellOf x i j k) (hm : 0 ≤ space s B) :
    √(det x i j k) * cap₃ x i j k ≤ π^2/120 * ((space s B)^5:ℚ) := by
  have e := envelope h hb hr
  have hu := coarse h e.upper
  rw [max_eq_left (by exact_mod_cast hm : 0 ≤ (space s B:ℝ))] at hu
  push_cast
  exact hu

theorem fine_volume (h : Separated x i j k) (hb : B.Contains (angles x i j k))
    (hr : s = shellOf x i j k) (ha : 0 ≤ alpha s B) (hd : 0 < det x i j k) :
    √(det x i j k) * cap₃ x i j k ≤ π^2/120 * (refined s B:ℝ) := by
  have e := envelope h hb hr
  have hl : 0 ≤ (alpha s B:ℝ) := by exact_mod_cast ha
  unfold refined
  rw [shape_real]
  push_cast
  rw [alpha_real] at hl ⊢
  rw [beta_real]
  exact fine h e hd hl

end SpherePacking7.TCheck
