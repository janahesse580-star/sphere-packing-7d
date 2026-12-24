module

public import SpherePacking7.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Coordinates, half-open boxes, and their exact Euclidean volumes. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace SpherePacking7

abbrev Axis := Fin 7

def rect (x : Space) (b : Axis → ℝ) : Set Space :=
  {y | ∀ i, x i ≤ y i ∧ y i < x i + b i}

def cube (x : Space) (b : ℝ) : Set Space := rect x (fun _ => b)

theorem mem_cube {x y : Space} {b : ℝ} :
    y ∈ cube x b ↔ ∀ i, x i ≤ y i ∧ y i < x i + b := Iff.rfl

theorem rect_eq_preimage (x : Space) (b : Axis → ℝ) :
    rect x b = WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (x i) (x i + b i)) := by
  ext y
  simp [rect, Set.mem_pi, Set.mem_Ico]

theorem measurable_rect (x : Space) (b : Axis → ℝ) : MeasurableSet (rect x b) := by
  rw [rect_eq_preimage]
  exact (PiLp.volume_preserving_ofLp Axis).measurable
    (MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico))

theorem volume_rect (x : Space) (b : Axis → ℝ) :
    volume (rect x b) = ∏ i, ENNReal.ofReal (b i) := by
  rw [rect_eq_preimage, (PiLp.volume_preserving_ofLp Axis).measure_preimage
    (MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ico)).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ico]

theorem real_rect (x : Space) {b : Axis → ℝ} (hb : ∀ i, 0 ≤ b i) :
    volume.real (rect x b) = ∏ i, b i := by
  rw [measureReal_def, volume_rect, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (hb i)

theorem measurable_cube (x : Space) (b : ℝ) : MeasurableSet (cube x b) := measurable_rect _ _

theorem volume_cube (x : Space) (b : ℝ) :
    volume (cube x b) = ENNReal.ofReal b ^ 7 := by
  simpa [cube, Axis] using volume_rect x (fun _ => b)

theorem cube_finite_measure (x : Space) (b : ℝ) : volume (cube x b) ≠ ∞ := by
  rw [volume_cube]
  finiteness

theorem real_cube (x : Space) {b : ℝ} (hb : 0 ≤ b) : volume.real (cube x b) = b ^ 7 := by
  rw [measureReal_def, volume_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hb]

theorem coord_dist_le (x y : Space) (i : Axis) : |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i

theorem dist_le_three {x y : Space} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |x i - y i| ≤ a) : dist x y ≤ 3*a := by
  have hs : dist x y ^ 2 ≤ 7 * a ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Axis, a^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = 7 * a^2 := by simp [Axis]
  nlinarith [sq_nonneg a]

theorem dist_le_of_mem_cube {x y : Space} {b : ℝ} (hb : 0 ≤ b) (hy : y ∈ cube x b) :
    dist y x ≤ 3*b := by
  refine dist_le_three hb fun i => abs_le.mpr ?_
  obtain ⟨hl,hr⟩ := mem_cube.mp hy i
  constructor <;> linarith

theorem diff_lt_of_mem_cube {c x y : Space} {b : ℝ} (hx : x ∈ cube c b)
    (hy : y ∈ cube c b) (i : Axis) : |x i - y i| < b := by
  obtain ⟨hl,hr⟩ := mem_cube.mp hx i
  obtain ⟨hl',hr'⟩ := mem_cube.mp hy i
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem cube_flip {x z : Space} {b : ℝ} : z ∈ cube (-x) b ↔ x ∈ cube (-z) b := by
  simp only [mem_cube, PiLp.neg_apply]
  apply forall_congr'
  intro i
  exact and_congr ⟨by intro; linarith, by intro; linarith⟩
    ⟨by intro; linarith, by intro; linarith⟩

theorem IsPacking.finite_cube {X : Set Space} (hX : IsPacking X) (c : Space)
    {b : ℝ} (hb : 0 ≤ b) : (X ∩ cube c b).Finite :=
  (hX.finite_inter_compact (isCompact_closedBall c (3*b))).subset
    fun _ hy => ⟨hy.1,mem_closedBall.mpr (dist_le_of_mem_cube hb hy.2)⟩

end SpherePacking7
