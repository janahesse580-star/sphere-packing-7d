module

public import SpherePacking7.Cube
public import SpherePacking7.Observation

/-!
We integrate over translations of a half-open cube. Every centre in the
finite observation list is counted on a set of volume exactly b^7.
This avoids having to choose a grid alignment or a boundary convention
for centres lying on grid walls.
-/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal Classical

namespace SpherePacking7

variable {X : Set Space} {b M : ℝ}

/-- Centres in a half-open cube, including the lower sides. -/
def inCube (hX : IsPacking X) (c : Space) (hb : 0 ≤ b) : Finset Space :=
  (hX.finite_cube c hb).toFinset

@[simp] theorem mem_inCube (hX : IsPacking X) (c : Space) (hb : 0 ≤ b) {y : Space} :
    y ∈ inCube hX c hb ↔ y ∈ X ∧ y ∈ cube c b := by
  simp [inCube]

def multiplicity (s : Finset Space) (b : ℝ) (z : Space) : ℝ :=
  ∑ x ∈ s, (cube (-x) b).indicator (1 : Space → ℝ) z

theorem multiplicity_card (s : Finset Space) (b : ℝ) (z : Space) :
    multiplicity s b z = ((s.filter (fun x => x ∈ cube (-z) b)).card : ℝ) := by
  unfold multiplicity
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro x _
  rw [Set.indicator_apply, cube_flip]
  rfl

theorem multiplicity_nonneg (s : Finset Space) (b : ℝ) (z : Space) :
    0 ≤ multiplicity s b z := by rw [multiplicity_card]; positivity

theorem one_integrable {s : Set Space} (hm : MeasurableSet s) (hf : volume s ≠ ∞) :
    Integrable (s.indicator (1 : Space → ℝ)) volume :=
  (integrable_indicator_iff hm).mpr (integrableOn_const hf)

theorem integrable_multiplicity (s : Finset Space) (b : ℝ) :
    Integrable (multiplicity s b) volume :=
  integrable_finsetSum s (f := fun x => (cube (-x) b).indicator (1 : Space → ℝ))
    (fun _ _ => one_integrable (measurable_cube _ _) (cube_finite_measure _ _))

theorem integral_multiplicity (s : Finset Space) (hb : 0 ≤ b) :
    (∫ z, multiplicity s b z) = (s.card : ℝ) * b^7 := by
  unfold multiplicity
  rw [integral_finsetSum s (f := fun x => (cube (-x) b).indicator (1 : Space → ℝ))
    (fun _ _ => one_integrable (measurable_cube _ _) (cube_finite_measure _ _))]
  simp only [integral_indicator_one (measurable_cube _ _), real_cube _ hb,
    Finset.sum_const, nsmul_eq_mul]

theorem multiplicity_eq_zero (hX : IsPacking X) (hb : 0 ≤ b) (R : ℝ) {z : Space}
    (hz : z ∉ ball (0 : Space) (R + 3*b)) :
    multiplicity (centres hX R) b z = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  apply Set.indicator_of_notMem
  intro h
  have hd := dist_le_of_mem_cube hb h
  have hi := ((mem_centres hX).mp hx).2
  have hx' : dist (-x) 0 < R := by simpa using hi
  exact hz (mem_ball.mpr (by linarith [dist_triangle z (-x) 0]))

theorem count_in_large_ball_le (hX : IsPacking X) (hb : 0 ≤ b) (R : ℝ)
    (h : ∀ c : Space, ((inCube hX c hb).card : ℝ) ≤ M) :
    ((centres hX R).card : ℝ) * b^7 ≤ M * volume.real (ball (0 : Space) (R+3*b)) := by
  let B := ball (0 : Space) (R + 3*b)
  have hint : Integrable (B.indicator (1 : Space → ℝ)) volume :=
    one_integrable measurableSet_ball measure_ball_lt_top.ne
  rw [← integral_multiplicity _ hb, ← integral_indicator_one (μ := volume)
    (s := B) measurableSet_ball, ← integral_const_mul]
  refine integral_mono (integrable_multiplicity _ _) (hint.const_mul M) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, multiplicity_card]
    refine le_trans ?_ (h (-z))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hy
    exact (mem_inCube hX _ hb).mpr ⟨((mem_centres hX).mp h1).1,h2⟩
  · rw [Set.indicator_of_notMem hz, mul_zero, multiplicity_eq_zero hX hb R hz]

theorem le_count_in_large_ball (hX : IsPacking X) (hb : 0 ≤ b) (R : ℝ)
    (h : ∀ c : Space, M ≤ ((inCube hX c hb).card : ℝ)) :
    M * volume.real (ball (0 : Space) (R-3*b)) ≤ ((centres hX R).card : ℝ) * b^7 := by
  let B := ball (0 : Space) (R - 3*b)
  have hint : Integrable (B.indicator (1 : Space → ℝ)) volume :=
    one_integrable measurableSet_ball measure_ball_lt_top.ne
  rw [← integral_multiplicity _ hb, ← integral_indicator_one (μ := volume)
    (s := B) measurableSet_ball, ← integral_const_mul]
  refine integral_mono (hint.const_mul M) (integrable_multiplicity _ _) ?_
  intro z
  dsimp only
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, multiplicity_card]
    refine le_trans (h (-z)) ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hyX,hyC⟩ := (mem_inCube hX _ hb).mp hy
    refine Finset.mem_filter.mpr ⟨(mem_centres hX).mpr ⟨hyX,?_⟩,hyC⟩
    have hd := dist_le_of_mem_cube hb hyC
    have hz' : dist (-z) 0 < R-3*b := by simpa [B,mem_ball] using hz
    linarith [dist_triangle y (-z) 0]
  · rw [Set.indicator_of_notMem hz, mul_zero]
    exact multiplicity_nonneg _ _ _

end SpherePacking7
