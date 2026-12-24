module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Geometric and measure-theoretic definitions for unit balls in Euclidean seven-space. -/

@[expose] public noncomputable section

open Filter Set Metric MeasureTheory
open scoped ENNReal

namespace SpherePacking7

abbrev Space := EuclideanSpace ℝ (Fin 7)

/-- The only restriction on a set of centres. -/
def IsPacking (X : Set Space) : Prop :=
  ∀ ⦃x : Space⦄, x ∈ X → ∀ ⦃y : Space⦄, y ∈ X → x ≠ y → 2 ≤ dist x y

def covered (X : Set Space) : Set Space := ⋃ x ∈ X, ball x 1

def fraction (X : Set Space) (L : ℝ) : ℝ :=
  volume.real (covered X ∩ ball 0 L) / volume.real (ball (0 : Space) L)

def upperDensity (X : Set Space) : ℝ := limsup (fraction X) atTop

def delta7 : ℝ := sSup {d : ℝ | ∃ X : Set Space, IsPacking X ∧ upperDensity X = d}

def U : ℝ := 63274791 / 200000000

def V : ℝ := Real.pi ^ 3 * 16 / 105

theorem U_pos : 0 < U := by norm_num [U]
theorem V_pos : 0 < V := by unfold V; positivity

theorem volume_ball_seven (x : Space) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal r ^ 7 * ENNReal.ofReal V := by
  norm_num [V, InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp) x]

theorem real_ball (x : Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ 7 * V := by
  rw [measureReal_def, volume_ball_seven, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal V_pos.le]

@[simp] theorem real_ball_one (x : Space) : volume.real (ball x 1) = V := by
  simp [real_ball x zero_le_one]

theorem real_ball_pos (x : Space) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) := by
  rw [real_ball x hr.le]
  exact mul_pos (pow_pos hr 7) V_pos

variable {X Y : Set Space}

theorem IsPacking.mono (hX : IsPacking X) (h : Y ⊆ X) : IsPacking Y :=
  fun _ hx _ hy hne => hX (h hx) (h hy) hne

theorem IsPacking.disjoint (hX : IsPacking X) :
    X.PairwiseDisjoint (fun x => ball x 1) := by
  intro x hx y hy hne
  exact ball_disjoint_ball (by simpa [one_add_one_eq_two] using hX hx hy hne)

theorem IsPacking.countable (hX : IsPacking X) : X.Countable :=
  hX.disjoint.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x, mem_ball_self one_pos⟩)

theorem IsPacking.finite_inter_compact (hX : IsPacking X) (hK : IsCompact Y) :
    (X ∩ Y).Finite := by
  obtain ⟨t, _, ht, hsub⟩ := hK.finite_cover_balls (show (0 : ℝ) < 1 by norm_num)
  have hsmall : ∀ c : Space, (X ∩ ball c 1).Subsingleton := by
    intro c x hx y hy
    by_contra hne
    have hxy := hX hx.1 hy.1 hne
    have hx' := mem_ball.mp hx.2
    have hy' := mem_ball.mp hy.2
    linarith [dist_triangle_right x y c]
  apply (ht.biUnion (fun c _ => (hsmall c).finite)).subset
  rintro x ⟨hx, hy⟩
  obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp (hsub hy)
  exact mem_iUnion₂.mpr ⟨c, hc, hx, hxc⟩

theorem IsPacking.finite_ball (hX : IsPacking X) (x : Space) (r : ℝ) :
    (X ∩ ball x r).Finite :=
  (hX.finite_inter_compact (isCompact_closedBall x r)).subset
    (inter_subset_inter_right _ ball_subset_closedBall)

theorem open_covered (X : Set Space) : IsOpen (covered X) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem measurable_covered (X : Set Space) : MeasurableSet (covered X) :=
  (open_covered X).measurableSet

theorem measurable_observation (X : Set Space) (L : ℝ) :
    MeasurableSet (covered X ∩ ball 0 L) :=
  (measurable_covered X).inter measurableSet_ball

theorem fraction_nonneg (X : Set Space) (r : ℝ) : 0 ≤ fraction X r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem fraction_le_one (X : Set Space) (r : ℝ) : fraction X r ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono inter_subset_right measure_ball_lt_top.ne)
    measureReal_nonneg

theorem bounded_fraction (X : Set Space) :
    (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (fraction X) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (fraction_le_one X))

theorem cobounded_fraction (X : Set Space) :
    (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) (fraction X) :=
  isCoboundedUnder_le_of_le _ (fraction_nonneg X)

theorem upperDensity_le_one (X : Set Space) : upperDensity X ≤ 1 :=
  limsup_le_of_le (cobounded_fraction X) (Eventually.of_forall (fraction_le_one X))

theorem upperDensity_nonneg (X : Set Space) : 0 ≤ upperDensity X :=
  le_limsup_of_le (bounded_fraction X) fun _ hb => by
    obtain ⟨r, hr⟩ := hb.exists
    exact (fraction_nonneg X r).trans hr

theorem empty_packing : IsPacking ∅ := fun _ hx => False.elim hx

theorem le_delta7 (hX : IsPacking X) : upperDensity X ≤ delta7 := by
  refine le_csSup ?_ (show upperDensity X ∈ {d : ℝ | ∃ Y : Set Space,
    IsPacking Y ∧ upperDensity Y = d} from ⟨X,hX,rfl⟩)
  exact ⟨1, by rintro _ ⟨Y,_,rfl⟩; exact upperDensity_le_one Y⟩

theorem delta7_le {a : ℝ} (h : ∀ Y : Set Space, IsPacking Y → upperDensity Y ≤ a) :
    delta7 ≤ a := by
  refine csSup_le ⟨upperDensity ∅, ∅, empty_packing, rfl⟩ ?_
  rintro _ ⟨Y,hY,rfl⟩
  exact h Y hY

end SpherePacking7
