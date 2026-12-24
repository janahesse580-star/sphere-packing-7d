module

public import SpherePacking7.Density

/-! Reduction by rectangular periods. No lattice or finiteness assumption on the initial set. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Classical

namespace SpherePacking7

abbrev Grid := Axis → ℤ

def step (a : ℝ) (k : Grid) : Space := WithLp.toLp 2 fun i => (k i : ℝ)*a

@[simp] theorem step_apply (a : ℝ) (k : Grid) (i : Axis) :
    step a k i = (k i : ℝ)*a := rfl

@[simp] theorem step_zero (a : ℝ) : step a 0 = 0 := by
  ext i
  simp

theorem step_add (a : ℝ) (k l : Grid) : step a (k+l) = step a k + step a l := by
  ext i
  simp [add_mul]

@[simp] theorem step_neg (a : ℝ) (k : Grid) : step a (-k) = -step a k := by
  ext i
  simp

theorem step_sub (a : ℝ) (k l : Grid) : step a (k-l) = step a k - step a l := by
  simp [sub_eq_add_neg, step_add]

theorem int_abs_one {k : ℤ} (hk : k ≠ 0) : (1:ℝ) ≤ |(k:ℝ)| := by
  exact_mod_cast Int.one_le_abs hk

theorem step_size {a : ℝ} (ha : 0 ≤ a) (k : Grid) {i : Axis} (hi : k i ≠ 0) :
    a ≤ |step a k i| := by
  rw [step_apply, abs_mul, abs_of_nonneg ha]
  simpa using mul_le_mul_of_nonneg_right (int_abs_one hi) ha

theorem grid_ne {k : Grid} (hk : k ≠ 0) : ∃ i, k i ≠ 0 := by
  by_contra! h
  exact hk (funext h)

theorem step_separated {a : ℝ} (ha : 0 ≤ a) {k l : Grid} (hkl : k ≠ l) :
    a ≤ dist (step a k) (step a l) := by
  obtain ⟨i,hi⟩ := grid_ne (sub_ne_zero.mpr hkl)
  have h := step_size ha (k-l) hi
  rw [step_sub, PiLp.sub_apply] at h
  exact h.trans (coord_dist_le _ _ i)

def SamePeriod (a : ℝ) (x y : Space) : Prop := ∃ k : Grid, x + step a k = y

variable {a : ℝ} {x y z c : Space} {X : Set Space}

@[refl] theorem SamePeriod.refl (x : Space) : SamePeriod a x x :=
  ⟨0, by simp⟩

@[symm] theorem SamePeriod.symm (h : SamePeriod a x y) : SamePeriod a y x := by
  rcases h with ⟨k,rfl⟩
  exact ⟨-k,by simp⟩

theorem SamePeriod.trans (h : SamePeriod a x y) (h' : SamePeriod a y z) :
    SamePeriod a x z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k+l,by rw [step_add, ← add_assoc, hk, hl]⟩

theorem SamePeriod.unique (h : SamePeriod a x y) (ha : 0 < a)
    (hx : x ∈ cube c a) (hy : y ∈ cube c a) : x = y := by
  obtain ⟨k,rfl⟩ := h
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨i,hi⟩ := grid_ne hk
  have hh := diff_lt_of_mem_cube hy hx i
  rw [PiLp.add_apply, add_sub_cancel_left] at hh
  exact False.elim ((step_size ha.le k hi).not_gt hh)

/-- Integer coordinates needed to move a point into the chosen half-open period cube. -/
def quotient (c : Space) (a : ℝ) (x : Space) : Grid :=
  fun i => ⌊(x i - c i)/a⌋

def wrap (c : Space) (a : ℝ) (x : Space) : Space := x - step a (quotient c a x)

theorem wrap_mem (c : Space) (ha : 0 < a) (x : Space) : wrap c a x ∈ cube c a := by
  intro i
  have h1 := (le_div_iff₀ ha).mp (Int.floor_le ((x i - c i)/a))
  have h2 := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one ((x i - c i)/a))
  simp only [wrap, PiLp.sub_apply, step_apply, quotient]
  constructor <;> linarith

theorem same_wrap (c : Space) (a : ℝ) (x : Space) : SamePeriod a x (wrap c a x) :=
  ⟨-quotient c a x, by rw [step_neg,wrap, sub_eq_add_neg]⟩

theorem wrap_same (ha : 0 < a) (h : SamePeriod a x y) (c : Space) :
    wrap c a x = wrap c a y :=
  ((same_wrap c a x).symm.trans (h.trans (same_wrap c a y))).unique ha
    (wrap_mem c ha x) (wrap_mem c ha y)

theorem wrap_eq_self (ha : 0 < a) (hx : x ∈ cube c a) : wrap c a x = x :=
  (same_wrap c a x).symm.unique ha (wrap_mem c ha x) hx

theorem wrap_wrap (ha : 0 < a) (hx : x ∈ cube c a) (d : Space) :
    wrap c a (wrap d a x) = x := by
  rw [← wrap_same ha (same_wrap d a x) c, wrap_eq_self ha hx]

/-- All integer multiples of the seven coordinate periods act on the set. -/
def Cubic (a : ℝ) (X : Set Space) : Prop :=
  ∀ ⦃x : Space⦄, x ∈ X → ∀ k : Grid, x + step a k ∈ X

theorem Cubic.of_same (hx : Cubic a X) (h : SamePeriod a x y) (hX : x ∈ X) :
    y ∈ X := by
  obtain ⟨k,rfl⟩ := h
  exact hx hX k

theorem Cubic.wrap_in (h : Cubic a X) (hx : x ∈ X) (c : Space) : wrap c a x ∈ X :=
  h.of_same (same_wrap _ _ _) hx

theorem Cubic.card_eq (h : Cubic a X) (hX : IsPacking X) (ha : 0 < a) (c d : Space) :
    (inCube hX c ha.le).card = (inCube hX d ha.le).card := by
  apply Finset.card_bij (fun x _ => wrap d a x)
  · intro x hx
    exact (mem_inCube _ _ _).mpr ⟨h.wrap_in ((mem_inCube _ _ _).mp hx).1 d, wrap_mem d ha x⟩
  · intro x hx y hy he
    have u := congrArg (wrap c a) he
    rwa [wrap_wrap ha ((mem_inCube _ _ _).mp hx).2 d,
      wrap_wrap ha ((mem_inCube _ _ _).mp hy).2 d] at u
  · intro y hy
    obtain ⟨hy',hy''⟩ := (mem_inCube _ _ _).mp hy
    exact ⟨wrap c a y, (mem_inCube _ _ _).mpr ⟨h.wrap_in hy' c,wrap_mem c ha y⟩,
      wrap_wrap ha hy'' c⟩

theorem Cubic.density (h : Cubic a X) (hX : IsPacking X) (ha : 0 < a) (c : Space) :
    upperDensity X = ((inCube hX c ha.le).card : ℝ) * V / a^7 :=
  density_of_cube_count hX ha (fun d => h.card_eq hX ha d c)

def copies (a : ℝ) (S : Set Space) : Set Space := {y | ∃ x ∈ S, SamePeriod a x y}

theorem subset_copies (a : ℝ) (S : Set Space) : S ⊆ copies a S :=
  fun x hx => ⟨x,hx,SamePeriod.refl x⟩

theorem copies_cubic (a : ℝ) (S : Set Space) : Cubic a (copies a S) := by
  rintro x ⟨y,hy,h⟩ k
  exact ⟨y,hy,h.trans ⟨k,rfl⟩⟩

theorem copies_reps {S : Set Space} (ha : 0 < a) (hs : S ⊆ cube c a) :
    copies a S ∩ cube c a = S := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,h⟩,hy⟩
    exact (h.unique ha (hs hx) hy) ▸ hx
  · intro hy
    exact ⟨subset_copies _ _ hy,hs hy⟩

end SpherePacking7
