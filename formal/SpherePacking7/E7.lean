module

public import SpherePacking7.Binary

/-! The Construction A model of the classical E₇ packing, scaled to minimum 2. -/

@[expose] public noncomputable section
open Set Metric MeasureTheory
open scoped Classical

namespace SpherePacking7.E7

def mark (u : Word) : Space := WithLp.toLp 2 fun i => (symbol u i : ℝ)

@[simp] theorem mark_apply (u : Word) (i : Axis) : mark u i = (symbol u i : ℝ) := rfl

theorem mark_injective : Function.Injective mark := by
  intro u v h
  have he (i : Axis) : symbol u i = symbol v i := by
    exact Nat.cast_injective (R := ℝ) (PiLp.ext_iff.mp h i)
  exact signature_inj u v (he 0) (he 1) (he 3)

theorem mark_mem (u : Word) : mark u ∈ cube 0 2 := by
  intro i
  simp only [PiLp.zero_apply, zero_add, mark_apply]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Nat.lt_succ_of_le (symbol_le u i))⟩

def points : Set Space := copies 2 (Set.range mark)

theorem generated (u : Word) (k : Grid) : mark u + step 2 k ∈ points :=
  ⟨mark u,mem_range_self u,k,rfl⟩

theorem mark_mem_points (u : Word) : mark u ∈ points :=
  subset_copies _ _ (mem_range_self u)

theorem unpack {x : Space} (hx : x ∈ points) : ∃ u k, mark u + step 2 k = x := by
  rcases hx with ⟨y,⟨u,rfl⟩,k,hk⟩
  exact ⟨u,k,hk⟩

theorem cubic : Cubic 2 points := copies_cubic _ _

theorem zero_mark : mark 0 = 0 := by
  ext i
  simp [zero_symbol]

theorem zero_mem : (0 : Space) ∈ points := zero_mark ▸ mark_mem_points 0

theorem unequal_symbol_distance (u v : Word) (k l : Grid) (i : Axis)
    (hne : symbol u i ≠ symbol v i) :
    1 ≤ dist ((mark u + step 2 k) i) ((mark v + step 2 l) i) := by
  have hku := symbol_le u i
  have hlv := symbol_le v i
  have h : (symbol u i : ℤ) + k i * 2 - ((symbol v i : ℤ) + l i * 2) ≠ 0 := by omega
  simp only [Real.dist_eq, PiLp.add_apply, step_apply, mark_apply]
  exact_mod_cast int_abs_one h

theorem different_word (u v : Word) (huv : u ≠ v) (k l : Grid) :
    2 ≤ dist (mark u + step 2 k) (mark v + step 2 l) := by
  let x := mark u + step 2 k
  let y := mark v + step 2 l
  have ht : (4 : ℝ) ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      (4 : ℝ) = ↑(∑ i : Axis, if symbol u i ≠ symbol v i then 1 else 0 : ℕ) := by
        rw [hamming u v huv]
        norm_num
      _ ≤ ∑ i, dist (x i) (y i) ^ 2 := by
        rw [Nat.cast_sum]
        apply Finset.sum_le_sum
        intro i _
        split_ifs with h
        · rw [Nat.cast_one]
          have hd : 1 ≤ dist (x i) (y i) := unequal_symbol_distance _ _ _ _ _ h
          nlinarith
        · rw [Nat.cast_zero]
          exact sq_nonneg _
  change 2 ≤ dist x y
  nlinarith [show 0 ≤ dist x y from dist_nonneg]

theorem packing : IsPacking points := by
  intro x hx y hy hne
  obtain ⟨u,k,rfl⟩ := unpack hx
  obtain ⟨v,l,rfl⟩ := unpack hy
  by_cases h : u = v
  · subst v
    rw [dist_add_left]
    exact step_separated (by norm_num : (0:ℝ) ≤ 2) (by intro he; exact hne (by rw [he]))
  · exact different_word u v h k l

theorem minimum_attained : ∃ x ∈ points, ∃ y ∈ points, dist x y = 2 := by
  let k : Grid := fun i => if i = 0 then 1 else 0
  have hm : step 2 k ∈ points := by simpa using cubic zero_mem k
  refine ⟨step 2 k,hm,0,zero_mem,?_⟩
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  simp [k,Real.norm_eq_abs,ite_mul]

theorem representatives : (inCube packing 0 (by norm_num : (0:ℝ) ≤ 2)).card = 8 := by
  have hr : points ∩ cube 0 2 = Set.range mark :=
    copies_reps (by norm_num : (0:ℝ) < 2) (range_subset_iff.mpr mark_mem)
  have he : inCube packing 0 (by norm_num : (0:ℝ) ≤ 2) = Finset.univ.image mark := by
    ext x
    rw [mem_inCube]
    change x ∈ points ∩ cube 0 2 ↔ _
    rw [hr]
    simp [mem_range]
  rw [he, Finset.card_image_of_injective _ mark_injective]
  simp [Word]

theorem density : upperDensity points = Real.pi^3 / 105 := by
  rw [cubic.density packing (by norm_num) 0, representatives]
  unfold V
  ring

end SpherePacking7.E7

namespace SpherePacking7

theorem lower_bound : Real.pi^3 / 105 ≤ delta7 :=
  E7.density ▸ le_delta7 E7.packing

end SpherePacking7
