module

public import SpherePacking7.E7
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! A half-open fundamental parallelepiped for the minimum-two model of E₇.
The three pivot coordinates specify the word. All seven remaining
integer quotients are forced, including on the faces of the box. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Classical

namespace SpherePacking7.E7

theorem sub_closed (x : Space) (hx : x ∈ points) (y : Space) (hy : y ∈ points) :
    x + -y ∈ points := by
  obtain ⟨u,k,rfl⟩ := unpack hx
  obtain ⟨v,l,rfl⟩ := unpack hy
  obtain ⟨w,hw⟩ := closed_add u v
  let b : Grid := fun i => ((symbol u i : ℤ) - symbol v i) / 2
  have he : mark u + step 2 k + -(mark v + step 2 l) = mark w + step 2 (k-l+b) := by
    ext i
    have hm := hw i
    have hc : (symbol u i : ℤ) + k i * 2 + -((symbol v i : ℤ) + l i * 2) =
        (symbol w i : ℤ) + (k i - l i + b i) * 2 := by
      dsimp [b]
      omega
    simp only [PiLp.add_apply, PiLp.neg_apply, step_apply, mark_apply,
      Pi.add_apply, Pi.sub_apply]
    exact_mod_cast hc
  rw [he]
  apply generated

def lattice : AddSubgroup Space := AddSubgroup.ofSub points ⟨0,zero_mem⟩ sub_closed

@[simp] theorem mem_lattice {x : Space} : x ∈ lattice ↔ x ∈ points := Iff.rfl

def pivot (i : Axis) : Prop := i = 0 ∨ i = 1 ∨ i = 3
instance (i : Axis) : Decidable (pivot i) := by unfold pivot; infer_instance
def side (i : Axis) : ℝ := if pivot i then 1 else 2
def cell := rect 0 side

theorem side_le (i : Axis) : side i ≤ 2 := by
  unfold side
  split <;> norm_num

theorem cell_volume : volume.real cell = 16 := by
  unfold cell
  rw [real_rect _ (by intro i; unfold side; split <;> norm_num)]
  simp only [Axis, Fin.prod_univ_succ, Fin.prod_univ_zero]
  change (1:ℝ) * (1 * (2 * (1 * (2 * (2 * (2 * 1)))))) = 16
  norm_num

theorem cell_mem {x : Space} : x ∈ cell ↔ ∀ i, 0 ≤ x i ∧ x i < side i := by
  simp only [cell, rect, mem_ofPred, PiLp.zero_apply, zero_add]

theorem cell_sub : cell ⊆ cube 0 2 := by
  intro x hx i
  have h := cell_mem.mp hx i
  simpa only [PiLp.zero_apply, zero_add] using And.intro h.1 (lt_of_lt_of_le h.2 (side_le i))

def bit (x : ℝ) : Fin 2 := ⟨(⌊x⌋ % 2).toNat, by omega⟩

theorem choose_word (x : Space) :
    ∃ u, ∀ i, pivot i → symbol u i = (bit (x i)).val := by
  obtain ⟨u,h₀,h₁,h₃⟩ := signature_surj (bit (x 0)) (bit (x 1)) (bit (x 3))
  refine ⟨u,?_⟩
  rintro i (rfl|rfl|rfl)
  · exact h₀
  · exact h₁
  · exact h₃

theorem coord_shift (x : ℝ) (n : ℕ) (i : Axis) (hn : pivot i → n = (bit x).val) :
    ∃ k : ℤ, 0 ≤ (n:ℝ) + k*2 + x ∧ (n:ℝ) + k*2 + x < side i := by
  unfold side
  split_ifs with hp
  · specialize hn hp
    dsimp [bit] at hn
    let k : ℤ := (-⌊x⌋ - n) / 2
    have hi : (n:ℤ) + k*2 = -⌊x⌋ := by dsimp [k]; omega
    have hr : (n:ℝ) + k*2 = -(⌊x⌋:ℝ) := by exact_mod_cast hi
    refine ⟨k, ?_⟩
    rw [hr]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · refine ⟨-⌊((n:ℝ) + x)/2⌋, ?_⟩
    rw [Int.cast_neg]
    constructor <;> linarith [Int.floor_le (((n:ℝ) + x)/2), Int.lt_floor_add_one (((n:ℝ) + x)/2)]

theorem translate_into (x : Space) : ∃ g ∈ points, g + x ∈ cell := by
  obtain ⟨u,hu⟩ := choose_word x
  choose k hk using fun i => coord_shift (x i) (symbol u i) i (hu i)
  exact ⟨_,generated u k,cell_mem.mpr fun i => hk i⟩

theorem word_unique {x : Space} {u v : Word} {k l : Grid}
    (h : mark u + step 2 k + x ∈ cell) (h' : mark v + step 2 l + x ∈ cell)
    (i : Axis) (hi : pivot i) : symbol u i = symbol v i := by
  by_contra hn
  have hd := unequal_symbol_distance u v k l i hn
  have s : side i = 1 := by simp [side, hi]
  have a := cell_mem.mp h i
  have b := cell_mem.mp h' i
  rw [s,PiLp.add_apply] at a b
  rw [Real.dist_eq] at hd
  exact (not_lt.mpr hd) (abs_lt.mpr (by constructor <;> linarith))

theorem translate_unique {x g h : Space} (hg : g ∈ points) (hh : h ∈ points)
    (hg' : g + x ∈ cell) (hh' : h + x ∈ cell) : g = h := by
  obtain ⟨u,k,rfl⟩ := unpack hg
  obtain ⟨v,l,rfl⟩ := unpack hh
  have he := word_unique hg' hh'
  have huv := signature_inj u v (he 0 (.inl rfl)) (he 1 (.inr (.inl rfl))) (he 3 (.inr (.inr rfl)))
  subst v
  have hp : SamePeriod 2 (mark u + step 2 k + x) (mark u + step 2 l + x) :=
    ⟨l-k,by rw [step_sub]; abel⟩
  exact add_right_cancel (hp.unique (by norm_num) (cell_sub hg') (cell_sub hh'))

theorem fundamental : IsAddFundamentalDomain lattice cell volume := by
  refine IsAddFundamentalDomain.mk' (measurable_rect _ _).nullMeasurableSet ?_
  intro x
  obtain ⟨g,hg,hc⟩ := translate_into x
  refine ⟨⟨g,hg⟩,hc,?_⟩
  intro h hh
  exact Subtype.ext (translate_unique h.property hg hh hc)

end SpherePacking7.E7
