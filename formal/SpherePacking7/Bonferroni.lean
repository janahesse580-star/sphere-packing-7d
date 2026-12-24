module

public import SpherePacking7.Ordered
public import SpherePacking7.Averaging

/-! Third-order inclusion–exclusion for finite families of measurable bounded sets, with ordered multiplicities. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

namespace Bonferroni

variable {α : Type}

theorem pair_count (s : Finset α) :
    pairs s (fun _ _ => 1) = (s.card:ℝ) * (s.card-1:ℝ) := by
  have he : ∀ i ∈ s, (∑ _ ∈ s.erase i, (1:ℝ)) = (s.card:ℝ) - 1 := by
    intro i hi
    have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hi,Nat.cast_sub hp,
      Nat.cast_one,mul_one]
  rw [pairs,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

theorem triple_count (s : Finset α) : trips s (fun _ _ _ => 1) =
    (s.card:ℝ) * (s.card-1:ℝ) * (s.card-2:ℝ) := by
  rw [trips_pair s (fun _ _ => 1),pair_count,mul_comm]

theorem number (n : ℕ) (h : 0 < n) :
    (1:ℝ) ≤ n - (n:ℝ)*(n-1:ℝ)/2 + (n:ℝ)*(n-1:ℝ)*(n-2:ℝ)/6 := by
  by_cases hn : n < 3
  · rcases show n = 1 ∨ n = 2 by omega with rfl|rfl <;> norm_num
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
  have h₁ : 0 ≤ (n:ℝ) - 1 := by linarith
  have h₂ : 0 ≤ (n:ℝ) - 2 := by linarith
  linarith [mul_nonneg (mul_nonneg h₁ h₂) (sub_nonneg.mpr h3)]

def I (A : Set Space) := A.indicator (1 : Space → ℝ)

def union (s : Finset α) (A : α → Set Space) := ⋃ i ∈ s, A i

def terms (s : Finset α) (A : α → Set Space) (z : Space) :=
  (∑ i ∈ s, I (A i) z) - pairs s (fun i j => I (A i ∩ A j) z)/2 +
    trips s (fun i j k => I (A i ∩ (A j ∩ A k)) z)/6

theorem pointwise (s : Finset α) (A : α → Set Space) (z : Space) :
    I (union s A) z ≤ terms s A z := by
  let p := fun i => z ∈ A i
  let t := s.filter p
  have h₁ : (∑ i ∈ s, I (A i) z) = (t.card:ℝ) := by
    have he : (∑ _i ∈ t, (1:ℝ)) = (t.card:ℝ) := by simp
    rw [← he]
    simp only [t,p,I,Set.indicator_apply,Pi.one_apply,Finset.sum_filter]
  have h₂ : pairs s (fun i j => I (A i ∩ A j) z) = pairs t (fun _ _ => 1) := by
    rw [pairs_filter s p]
    simp [I,p,Set.indicator_apply]
  have h₃ : trips s (fun i j k => I (A i ∩ (A j ∩ A k)) z) = trips t (fun _ _ _ => 1) := by
    rw [trips_filter s p]
    simp [I,p,Set.indicator_apply]
  rw [terms,h₁,h₂,h₃,pair_count,triple_count]
  by_cases hz : z ∈ union s A
  · obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp hz
    rw [I,Set.indicator_of_mem hz, Pi.one_apply]
    exact number _ (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ha⟩⟩)
  · have ht : t = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => hz ?_
      obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hi
      exact mem_iUnion₂.mpr ⟨i,hu,hv⟩
    rw [I,Set.indicator_of_notMem hz,ht]
    norm_num

variable {A : α → Set Space} {s : Finset α}

theorem terms_integral (s : Finset α)
    (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ∞) :
    Integrable (terms s A) volume ∧
    (∫ z, terms s A z) = (∑ i ∈ s, volume.real (A i)) -
      pairs s (fun i j => volume.real (A i ∩ A j))/2 +
      trips s (fun i j k => volume.real (A i ∩ (A j ∩ A k)))/6 := by
  have h₁ (i : α) : Integrable (I (A i)) volume := one_integrable (hm i) (hf i)
  have h₂ (i j : α) : Integrable (I (A i ∩ A j)) volume :=
    one_integrable ((hm i).inter (hm j)) (measure_ne_top_of_subset inter_subset_left (hf i))
  have h₃ (i j k : α) : Integrable (I (A i ∩ (A j ∩ A k))) volume :=
    one_integrable ((hm i).inter ((hm j).inter (hm k)))
      (measure_ne_top_of_subset inter_subset_left (hf i))
  have b₁ : Integrable (fun z => ∑ i ∈ s, I (A i) z) volume :=
    integrable_finsetSum _ (fun i _ => h₁ i)
  have b₂ (i : α) : Integrable (fun z => ∑ j ∈ s.erase i, I (A i ∩ A j) z) volume :=
    integrable_finsetSum _ (fun j _ => h₂ i j)
  have b₃ (i j : α) : Integrable
      (fun z => ∑ k ∈ (s.erase i).erase j, I (A i ∩ (A j ∩ A k)) z) volume :=
    integrable_finsetSum _ (fun k _ => h₃ i j k)
  have b₄ (i : α) : Integrable
      (fun z => pairs (s.erase i) (fun j k => I (A i ∩ (A j ∩ A k)) z)) volume :=
    integrable_finsetSum _ (fun j _ => b₃ i j)
  have bp : Integrable (fun z => pairs s (fun i j => I (A i ∩ A j) z)) volume :=
    integrable_finsetSum _ (fun i _ => b₂ i)
  have bt : Integrable (fun z => trips s (fun i j k => I (A i ∩ (A j ∩ A k)) z)) volume :=
    integrable_finsetSum _ (fun i _ => b₄ i)
  refine ⟨(b₁.sub (bp.div_const 2)).add (bt.div_const 6),?_⟩
  unfold terms
  have hd : Integrable (fun z => (∑ i ∈ s, I (A i) z) -
      pairs s (fun i j => I (A i ∩ A j) z)/2) volume := b₁.sub (bp.div_const 2)
  rw [integral_add hd (bt.div_const 6),integral_sub b₁ (bp.div_const 2),
    integral_div, integral_div]
  unfold trips pairs
  unfold pairs at b₄
  rw [integral_finsetSum s (fun i _ => h₁ i),
      integral_finsetSum s (fun i _ => b₂ i),integral_finsetSum s (fun i _ => b₄ i)]
  simp_rw [fun i => integral_finsetSum (s.erase i) (fun j _ => h₂ i j),
    fun i => integral_finsetSum (s.erase i) (fun j _ => b₃ i j),
    fun i j => integral_finsetSum ((s.erase i).erase j) (fun k _ => h₃ i j k)]
  simp only [I,integral_indicator_one (hm _),integral_indicator_one ((hm _).inter (hm _)),
    integral_indicator_one ((hm _).inter ((hm _).inter (hm _)))]

theorem volume_le (s : Finset α) (hm : ∀ i, MeasurableSet (A i)) (hf : ∀ i, volume (A i) ≠ ∞) :
    volume.real (union s A) ≤ (∑ i ∈ s, volume.real (A i)) -
      pairs s (fun i j => volume.real (A i ∩ A j))/2 +
      trips s (fun i j k => volume.real (A i ∩ (A j ∩ A k)))/6 := by
  have hu : MeasurableSet (union s A) := MeasurableSet.biUnion s.countable_toSet fun i _ => hm i
  have hu' : volume (union s A) ≠ ∞ :=
    (lt_of_le_of_lt (measure_biUnion_finset_le s A) (ENNReal.sum_lt_top.mpr fun i _ => (hf i).lt_top)).ne
  have ht := terms_integral s hm hf
  rw [← ht.2,← integral_indicator_one (μ := volume) hu]
  exact integral_mono (one_integrable hu hu') ht.1 (pointwise _ _)

end Bonferroni
end SpherePacking7
