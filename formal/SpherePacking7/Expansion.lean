module

public import SpherePacking7.Kernels
public import SpherePacking7.Ordered

/-! Cyclic averaging with multiplicity. All three classes of repeated indices are accounted for before dividing by six. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

abbrev TriFun := ℝ → ℝ → ℝ → ℝ

def mean3 (F : TriFun) (a b c : ℝ) := (F a b c + F b c a + F c a b)/3

def lift3 {α : Type} (u : α → α → ℝ) (F : TriFun) (i j k : α) :=
  F (u i j) (u i k) (u j k)

def layerD (l : Family) :=
  (mean3 (anchor l) 1 1 1 + 2 * anchorLin l 1 + anchorC l)/6
def layerP (l : Family) (u : ℝ) :=
  mean3 (anchor l) 1 u u + 2/3 * anchorLin l u
def layerT (l : Family) := mean3 (anchor l)

def starD := localC/6
def starP (t : ℝ) := (2*localLin t + localK t t 1)/3
def starT := mean3 localK

variable {α : Type} {s : Finset α} {v : α → Space}

def dot (v : α → Space) (i j : α) := ⟪v i,v j⟫

theorem dot_swap (v : α → Space) (i j : α) : dot v i j = dot v j i := real_inner_comm _ _
theorem dot_one (hv : ∀ i ∈ s, ‖v i‖ = 1) {i : α} (hi : i ∈ s) : dot v i i = 1 := by
  rw [dot,real_inner_self_eq_norm_sq,hv i hi,one_pow]

theorem mean_diag (F : TriFun) (u : ℝ) : mean3 F u u u = F u u u := by
  unfold mean3
  ring

theorem mean_repeat (F : TriFun) (u : ℝ) :
    3 * mean3 F 1 u u = F 1 u u + F u 1 u + F u u 1 := by
  unfold mean3
  ring

theorem mean_six {F : TriFun} (h : ∀ a b c, F a b c = F b a c) (u v w : ℝ) :
    mean3 F u v w = (F u v w + F v u w + F v w u + F w v u + F w u v + F u w v)/6 := by
  rw [h v u w, h w v u, h u w v]
  unfold mean3
  ring

theorem trips_mean (s : Finset α) (v : α → Space) (F : TriFun) :
    trips s (lift3 (dot v) (mean3 F)) = trips s (lift3 (dot v) F) := by
  let T := lift3 (dot v) F
  have he : lift3 (dot v) (mean3 F) =
      fun i j k => (T i j k + T k i j + T j k i)/3 := by
    funext i j k
    simp only [T,lift3,mean3]
    rw [dot_swap v k i,dot_swap v k j,dot_swap v j i]
  rw [he,trips_div,trips_add,trips_add,trips_cycle' s T,trips_cycle s T]
  change (trips s T + trips s T + trips s T)/3 = trips s T
  ring

theorem all_triples (hv : ∀ i ∈ s, ‖v i‖ = 1) (F : TriFun) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, lift3 (dot v) F i j k) =
      (∑ _i ∈ s, mean3 F 1 1 1) + 3 * pairs s (fun i j => mean3 F 1 (dot v i j) (dot v i j))
      + trips s (lift3 (dot v) (mean3 F)) := by
  rw [split_trips s (lift3 (dot v) F), trips_mean]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by simp only [lift3,dot_one hv hi,mean_diag]
  · rw [← pairs_mul]
    refine pairs_congr fun i hi j hj _ => ?_
    simp only [lift3, dot_one hv hi, dot_one hv hj, dot_swap v j i,mean3]
    ring

theorem repeated_anchor (hv : ∀ i ∈ s, ‖v i‖ = 1) (F : TriFun) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, ∑ k ∈ s.erase i, lift3 (dot v) F i j k) =
      pairs s (fun i j => F (dot v i j) (dot v i j) 1) +
      trips s (lift3 (dot v) (mean3 F)) := by
  rw [trips_mean,trips, pairs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [split_pairs (s.erase i) (lift3 (dot v) F i)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lift3,dot_one hv (Finset.mem_erase.mp hj).2]

theorem layer_expansion (hv : ∀ i ∈ s, ‖v i‖ = 1) (l : Family) :
    0 ≤ (∑ _i ∈ s, layerD l) + pairs s (fun i j => layerP l (dot v i j))/2 +
      trips s (lift3 (dot v) (layerT l))/6 := by
  have h : 0 ≤ ∑ i ∈ s, ((∑ j ∈ s, ∑ k ∈ s, lift3 (dot v) (anchor l) i j k) +
      2 * (∑ j ∈ s, anchorLin l (dot v i j)) + anchorC l) :=
    Finset.sum_nonneg fun i hi => anchor_nonneg (hv i hi) hv l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, all_triples hv,
    split_pairs s (fun i j => anchorLin l (dot v i j))] at h
  have he : ∑ i ∈ s, anchorLin l (dot v i i) = ∑ _i ∈ s, anchorLin l 1 :=
    Finset.sum_congr rfl fun i hi => by rw [dot_one hv hi]
  rw [he] at h
  unfold layerD layerP layerT
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,pairs_add,pairs_mul]
  linarith

theorem star_expansion (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    0 ≤ (∑ _i ∈ s, starD) + pairs s (fun i j => starP (dot v i j))/2 +
      trips s (lift3 (dot v) starT)/6 := by
  have h : 0 ≤ ∑ i ∈ s, ((∑ j ∈ s.erase i, ∑ k ∈ s.erase i, lift3 (dot v) localK i j k) +
      2 * (∑ j ∈ s.erase i, localLin (dot v i j)) + localC) :=
    Finset.sum_nonneg fun i hi => local_nonneg (hv i hi)
      (s:=s.erase i) (v:=v) (fun _ hj => hv _ (Finset.mem_erase.mp hj).2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,repeated_anchor hv] at h
  unfold starD starP starT
  rw [← Finset.sum_div,pairs_div,pairs_add,pairs_mul]
  change 0 ≤ _ + 2 * pairs s (fun i j => localLin (dot v i j)) + _ at h
  linarith

theorem radial_expansion (hv : ∀ i ∈ s, ‖v i‖ = 1) (r : α → ℝ) :
    0 ≤ theta + (∑ i ∈ s, (radialLin (r i) + K₂ (r i) (r i) 1/2)) +
      pairs s (fun i j => K₂ (r i) (r j) (dot v i j))/2 := by
  have h := radial_nonneg hv r
  change 0 ≤ theta + _ + (∑ i ∈ s, ∑ j ∈ s, K₂ (r i) (r j) (dot v i j))/2 at h
  rw [split_pairs s (fun i j => K₂ (r i) (r j) (dot v i j))] at h
  have he : (∑ i ∈ s, K₂ (r i) (r i) (dot v i i)) = ∑ i ∈ s, K₂ (r i) (r i) 1 :=
    Finset.sum_congr rfl fun i hi => by rw [dot_one hv hi]
  rw [he] at h
  rw [Finset.sum_add_distrib,← Finset.sum_div]
  linarith

end SpherePacking7.R140
