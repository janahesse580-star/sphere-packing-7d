module

public import SpherePacking7.Expansion
public import SpherePacking7.Counts

/-! Each eligible pair pays once per third index. The three eligible windows are exactly the three nested shell prefixes. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

def edge : Family → ℝ := ![E₁,E₂,E₃]
def quota : Family → ℕ := ![144,220,414]

theorem edge_le (l : Family) : edge l ≤ E₄ := by
  fin_cases l <;> norm_num [edge,E₁,E₂,E₃,E₄]

theorem cut_iff (d : ℝ) (l : Family) : (shell d).val ≤ l.val ↔ d < edge l := by
  have hm := cut_order.2.1
  have hn := cut_order.2.2.1
  fin_cases l <;> norm_num [shell,edge] <;> split_ifs <;> norm_num <;> linarith

theorem quota_bound {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) (l : Family) :
    (near hX x (edge l)).card ≤ quota l := by
  fin_cases l
  · exact Code.count₁ hX hx
  · exact Code.count₂ hX hx
  · exact Code.count₃ hX hx

theorem nested_near {X : Set Space} (hX : IsPacking X) (x : Space) (l : Family) :
    near hX x (edge l) = (nb hX x).filter (fun y => (shell (dist x y)).val ≤ l.val) := by
  ext y
  rw [mem_near,Finset.mem_filter,mem_nb,cut_iff]
  exact ⟨fun ⟨hy,hne,h⟩ => ⟨⟨hy,hne,h.trans_le (edge_le l)⟩,h⟩,
    fun ⟨⟨hy,hne,_⟩,h⟩ => ⟨hy,hne,h⟩⟩

theorem first_near {X : Set Space} (hX : IsPacking X) (x : Space) :
    near hX x E₁ = (nb hX x).filter (fun y => shell (dist x y) = 0) := by
  change near hX x (edge 0) = _
  rw [nested_near]
  ext y
  simp only [Finset.mem_filter, cut_iff, shell_zero]
  rfl

def pricePair (l : Family) (t : ℝ) := ((quota l:ℝ)-2) * toll l t

def priceTriple (l : Family) (a b c : ℝ) := toll l a + toll l b + toll l c

variable {α : Type} {s : Finset α} {v : α → Space}

theorem price_sum (s : Finset α) (v : α → Space) (l : Family) :
    trips s (lift3 (dot v) (priceTriple l)) =
    3 * ((s.card:ℝ)-2) * pairs s (fun i j => toll l (dot v i j)) := by
  let f := fun i j => toll l (dot v i j)
  let F := fun i j (_ : α) => f i j
  have he : lift3 (dot v) (priceTriple l) =
      fun i j k => F i j k + F k i j + F j k i := by
    funext i j k
    simp only [lift3,priceTriple,F,f]
    rw [dot_swap v k i]
  rw [he,trips_add,trips_add,trips_cycle' s F,trips_cycle s F]
  have ht : trips s F = ((s.card:ℝ)-2) * pairs s f := trips_pair s f
  rw [ht]
  dsimp [f]
  ring

theorem payment (s : Finset α) (v : α → Space) (l : Family) (hn : s.card ≤ quota l) :
    trips s (lift3 (dot v) (priceTriple l)) / 6 ≤
      pairs s (fun i j => pricePair l (dot v i j)) / 2 := by
  have h0 : 0 ≤ pairs s (fun i j => toll l (dot v i j)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => toll_nonneg _ _
  have hi : (s.card:ℝ) ≤ quota l := by exact_mod_cast hn
  rw [price_sum]
  unfold pricePair
  rw [pairs_mul]
  linarith [mul_le_mul_of_nonneg_right hi h0]

def energy (s : Finset α) (D : α → ℝ) (P : α → α → ℝ) (T : α → α → α → ℝ) :=
  (∑ i ∈ s, D i) + pairs s P/2 + trips s T/6

theorem energy_add (s : Finset α) (D D' : α → ℝ) (P P' : α → α → ℝ)
    (T T' : α → α → α → ℝ) :
    energy s (fun i => D i + D' i) (fun i j => P i j + P' i j)
      (fun i j k => T i j k + T' i j k) = energy s D P T + energy s D' P' T' := by
  rw [energy,Finset.sum_add_distrib,pairs_add,trips_add]
  unfold energy
  ring

theorem energy_sum {ι : Type} [Fintype ι] (s : Finset α) (D : ι → α → ℝ)
    (P : ι → α → α → ℝ) (T : ι → α → α → α → ℝ) :
    energy s (fun i => ∑ l, D l i) (fun i j => ∑ l, P l i j)
      (fun i j k => ∑ l, T l i j k) = ∑ l, energy s (D l) (P l) (T l) := by
  have hp (r : Finset α) (F : ι → α → α → ℝ) :
      pairs r (fun i j => ∑ l, F l i j) = ∑ l, pairs r (F l) := by
    unfold pairs
    rw [Finset.sum_comm (s:=Finset.univ) (t:=r)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have ht : trips s (fun i j k => ∑ l, T l i j k) = ∑ l, trips s (T l) := by
    unfold trips
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    exact Finset.sum_congr rfl fun i _ => hp _ (fun l => T l i)
  unfold energy
  rw [hp _ P, ht, Finset.sum_comm (s:=s) (t:=Finset.univ)]
  simp only [Finset.sum_add_distrib,← Finset.sum_div]

theorem energy_filter (s : Finset α) (p : α → Prop) [DecidablePred p] (D : α → ℝ)
    (P : α → α → ℝ) (T : α → α → α → ℝ) :
    energy (s.filter p) D P T = energy s (fun i => if p i then D i else 0)
      (fun i j => if p i ∧ p j then P i j else 0)
      (fun i j k => if p i ∧ p j ∧ p k then T i j k else 0) := by
  rw [energy, Finset.sum_filter,pairs_filter,trips_filter]
  rfl

theorem paid_layer (hv : ∀ i ∈ s, ‖v i‖ = 1) (l : Family) (hn : s.card ≤ quota l) :
    0 ≤ energy s (fun _ => layerD l)
      (fun i j => layerP l (dot v i j) + pricePair l (dot v i j))
      (fun i j k => lift3 (dot v) (layerT l) i j k - lift3 (dot v) (priceTriple l) i j k) := by
  rw [energy,pairs_add,trips_sub]
  linarith [layer_expansion hv l,payment s v l hn]

end SpherePacking7.R140
