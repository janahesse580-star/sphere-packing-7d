module

public import SpherePacking7.FanTile

/-! A compact convex domain given by its active-at-exit inequalities. Constraints through the apex require no special cases in the measure argument. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {n : ℕ} {S : Set (E n)} {p y : E n} {N : Finset (E n)}

structure Form (S : Set (E n)) (p : E n) (N : Finset (E n)) : Prop where
  compact : IsCompact S
  convex : Convex ℝ S
  mem : p ∈ S
  nonzero : ∀ a ∈ N, a ≠ 0
  limit : ∀ a ∈ N, ∀ z ∈ S, score p a z ≤ 1
  extend : ∀ z ∈ S, ∀ t : ℝ, 0 < t →
    (∀ a ∈ N, score p a (ray p z t) ≤ 1) → ray p z t ∈ S

namespace Form

theorem positive (h : Form S p N) (hy : y ∈ S) (hne : y ≠ p) :
    ∃ a ∈ N, 0 < score p a y := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball p).mp h.compact.isBounded
  have h₀ : 0 < r := by simpa using mem_ball.mp (hr h.mem)
  have hd := dist_pos.mpr hne
  have ht : 0 < r / dist y p := div_pos h₀ hd
  by_contra! hn
  have he := h.extend y hy _ ht (by
    intro a ha
    rw [score_ray]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (hn a ha)).trans zero_le_one)
  have hh := mem_ball.mp (hr he)
  rw [dist_ray p y ht.le,div_mul_cancel₀ _ hd.ne'] at hh
  exact (lt_irrefl _ hh)

theorem covers (h : Form S p N) (hy : y ∈ S) (hne : y ≠ p) :
    ∃ a ∈ N, y ∈ tile S p a := by
  obtain ⟨b,hb,hb'⟩ := h.positive hy hne
  obtain ⟨a,ha,he⟩ := N.exists_max_image (fun a => score p a y) ⟨b,hb⟩
  have hh := hb'.trans_le (he b hb)
  refine ⟨a,ha,hh,h.limit a ha _ hy,h.extend _ hy _ (inv_pos.mpr hh) ?_⟩
  intro c hc
  rw [score_ray,inv_mul_le_iff₀ hh,mul_one]
  exact he c hc

theorem unique (h : Form S p N) :
    ∀ᵐ z ∂volume, ∀ a ∈ N, ∀ b ∈ N, z ∈ tile S p a → z ∈ tile S p b → a = b := by
  refine (ae_ball_iff N.countable_toSet).mpr fun a ha =>
    (ae_ball_iff N.countable_toSet).mpr fun b hb => ?_
  rcases eq_or_ne a b with rfl|hne
  · exact Eventually.of_forall fun _ _ _ => rfl
  have hh : ∀ᵐ z ∂volume, score p a z ≠ score p b z := by
    rw [ae_iff]
    simpa using score_null p hne
  filter_upwards [hh] with z hz
  intro h₁ h₂
  exact (hz (le_antisymm (tile_max h₂ (h.limit _ ha)) (tile_max h₁ (h.limit _ hb)))).elim

theorem tiles (h : Form S p N) [Nontrivial (E n)] (f : E n → ℝ) :
    S.indicator f =ᵐ[volume] fun z => ∑ a ∈ N, (tile S p a).indicator f z := by
  have h₀ : ∀ᵐ z ∂volume, z ≠ p := by simp [ae_iff]
  filter_upwards [h₀,h.unique] with z hz hu
  by_cases hs : z ∈ S
  · obtain ⟨a,ha,ht⟩ := h.covers hs hz
    rw [Finset.sum_eq_single_of_mem a ha,indicator_of_mem hs,indicator_of_mem ht]
    intro b hb hne
    exact indicator_of_notMem (fun hw => hne (hu b hb a ha hw ht)) _
  · rw [indicator_of_notMem hs]
    symm
    exact Finset.sum_eq_zero fun b _ => indicator_of_notMem (fun hw =>
      hs (tile_sub h.convex h.mem b hw)) _

theorem integral (h : Form S p N) [Nontrivial (E n)] {f : E n → ℝ}
    (hf : IntegrableOn f S) :
    (∫ z in S, f z) = ∑ a ∈ N, ∫ z in tile S p a, f z := by
  have hm := h.compact.measurableSet
  rw [← integral_indicator hm,integral_congr_ae (h.tiles f),integral_finsetSum]
  · exact Finset.sum_congr rfl fun a _ => integral_indicator (tile_measurable hm p a)
  · intro a _
    exact (integrable_indicator_iff (tile_measurable hm p a)).mpr
      (hf.mono_set (tile_sub h.convex h.mem a))

end Form
end SpherePacking7.Fan
