module

public import SpherePacking7.Voronoi
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Two fundamental domains of the same period group yield the exact cell identity. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal Pointwise

namespace SpherePacking7

def stepHom (a : ℝ) : Grid →+ Space where
  toFun := step a
  map_zero' := step_zero a
  map_add' := step_add a

def periods (a : ℝ) := (stepHom a).range

instance (a : ℝ) : Countable (periods a) :=
  (Set.countable_range (step a)).to_subtype

variable {X : Set Space} {a : ℝ} {x y z : Space}

theorem periods.mem_iff (p : Space) : p ∈ periods a ↔ ∃ k, step a k = p := Iff.rfl

theorem periods.same (g : periods a) (x : Space) : SamePeriod a x (g +ᵥ x) := by
  obtain ⟨k,hk⟩ := (periods.mem_iff _).mp g.2
  exact ⟨k,by rw [hk, add_comm]; rfl⟩

theorem periods.translate (hxy : SamePeriod a x y) : ∃ g : periods a, g +ᵥ x = y := by
  obtain ⟨k,rfl⟩ := hxy
  refine ⟨⟨step a k,⟨k,rfl⟩⟩,?_⟩
  exact add_comm _ _

theorem periods.eq_of_reps (ha : 0 < a) (g h : periods a) (hx : x ∈ cube 0 a)
    (hy : y ∈ cube 0 a) (he : g +ᵥ x = h +ᵥ y) : g = h := by
  have h1 := periods.same g x
  rw [he] at h1
  have h2 := (h1.trans (periods.same h y).symm).unique ha hx hy
  subst y
  exact Subtype.ext (add_right_cancel (show g.val + x = h.val + x from he))

theorem periods.cube_fundamental (ha : 0 < a) :
    IsAddFundamentalDomain (periods a) (cube 0 a) volume := by
  refine IsAddFundamentalDomain.mk' (measurable_cube _ _).nullMeasurableSet ?_
  intro x
  obtain ⟨g,hg⟩ := periods.translate (same_wrap 0 a x)
  have hc : g +ᵥ x ∈ cube 0 a := by rw [hg]; exact wrap_mem _ ha x
  refine ⟨g,hc,?_⟩
  intro h hh
  have h1 := (periods.same h x).symm.trans (same_wrap 0 a x)
  have he := h1.unique ha hh (wrap_mem 0 ha x)
  exact Subtype.ext (add_right_cancel (show h.val + x = g.val + x from he.trans hg.symm))

theorem Cubic.vor_translate (hc : Cubic a X) (hz : z ∈ vor X x) (g : periods a) :
    g +ᵥ z ∈ vor X (g +ᵥ x) := by
  obtain ⟨k,hk⟩ := (periods.mem_iff _).mp g.2
  change g.val + z ∈ vor X (g.val + x)
  rw [← hk, add_comm _ z, add_comm _ x]
  exact hc.vor_add hz k

def cellTile (hX : IsPacking X) (ha : 0 < a) : Set Space :=
  ⋃ x ∈ inCube hX 0 ha.le, vor X x

theorem cellTile_mem (hX : IsPacking X) (ha : 0 < a) :
    z ∈ cellTile hX ha ↔ ∃ x ∈ inCube hX 0 ha.le, z ∈ vor X x := by
  simp [cellTile]

theorem cellTile_measurable (hX : IsPacking X) (ha : 0 < a) :
    MeasurableSet (cellTile hX ha) :=
  MeasurableSet.biUnion (inCube hX 0 ha.le).countable_toSet fun x _ => vor_measurable _ x

theorem cellTile_volume (hX : IsPacking X) (ha : 0 < a) :
    volume (cellTile hX ha) = ∑ x ∈ inCube hX 0 ha.le, volume (vor X x) := by
  unfold cellTile
  refine measure_biUnion_finset₀ ?_ (fun x _ => (vor_measurable _ x).nullMeasurableSet)
  intro x hx y hy hne
  exact vor_aedisjoint ((mem_inCube hX _ _).mp hx).1 ((mem_inCube hX _ _).mp hy).1 hne

theorem cellTile_cover (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) (hs : Saturated X)
    (z : Space) : ∃ g : periods a, g +ᵥ z ∈ cellTile hX ha := by
  obtain ⟨x,hx,hz⟩ := hs.nearest hX z
  obtain ⟨g,hg⟩ := periods.translate (same_wrap 0 a x)
  refine ⟨g, (cellTile_mem _ _).mpr ⟨g +ᵥ x,?_,hc.vor_translate hz g⟩⟩
  rw [hg,mem_inCube]
  exact ⟨hc.wrap_in hx _,wrap_mem _ ha _⟩

theorem cellTile_disjoint (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X)
    (g h : periods a) (hne : g ≠ h) :
    AEDisjoint volume (g +ᵥ cellTile hX ha) (h +ᵥ cellTile hX ha) := by
  suffices ht : ∀ᵐ z ∂volume, z ∉ (g +ᵥ cellTile hX ha) ∩ (h +ᵥ cellTile hX ha) by
    simp only [ae_iff, not_not, ofPred_mem_eq] at ht
    exact ht
  filter_upwards [vor_ae_unique hX] with z hz
  rintro ⟨hg,hh⟩
  obtain ⟨p,hp,rfl⟩ := Set.mem_vadd_set.mp hg
  obtain ⟨q,hq,he⟩ := Set.mem_vadd_set.mp hh
  obtain ⟨x,hx,hpx⟩ := (cellTile_mem _ _).mp hp
  obtain ⟨y,hy,hqy⟩ := (cellTile_mem _ _).mp hq
  rw [mem_inCube] at hx hy
  have hq' := hc.vor_translate hqy h
  rw [he] at hq'
  have ht := hz _ (hc.of_same (periods.same g x) hx.1) _ (hc.of_same (periods.same h y) hy.1)
    (hc.vor_translate hpx g) hq'
  exact hne (periods.eq_of_reps ha _ _ hx.2 hy.2 ht)

theorem cellTile_fundamental (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X)
    (hs : Saturated X) : IsAddFundamentalDomain (periods a) (cellTile hX ha) volume where
  nullMeasurableSet := (cellTile_measurable _ _).nullMeasurableSet
  ae_covers := Eventually.of_forall (cellTile_cover hX ha hc hs)
  aedisjoint := fun g h => cellTile_disjoint hX ha hc g h

theorem sum_vor_volume (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) (hs : Saturated X) :
    ∑ x ∈ inCube hX 0 ha.le, volume.real (vor X x) = a^7 := by
  have ht := (cellTile_fundamental hX ha hc hs).measure_eq (periods.cube_fundamental ha)
  rw [← real_cube 0 ha.le]
  simp only [measureReal_def]
  rw [← ht, cellTile_volume, ENNReal.toReal_sum (fun x _ => hs.vor_finite x)]

end SpherePacking7
