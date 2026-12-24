module

public import SpherePacking7.Bonferroni
public import SpherePacking7.Neighbors

/-! The exact complement identity in the cutoff ball. Retaining equal-distance boundaries is harmless by almost-everywhere uniqueness. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

def cap (x y : Space) := ball x R ∩ {z | dist z y ≤ dist z x}

def capUnion {X : Set Space} (hX : IsPacking X) (x : Space) :=
  Bonferroni.union (nb hX x) (cap x)

def cap₁ (x i : Space) := volume.real (cap x i)
def cap₂ (x i j : Space) := volume.real (cap x i ∩ cap x j)
def cap₃ (x i j k : Space) := volume.real (cap x i ∩ (cap x j ∩ cap x k))

variable {X : Set Space} {x y z : Space}

theorem measurable_cap (x y : Space) : MeasurableSet (cap x y) :=
  measurableSet_ball.inter (isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)).measurableSet

theorem cap_finite (x y : Space) : volume (cap x y) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne

theorem cap_ineq (x y z : Space) :
    dist z y ≤ dist z x ↔ ‖y-x‖^2 ≤ 2 * ⟪z-x,y-x⟫ := by
  have he : dist z y = ‖(z-x)-(y-x)‖ := by rw [sub_sub_sub_cancel_right,dist_eq_norm]
  rw [he,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real (z-x) (y-x)]
  constructor <;> intro h <;> linarith

theorem cap_direction (hxy : x ≠ y) :
    z ∈ cap x y ↔ z ∈ ball x R ∧ dist x y/2 ≤ ⟪z-x,direction x y⟫ := by
  have hd := dist_pos.mpr hxy
  have he : ⟪z-x,y-x⟫ = dist x y * ⟪z-x,direction x y⟫ :=
    by rw [← real_inner_smul_right,direction_mul]
  simp only [cap, mem_inter_iff, mem_ofPred,cap_ineq,he,← dist_eq_norm,dist_comm y x]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hd.le]

theorem cap_empty (h : 2*R ≤ dist x y) : cap x y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz,he⟩
  change dist z y ≤ dist z x at he
  linarith [mem_ball.mp hz,dist_triangle x z y,dist_comm x z]

theorem capUnion_measurable (hX : IsPacking X) (x : Space) : MeasurableSet (capUnion hX x) :=
  MeasurableSet.biUnion (nb hX x).countable_toSet fun i _ => measurable_cap _ i

theorem capUnion_mem (hX : IsPacking X) :
    z ∈ capUnion hX x ↔ ∃ y ∈ nb hX x, z ∈ cap x y := by
  simp [capUnion,Bonferroni.union]

theorem capUnion_sub (hX : IsPacking X) (x : Space) : capUnion hX x ⊆ ball x R := by
  intro z hz
  obtain ⟨_,_,h⟩ := (capUnion_mem _).mp hz
  exact h.1

theorem capUnion_cover (hX : IsPacking X) (x : Space) :
    (vor X x ∩ ball x R) ∪ capUnion hX x = ball x R := by
  refine Subset.antisymm (union_subset inter_subset_right (capUnion_sub _ _)) ?_
  intro z hz
  by_cases h : z ∈ vor X x
  · exact Or.inl ⟨h,hz⟩
  change ¬ ∀ y ∈ X, dist z x ≤ dist z y at h
  push Not at h
  obtain ⟨y,hy,hxy⟩ := h
  have hd : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have he : dist x y < E₄ := by
    linarith [dist_triangle x z y,dist_comm x z,mem_ball.mp hz,two_R_lt_cut]
  exact Or.inr ((capUnion_mem hX).mpr ⟨y,(mem_nb hX).mpr ⟨hy,hd,he⟩,hz,hxy.le⟩)

theorem capUnion_null (hX : IsPacking X) (hx : x ∈ X) :
    AEDisjoint volume (vor X x ∩ ball x R) (capUnion hX x) := by
  suffices ht : ∀ᵐ z ∂volume, z ∉ (vor X x ∩ ball x R) ∩ capUnion hX x by
    simp only [ae_iff,not_not,ofPred_mem_eq] at ht
    exact ht
  filter_upwards [vor_ae_unique hX] with z hz
  rintro ⟨⟨hv,_⟩,hu⟩
  obtain ⟨y,hy,_,hd⟩ := (capUnion_mem hX).mp hu
  obtain ⟨hy,hne,_⟩ := (mem_nb hX).mp hy
  change dist z y ≤ dist z x at hd
  exact hne (hz x hx y hy hv (fun w hw => hd.trans (hv w hw)))

theorem cap_identity (hX : IsPacking X) (hx : x ∈ X) :
    volume.real (vor X x ∩ ball x R) + volume.real (capUnion hX x) = V * R^7 := by
  rw [← measureReal_union₀ (capUnion_measurable hX x).nullMeasurableSet
    (capUnion_null hX hx) (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
    (measure_ne_top_of_subset (capUnion_sub _ _) measure_ball_lt_top.ne),
    capUnion_cover, real_ball _ R_pos.le, mul_comm]

theorem cap_bonferroni (hX : IsPacking X) (x : Space) :
    volume.real (capUnion hX x) ≤ (∑ i ∈ nb hX x, cap₁ x i) -
      pairs (nb hX x) (cap₂ x)/2 + trips (nb hX x) (cap₃ x)/6 :=
  Bonferroni.volume_le _ (measurable_cap x) (cap_finite x)

theorem exterior_assembly (hX : IsPacking X) (hx : x ∈ X) (hs : Saturated X)
    (he : Fext * volume.real (vor X x) ≤ volume.real (vor X x \ ball x R)) :
    V * R^7 - volume.real (capUnion hX x) ≤ (1-Fext) * volume.real (vor X x) := by
  have ht := measureReal_inter_add_sdiff (μ:=volume) (s:=vor X x) (t:=ball x R)
    measurableSet_ball (hs.vor_finite x)
  linarith [cap_identity hX hx]

end SpherePacking7
