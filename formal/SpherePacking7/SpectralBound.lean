module

public import SpherePacking7.ZeroFrequency
public import SpherePacking7.Assembly

/-! Truncation in physical space. Every point, including a translate of the same motif point, occurs precisely once. Only the actual diagonal is removed. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

variable {X : Set Space} {x y : Space} {a : ℝ}

def orbit (a : ℝ) (y : Space) (k : Grid) := y + step a k

theorem orbit_injective (ha : 0 < a) (y : Space) : Function.Injective (orbit a y) := by
  intro k l he
  by_contra hne
  have h := step_separated ha.le hne
  rw [show step a k = step a l from add_left_cancel he,dist_self] at h
  exact ha.not_ge h

def nodes (ha : 0 < a) (T : Finset Space) (y : Space) : Finset Grid :=
  T.preimage (orbit a y) (orbit_injective ha y).injOn

theorem mem_nodes (ha : 0 < a) {T : Finset Space} {k : Grid} :
    k ∈ nodes ha T y ↔ orbit a y k ∈ T := Finset.mem_preimage

theorem gGrid_eq (a : ℝ) (x y : Space) (k : Grid) :
    gGrid a (y-x) k = g (dist x (orbit a y k)) := by
  rw [gGrid,dist_comm,dist_eq_norm,orbit]
  congr 2
  abel

theorem reindex (ha : 0 < a) (hX : IsPacking X) (hc : Cubic a X)
    (T : Finset Space) (hT : ∀ z ∈ T, z ∈ X) (x : Space) :
    ∑ y ∈ inCube hX 0 ha.le, ∑ k ∈ nodes ha T y, gGrid a (y-x) k =
      ∑ z ∈ T, g (dist x z) := by
  rw [Finset.sum_sigma' (σ:=fun _ : Space => Grid)]
  refine Finset.sum_bij (fun p _ => orbit a p.1 p.2) ?_ ?_ ?_ (fun p _ => gGrid_eq a x p.1 p.2)
  · exact fun p hp => (mem_nodes ha).mp (Finset.mem_sigma.mp hp).2
  · rintro ⟨y,k⟩ hp ⟨z,l⟩ hq he
    change orbit a y k = orbit a z l at he
    have hy : SamePeriod a y (orbit a z l) := ⟨k,he⟩
    have hz : SamePeriod a z (orbit a z l) := ⟨l,rfl⟩
    have hyz : y = z := (hy.trans hz.symm).unique ha
      ((mem_inCube hX 0 ha.le).mp (Finset.mem_sigma.mp hp).1).2
      ((mem_inCube hX 0 ha.le).mp (Finset.mem_sigma.mp hq).1).2
    subst z
    rw [orbit_injective ha y he]
  · intro z hz
    obtain ⟨l,hl⟩ := (same_wrap 0 a z).symm
    refine ⟨⟨wrap 0 a z,l⟩,Finset.mem_sigma.mpr ⟨(mem_inCube _ _ _).mpr
      ⟨hc.wrap_in (hT z hz) 0,wrap_mem 0 ha z⟩,(mem_nodes ha).mpr ?_⟩,hl⟩
    change wrap 0 a z + step a l ∈ T
    rwa [hl]

theorem truncate_orbit (ha : 0 < a) (hX : IsPacking X) (hc : Cubic a X)
    (x : Space) (hy : y ∈ X) :
    ∑' k, gGrid a (y-x) k ≤ ∑ k ∈ nodes ha (insert x (nb hX x)) y, gGrid a (y-x) k := by
  have h := (gGrid_sum ha (y-x)).neg.sum_le_tsum (nodes ha (insert x (nb hX x)) y)
  simp only [Finset.sum_neg_distrib,tsum_neg,neg_le_neg_iff] at h
  apply h
  intro k hk
  rw [gGrid_eq]
  apply neg_nonneg.mpr
  apply g_far
  by_contra! hf
  refine hk ((mem_nodes ha).mpr ?_)
  by_cases he : x = orbit a y k
  · exact Finset.mem_insert.mpr (.inl he.symm)
  exact Finset.mem_insert.mpr (.inr ((mem_nb hX).mpr ⟨hc hy k,he,hf⟩))

theorem truncate_center (ha : 0 < a) (hX : IsPacking X) (hc : Cubic a X) (hx : x ∈ X) :
    ∑ y ∈ inCube hX 0 ha.le, ∑' k, gGrid a (y-x) k ≤ gSelf + localG hX g x := by
  have hT : ∀ z ∈ insert x (nb hX x), z ∈ X := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx
    · exact ((mem_nb hX).mp hz).1
  have hn : x ∉ nb hX x := fun h => ((mem_nb hX).mp h).2.1 rfl
  refine le_trans (Finset.sum_le_sum fun y hy =>
    truncate_orbit ha hX hc x ((mem_inCube hX _ _).mp hy).1) ?_
  rw [reindex ha hX hc _ hT,Finset.sum_insert hn,dist_self,g_zero,localG]

theorem spectral_bound (ha : 0 < a) (hX : IsPacking X) (hc : Cubic a X) :
    ((inCube hX 0 ha.le).card:ℝ)^2 / a^7 * gHatZero -
      (inCube hX 0 ha.le).card * gSelf ≤ ∑ x ∈ inCube hX 0 ha.le, localG hX g x := by
  have h := Finset.sum_le_sum (s:=inCube hX 0 ha.le) fun x hx =>
    truncate_center ha hX hc ((mem_inCube hX _ _).mp hx).1
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul] at h
  rw [sub_le_iff_le_add']
  exact (spectral_lower ha _).trans h

end SpherePacking7.Spectral
