module

public import SpherePacking7.FanShort
public import Mathlib.Analysis.Normed.Module.Connected

/-! The closed sets of directions maximizing each normal cover the punctured plane. Any partition into two nonempty classes has a common exit. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


def sector := {z : E 2 | ∀ a ∈ F.normals p, score p a z ≤ score p s.val z}

theorem sector_closed : IsClosed s.sector := by
  have h : s.sector = ⋂ a ∈ (↑(F.normals p) : Set (E 2)),
      {z | score p a z ≤ score p s.val z} := by ext z; simp [sector]
  rw [h]
  exact isClosed_biInter fun a _ => isClosed_le (cont_score _ _) (cont_score _ _)

theorem sector_hits (hp : F.Interior p) : (({p}ᶜ : Set (E 2)) ∩ s.sector).Nonempty := by
  have hy : s.point s.m ∈ F.region := s.point_mem ⟨s.lm,s.mr⟩
  have he : score p s.val (s.point s.m) = 1 := score_wall _ s.ne _
  refine ⟨s.point s.m,?_,?_⟩
  · change s.point s.m ≠ p
    intro h
    rw [h] at he
    simp [score] at he
  · intro a ha
    rw [he]
    exact (F.form hp.1).limit a ha _ hy

end Side

theorem positive_direction (hp : F.Interior p) {z : E 2} (hz : z ≠ p) :
    ∃ a ∈ F.normals p, 0 < score p a z := by
  by_contra! ha
  have hu := (F.interior_iff hp z).mpr fun b hb => (ha b hb).trans zero_le_one
  obtain ⟨b,hb,ht⟩ := (F.form hp.1).positive hu hz
  exact ht.not_ge (ha b hb)

theorem scaled_exit (hp : F.Interior p) {z a : E 2} (hz : z ≠ p)
    (ha : ∀ b ∈ F.normals p, score p b z ≤ score p a z) :
    ∃ y ∈ F.region, ∀ b, score p b z = score p a z → score p b y = 1 := by
  obtain ⟨b,hb,hb'⟩ := positive_direction hp hz
  have hh := hb'.trans_le (ha b hb)
  refine ⟨ray p z (score p a z)⁻¹,(F.interior_iff hp _).mpr ?_,?_⟩
  · intro c hc
    rw [score_ray,inv_mul_le_iff₀ hh,mul_one]
    exact ha c hc
  intro c hc
  rw [score_ray,hc,inv_mul_cancel₀ hh.ne']

theorem all_sectors (hp : F.Interior p) {z : E 2} (hz : z ≠ p) :
    ∃ s : Side F p, z ∈ s.sector := by
  obtain ⟨b,hb,_⟩ := positive_direction hp hz
  obtain ⟨a,ha,he⟩ := (F.normals p).exists_max_image (fun a => score p a z) ⟨b,hb⟩
  obtain ⟨y,hy,hw⟩ := scaled_exit hp hz he
  obtain ⟨w,rfl⟩ := (wall_iff (F.normals_iff.mp ha).1).mpr (hw a rfl)
  exact ⟨⟨a,Finset.mem_filter.mpr ⟨ha,w,hy⟩⟩,he⟩

def sectorUnion (P : Side F p → Prop) := ⋃ s : {s // P s}, s.val.sector

theorem sectorUnion_closed (P : Side F p → Prop) : IsClosed (sectorUnion P) :=
  isClosed_iUnion_of_finite fun s => s.val.sector_closed

theorem common_exit (hp : F.Interior p) (P : Side F p → Prop)
    (h₁ : ∃ s, P s) (h₂ : ∃ s, ¬ P s) :
    ∃ s t : Side F p, P s ∧ ¬ P t ∧
      ∃ y ∈ F.region, score p s.val y = 1 ∧ score p t.val y = 1 := by
  have hr : 1 < Module.rank ℝ (E 2) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [E])
  have hc := (isConnected_compl_singleton_of_one_lt_rank hr p).isPreconnected
  have hd : ({p}ᶜ : Set (E 2)) ⊆ sectorUnion P ∪ sectorUnion (fun t => ¬ P t) := by
    intro z hz
    obtain ⟨s,hs⟩ := all_sectors hp hz
    by_cases h : P s
    · exact Or.inl (mem_iUnion.mpr ⟨⟨s,h⟩,hs⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨s,h⟩,hs⟩)
  have hu (Q : Side F p → Prop) (hq : ∃ s, Q s) :
      (({p}ᶜ : Set (E 2)) ∩ sectorUnion Q).Nonempty := by
    obtain ⟨s,hs⟩ := hq
    obtain ⟨z,hz,he⟩ := s.sector_hits hp
    exact ⟨z,hz,mem_iUnion.mpr ⟨⟨s,hs⟩,he⟩⟩
  obtain ⟨z,hz,hs,ht⟩ := isPreconnected_closed_iff.mp hc _ _
    (sectorUnion_closed _) (sectorUnion_closed _) hd (hu _ h₁) (hu _ h₂)
  obtain ⟨⟨s,hs⟩,hd₁⟩ := mem_iUnion.mp hs
  obtain ⟨⟨t,ht⟩,hd₂⟩ := mem_iUnion.mp ht
  change z ∈ s.sector at hd₁
  change z ∈ t.sector at hd₂
  obtain ⟨y,hy,he⟩ := scaled_exit hp hz hd₁
  exact ⟨s,t,hs,ht,y,hy,he _ rfl,he _ (le_antisymm (hd₁ _ t.mem) (hd₂ _ s.mem))⟩

end SpherePacking7.Fan
