module

public import SpherePacking7.FanWall

/-! Each normalized supporting plane determines one measurable cone. The apex is omitted. Multiple planes with the same normal give a single cone. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {m n : ℕ} {S : Set (E m)} {p y a b : E m}

def tile (S : Set (E m)) (p a : E m) :=
  {y | 0 < score p a y ∧ score p a y ≤ 1 ∧ ray p y (score p a y)⁻¹ ∈ S}

theorem tile_measurable (hs : MeasurableSet S) (p a : E m) : MeasurableSet (tile S p a) := by
  have h := (cont_score p a).measurable
  have h₁ : MeasurableSet {z | 0 < score p a z} := measurableSet_lt measurable_const h
  have h₂ : MeasurableSet {z | score p a z ≤ 1} := measurableSet_le h measurable_const
  have hg : Measurable (fun z => ray p z (score p a z)⁻¹) :=
    (h.inv.smul (measurable_id.sub measurable_const)).add measurable_const
  exact h₁.inter (h₂.inter (hg hs))

theorem tile_sub (hs : Convex ℝ S) (hp : p ∈ S) (a : E m) : tile S p a ⊆ S := by
  intro y hy
  obtain ⟨h₁,h₂,h₃⟩ := hy
  have h := ray_mem hs hp h₃ (show score p a y ∈ Icc (0:ℝ) 1 from ⟨h₁.le,h₂⟩)
  rwa [ray_ray,mul_inv_cancel₀ h₁.ne',ray_one] at h

theorem tile_max (ha : y ∈ tile S p a) (hb : ∀ z ∈ S, score p b z ≤ 1) :
    score p b y ≤ score p a y := by
  have h := hb _ ha.2.2
  rw [score_ray,inv_mul_le_iff₀ ha.1,mul_one] at h
  exact h

theorem tile_frame {T : Set (E (n+1))} (p : E (n+1)) {a : E (n+1)} (ha : a ≠ 0)
    (t : ℝ) (w : E n) :
    frame p (axis a) (t*height a,t • w) ∈ tile T p a ↔ t ∈ Ioc (0:ℝ) 1 ∧ w ∈ base T p a := by
  have h : score p a (frame p (axis a) (t*height a,t • w)) = t := by
    apply mul_left_cancel₀ (height_pos ha).ne'
    rw [score_frame p ha,mul_comm]
  change 0 < _ ∧ _ ≤ 1 ∧ _ ↔ (0 < t ∧ t ≤ 1) ∧ wall p a w ∈ T
  rw [h,frame_ray,ray_ray]
  by_cases ht : 0 < t
  · rw [inv_mul_cancel₀ ht.ne',ray_one]
    rw [and_assoc]
    rfl
  · simp [ht]

theorem score_null (p : E m) {a b : E m} (hab : a ≠ b) :
    volume {z | score p a z = score p b z} = 0 := by
  let x := p + (a-b)
  let y := p - (a-b)
  have hne : x ≠ y := by
    intro he
    have h : a - b = 0 := by
      have hh : (2:ℝ) • (a-b) = 0 := by
        change p+(a-b) = p-(a-b) at he
        linear_combination (norm := module) he
      exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
    exact hab (sub_eq_zero.mp h)
  apply measure_mono_null _ (Measure.addHaar_affineSubspace volume
    (AffineSubspace.perpBisector x y) (mt AffineSubspace.perpBisector_eq_top.mp hne))
  intro z hz
  change ⟪z-p,a⟫ = ⟪z-p,b⟫ at hz
  rw [SetLike.mem_coe,AffineSubspace.mem_perpBisector_iff_dist_eq,dist_eq_norm,dist_eq_norm]
  have he : z-x = z-p-(a-b) := by unfold x;module
  have hf : z-y = z-p+(a-b) := by unfold y;module
  rw [he,hf]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_add_sq_real,inner_sub_right,hz]
  ring

end SpherePacking7.Fan
