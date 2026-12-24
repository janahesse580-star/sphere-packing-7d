module

public import SpherePacking7.FanCut
public import SpherePacking7.XStep

/-! The variance bound for the squared radius on each face. Each new bisector contributes one distinct center. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Exterior

theorem negative_pair {v i j : Space} {r : ℝ} (hi : dist v i ^ 2 = r)
    (hj : dist v j ^ 2 = r) (h : 2 ≤ dist i j) : ⟪i-v,j-v⟫ ≤ r-2 := by
  rw [dist_comm v i,dist_eq_norm] at hi
  rw [dist_comm v j,dist_eq_norm] at hj
  have hd : dist i j ^ 2 = ‖i-v‖^2-2*⟪i-v,j-v⟫+‖j-v‖^2 := by
    rw [← norm_sub_sq_real,sub_sub_sub_cancel_right,dist_eq_norm]
  nlinarith

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)

theorem eq_sq (p : E n) {y : Space} (hy : y ∈ F.A) :
    dist (F.e p) y ^ 2 = F.radiusSq p := by rw [← F.equal p _ hy,radiusSq]

theorem off_sum (p : E n) {i : Space} (hi : i ∈ F.A) :
    ∑ j ∈ F.A, ⟪i-F.e p,j-F.e p⟫ ≤ (F.A.card:ℝ)*(F.radiusSq p-2)+2 := by
  calc
    _ ≤ ∑ j ∈ F.A, ((F.radiusSq p-2) + if i = j then 2 else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      split
      · next he =>
          subst j
          rw [real_inner_self_eq_norm_sq,← dist_eq_norm,dist_comm,F.eq_sq p hi]
          linarith
      · next h =>
          rw [add_zero]
          exact negative_pair (F.eq_sq p hi) (F.eq_sq p hj) (C.pack (F.sub _ hi) (F.sub _ hj) h)
    _ = _ := by simp [Finset.sum_add_distrib,hi,mul_sub]

theorem total (p : E n) : 2*((F.A.card:ℝ)-1) ≤ F.A.card * F.radiusSq p := by
  let s := ∑ i ∈ F.A, (i-F.e p)
  have h : 0 ≤ ⟪s,s⟫ := real_inner_self_nonneg
  dsimp only [s] at h
  rw [sum_inner] at h
  simp only [inner_sum] at h
  have he := h.trans (Finset.sum_le_sum fun i hi => F.off_sum p hi)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  have hp : (0:ℝ) < F.A.card := by exact_mod_cast Finset.card_pos.mpr ⟨_,F.center⟩
  have hu := nonneg_of_mul_nonneg_right he hp
  linarith

theorem lower (p : E n) : radius n ≤ F.radiusSq p := by
  have hk := F.count
  have hp : 0 < F.A.card := Finset.card_pos.mpr ⟨_,F.center⟩
  have he : 7-n+1 = F.A.card := by omega
  have hw : ((7-n:ℕ):ℝ)+1 = F.A.card := by exact_mod_cast he
  rw [radius,div_le_iff₀ (by positivity),hw,mul_comm (F.radiusSq p)]
  linarith [F.total p]

end Face
end SpherePacking7.Fan
