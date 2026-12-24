module

public import SpherePacking7.FanRadius

/-! Barycentric identities and projection to the convex hull of a finite set of sites. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


structure Bary (A : Finset Space) (o : Space) (w : Space → ℝ) : Prop where
  nonneg : ∀ i ∈ A, 0 ≤ w i
  total : ∑ i ∈ A, w i = 1
  mean : ∑ i ∈ A, w i • i = o

variable {A : Finset Space} {o v : Space} {w : Space → ℝ}

theorem Bary.shift (h : Bary A o w) (x : Space) :
    ∑ i ∈ A, w i • (i-x) = o-x := by
  simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,h.total,h.mean,one_smul]

theorem Bary.left (h : Bary A o w) (x y : Space) :
    ∑ i ∈ A, w i * ⟪i-x,y⟫ = ⟪o-x,y⟫ := by
  conv => rhs;rw [← h.shift x]
  simp only [sum_inner,real_inner_smul_left]

theorem Bary.right (h : Bary A o w) (x y : Space) :
    ∑ i ∈ A, w i * ⟪y,i-x⟫ = ⟪y,o-x⟫ := by
  conv => rhs;rw [← h.shift x]
  simp only [inner_sum,real_inner_smul_right]

theorem Bary.square (h : Bary A o w) {s : ℝ} (he : ∀ i ∈ A, dist o i ^ 2 = s)
    (z : Space) : ∑ i ∈ A, w i * dist z i ^ 2 = dist z o ^ 2 + s := by
  calc
    _ = ∑ i ∈ A, (w i * (dist z o ^ 2 + s) - 2 * (w i * ⟪z-o,i-o⟫)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : ‖i-o‖^2 = s := by rw [← dist_eq_norm,dist_comm];exact he _ hi
      have hv : dist z i ^ 2 = dist z o ^ 2 - 2*⟪z-o,i-o⟫ + s := by
        rw [dist_eq_norm,dist_eq_norm,← hi',← norm_sub_sq_real,sub_sub_sub_cancel_right]
      rw [hv];ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,h.total,h.right]
      simp

theorem project (h : A.Nonempty) (v : Space) :
    ∃ o w, Bary A o w ∧ ∀ i ∈ A, ⟪v-o,i-o⟫ ≤ 0 := by
  let K := convexHull ℝ (A:Set Space)
  have hK : (A:Set Space) ⊆ K := subset_convexHull _ _
  have he : K.Nonempty := Set.Nonempty.mono hK h
  have hc : IsCompact K := A.finite_toSet.isCompact_convexHull ℝ
  have hv : Convex ℝ K := convex_convexHull _ _
  obtain ⟨o,ho,hm⟩ := exists_norm_eq_iInf_of_complete_convex he hc.isComplete hv v
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hv ho).mp hm
  obtain ⟨w,hn,hw,hw'⟩ := Finset.mem_convexHull.mp ho
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw] at hw'
  exact ⟨o,w,⟨hn,hw,hw'⟩,fun i hi => hp i (hK hi)⟩

theorem Bary.orthogonal (h : Bary A o w) (hp : ∀ i ∈ A, ⟪v-o,i-o⟫ ≤ 0)
    (hw : ∀ i ∈ A, 0 < w i) : ∀ i ∈ A, ⟪v-o,i-o⟫ = 0 := by
  have hz : ∑ i ∈ A, w i * ⟪v-o,i-o⟫ = 0 := by rw [h.right];simp
  have h₁ := (Finset.sum_eq_zero_iff_of_nonpos
    (fun i hi => mul_nonpos_of_nonneg_of_nonpos (h.nonneg i hi) (hp i hi))).mp hz
  exact fun i hi => (mul_eq_zero.mp (h₁ i hi)).resolve_left (hw i hi).ne'

end SpherePacking7.Fan
