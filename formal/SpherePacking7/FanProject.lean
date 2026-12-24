module

public import SpherePacking7.FanBary
public import SpherePacking7.FanApex

/-! At a sufficiently small radius, the projection onto the convex hull of the active sites uses every site. This gives a genuine interior minimum in any dimension. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)


variable {p : E n} {o : Space} {w : Space → ℝ}

theorem all_positive (hs : F.radiusSq p < 2) (h : Bary F.A o w)
    (hp : ∀ i ∈ F.A, ⟪F.e p-o,i-o⟫ ≤ 0) : ∀ i ∈ F.A, 0 < w i := by
  intro i hi
  by_contra! hw
  have hz := le_antisymm hw (h.nonneg i hi)
  have he : ⟪o-F.e p,i-F.e p⟫ ≤ F.radiusSq p-2 := by
    calc
      _ = ∑ j ∈ F.A, w j * ⟪j-F.e p,i-F.e p⟫ := (h.left _ _).symm
      _ ≤ ∑ j ∈ F.A, w j * (F.radiusSq p-2) := by
        apply Finset.sum_le_sum
        intro j hj
        rcases eq_or_ne j i with rfl|hne
        · simp [hz]
        exact mul_le_mul_of_nonneg_left
          (negative_pair (F.eq_sq p hj) (F.eq_sq p hi) (C.pack (F.sub _ hj) (F.sub _ hi) hne))
          (h.nonneg _ hj)
      _ = _ := by rw [← Finset.sum_mul,h.total,one_mul]
  have he' : 0 ≤ ⟪o-F.e p,i-o⟫ := by
    rw [← neg_sub,inner_neg_left,neg_nonneg]
    exact hp _ hi
  rw [show i-F.e p = (i-o)+(o-F.e p) by abel,inner_add_right] at he
  linarith [real_inner_self_nonneg (x:=o-F.e p)]

theorem projection (hs : F.radiusSq p < 2) : ∃ v w, Bary F.A (F.e v) w := by
  obtain ⟨o,w,h,hp⟩ := project (show F.A.Nonempty from ⟨_,F.center⟩) (F.e p)
  have hh := h.orthogonal hp (F.all_positive hs h hp)
  have he (i : Space) (hi : i ∈ F.A) :
      dist o i ^ 2 = F.radiusSq p - dist (F.e p) o ^ 2 := by
    have ht := F.eq_sq p hi
    rw [dist_eq_norm,show F.e p-i = F.e p-o-(i-o) by abel,norm_sub_sq_real,hh i hi] at ht
    rw [dist_comm o i,dist_eq_norm,dist_eq_norm]
    linarith
  have ho : o ∈ Set.range F.e := by
    rw [F.locus]
    intro i hi
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((he _ F.center).trans (he _ hi).symm)
  obtain ⟨v,rfl⟩ := ho
  exact ⟨v,w,h⟩

theorem pythagoras {v : E n} (h : Bary F.A (F.e v) w) (z : E n) :
    F.radiusSq z = F.radiusSq v + dist z v ^ 2 := by
  have hz := h.square (fun _ hi => F.eq_sq v hi) (F.e z)
  rw [F.e.dist_map] at hz
  have he : (∑ i ∈ F.A, w i * dist (F.e z) i ^ 2) = F.radiusSq z := by
    calc
      _ = ∑ i ∈ F.A, w i * F.radiusSq z := Finset.sum_congr rfl fun i hi => by rw [F.eq_sq z hi]
      _ = _ := by rw [← Finset.sum_mul,h.total,one_mul]
  rw [he] at hz
  linarith

theorem far {v : E n} (h : Bary F.A (F.e v) w) {y : Space} (hy : y ∈ C.X) (hne : y ∉ F.A) :
    4 ≤ dist (F.e v) y ^ 2 + F.radiusSq v := by
  rw [dist_comm,← h.square (fun _ hi => F.eq_sq v hi)]
  calc
    4 = ∑ i ∈ F.A, w i * 4 := by rw [← Finset.sum_mul,h.total,one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have he := C.pack hy (F.sub _ hi) (show y ≠ i from fun h => hne (h ▸ hi))
      exact mul_le_mul_of_nonneg_left (by nlinarith) (h.nonneg i hi)

end Face
end SpherePacking7.Fan
