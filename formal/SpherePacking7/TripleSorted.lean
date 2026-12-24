module

public import SpherePacking7.TripleLeaf

/-! Transport from the sorted angular domain to each oriented triple of distinct neighbours. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

open R140

def Covered := ∀ s : ℕ, s ≤ 2 → AllBoxes (aim s) s

variable {x i j k : Space}

theorem shell_limit {d : ℝ} (h : d < E₃) : (shell d).val ≤ 2 :=
  (cut_iff d 2).mpr h

theorem radius_limit {s : ℕ} (hs : s ≤ 2) {d : ℝ} (h : (shell d).val ≤ s) :
    d ≤ radius s := by
  have ha : radius s = edge ⟨s,hs.trans_lt (by decide)⟩ := by
    interval_cases s <;> rfl
  rw [ha]
  exact ((cut_iff d _).mp h).le

theorem cap_upper (h : Separated x i j k) (hs : shellOf x i j k ≤ 2) :
    cosine x j k ≤ highest (shellOf x i j k) := by
  have hj : x ≠ j := dist_pos.mp (by linarith [h.xj])
  have hk : x ≠ k := dist_pos.mp (by linarith [h.xk])
  refine (cosine_bound hj hk (w:=4) (by nlinarith [h.jk])).trans ?_
  have hr : radius (shellOf x i j k) ≤ E₄ := by
    generalize shellOf x i j k = s at *
    interval_cases s <;> norm_num [radius,E₁,E₂,E₃,E₄]
  exact angleBound_cap h.xj h.xk (radius_limit hs (by unfold shellOf Control.ring₃
                                                      exact le_max_of_le_right (le_max_left _ _)))
    (radius_limit hs (by unfold shellOf Control.ring₃
                         exact le_max_of_le_right (le_max_right _ _))) hr

theorem sorted (H : Covered) (h : Separated x i j k) (hs : shellOf x i j k ≤ 2)
    (h₁ : cosine x i j ≤ cosine x i k) (h₂ : cosine x i k ≤ cosine x j k) :
    cap₃ x i j k + cost₃ x i j k ≤ 0 := by
  have hi : x ≠ i := dist_pos.mp (by linarith [h.xi])
  have hj : x ≠ j := dist_pos.mp (by linarith [h.xj])
  have ha := (H _ hs).sorted hs (abs_le.mp (cosine_abs hi hj)).1 h₁ h₂ (cap_upper h hs)
  have hn : 0 ≤ gram (angles x i j k) := by
    change 0 ≤ det x i j k
    rw [det_eq h]
    exact gram₃_nonneg _ _ _
  have hb : (bias:ℝ) ≤ bias + factor * gram (angles x i j k) :=
    le_add_of_nonneg_right (mul_nonneg factor_pos.le hn)
  have hw := ha h₁ h₂ hb x i j k h rfl rfl
  change (factor:ℝ) * cap₃ x i j k + (bias + factor *
    Control.tri (shellOf x i j k) (cosine x i j) (cosine x i k) (cosine x j k)) ≤ bias at hw
  rw [cost₃,Control.charge_eq]
  apply (mul_le_mul_iff_right₀ factor_pos).mp
  unfold shellOf at hw
  linarith only [hw]

theorem cost₃_first (x i j k : Space) : cost₃ x i j k = cost₃ x j i k := by
  simp only [cost₃,Control.charge_eq,Control.ring₃]
  rw [cosine_swap x i j, max_left_comm (shell (dist x i)).val,
    Control.tri_turn _ (cosine x i j) (cosine x i k) (cosine x j k),
    Control.tri_turn _ (cosine x i j) (cosine x j k) (cosine x i k)]
  exact Control.tri_swap _ _ _ _

theorem cost₃_second (x i j k : Space) : cost₃ x i j k = cost₃ x i k j := by
  simp only [cost₃,Control.charge_eq,Control.ring₃]
  rw [cosine_swap x j k,max_comm (shell (dist x j)).val]
  exact Control.tri_swap _ _ _ _

end SpherePacking7.TCheck
