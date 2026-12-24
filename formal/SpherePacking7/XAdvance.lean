module

public import SpherePacking7.XClip

/-! Advancing a comparison through a cone. At the first five stages only the part above threshold is used. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


variable {p : Poly} {m : ℕ} {a b s : ℝ} {k : ℤ} {f w : ℝ → ℝ}

theorem advance_from (ha : (k:ℝ) = 2100*(Q-a))
    (hf : Dominates f (p.lower (m+1) k)) (hab : a ≤ b) (hb : b ≤ H)
    (hs : s ∈ Icc (0:ℝ) 1) (hl : Q ≤ along a b s)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, along a b t ≤ w t)
    (ht : IntervalIntegrable (fun t => density m t * f (w t)) volume 0 1) :
    p.eval (arg b) - s^(m+1)*p.eval (arg (along a b s)) ≤ average m f w := by
  rw [← weight_primitive p m ha b s,average]
  have hg : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t => density m t * f (w t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t he
    exact mul_nonneg (density_nonneg he.1.le) (hf.1 _)
  have hv := (density_cont m).mul ((p.lower (m+1) k).cont.comp
    (cont_arg.comp (cont_along a b)))
  apply le_trans _ (intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl hg ht)
  apply intervalIntegral.integral_mono_on hs.2 (hv.intervalIntegrable s 1)
    (ht.mono_set (by rw [uIcc_of_le hs.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc hs.1 le_rfl))
  intro t he
  have h₁ : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans he.1,he.2⟩
  exact mul_le_mul_of_nonneg_left (hf.2 _ _ (hl.trans (along_mono hab hs.1 he.1))
    ((along_mem hab h₁).2.trans hb) (hw t h₁)) (density_nonneg h₁.1)

theorem advance (ha : (k:ℝ) = 2100*(Q-a)) (hl : a ≤ Q)
    (hf : Dominates f (p.lower (m+1) k)) (h0 : p.eval 0 = 0)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, along a b t ≤ w t)
    (ht : IntervalIntegrable (fun t => density m t * f (w t)) volume 0 1) :
    clipped p b ≤ average m f w := by
  rcases le_total b Q with h|h
  · rw [clipped_zero h0 h]
    exact average_nonneg hf.1
  have hc : Q ≤ clampV b := le_max_left _ _
  have hd : clampV b ≤ H := max_le (by norm_num [Q,H]) (min_le_left _ _)
  have hu : clampV b ≤ b := max_le h (min_le_right _ _)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one
    (cont_along a (clampV b)).continuousOn (show Q ∈ Icc _ _ from by simpa [along] using And.intro hl hc)
  have hh := advance_from ha hf (hl.trans hc) hd hs he.ge
    (fun t ht => (along_end hu).trans (hw t ht)) ht
  rw [he,show arg Q = 0 by simp [arg],h0,mul_zero,sub_zero] at hh
  exact hh

theorem advance_all (ha : (k:ℝ) = 2100*(Q-a)) (hl : Q ≤ a)
    (hf : Dominates f (p.lower (m+1) k)) (hab : a ≤ b) (hb : b ≤ H)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, along a b t ≤ w t)
    (ht : IntervalIntegrable (fun t => density m t * f (w t)) volume 0 1) :
    p.eval (arg b) ≤ average m f w := by
  have hh := advance_from ha hf hab hb (left_mem_Icc.mpr zero_le_one)
    (by simpa [along] using hl) hw ht
  simpa using hh

end SpherePacking7.Exterior
