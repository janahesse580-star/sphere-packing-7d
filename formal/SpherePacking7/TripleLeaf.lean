module

public import SpherePacking7.TripleCompare

/-! Soundness of the seven leaf labels, including zero volume on singular intersections. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

theorem test_sound (s : ℕ) (z : Job) (c : Mark) (hc : test s z c) :
    Proved (dim s) bits z (aim s) := by
  intro hr p hp a b ha hb hxy hyz hy x i j k h hs he
  have hm := hr.1.contains hp
  have hw : z.box.Contains (angles x i j k) := he ▸ hm
  cases c with
  | left =>
    simp only [test,Frac.lt_iff,Fast.view_hi,Fast.view_lo] at hc
    have he' : z.box.y.right < z.box.x.left := by
      rw [← coe_hi,← coe_lo]; exact_mod_cast hc
    exact (not_le.mpr he' (hm.1.1.trans (hxy.trans hm.2.1.2))).elim
  | right =>
    simp only [test,Frac.lt_iff,Fast.view_hi,Fast.view_lo] at hc
    have he' : z.box.z.right < z.box.y.left := by
      rw [← coe_hi,← coe_lo]; exact_mod_cast hc
    exact (not_le.mpr he' (hm.2.1.1.trans (hyz.trans hm.2.2.2))).elim
  | infeasible =>
    rw [test] at hc
    have han := hy.trans (hb.trans (val_le hp hr.2.2 hc))
    have hn : bias ≤ bias - 1 := by exact_mod_cast han
    norm_num [bias] at hn
  | empty =>
    simp only [test,Bool.and_eq_true,Fast.trivial_eq] at hc
    rw [zero_volume h hw hs hc.2,mul_zero,zero_add]
    exact ha.trans (val_le hp hr.2.1 hc.1)
  | price u v =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,Fast.trivial_eq] at hc
    rw [zero_volume h hw hs hc.2,mul_zero,zero_add]
    exact dual_imp hp ha hb hc.1.1 hc.1.2 hy
  | coarse v =>
    simp only [test,Bool.and_eq_true,Frac.le_iff,Fast.lit0,Fast.view_space,
      Fast.compare_eq,Frac.view_pow] at hc
    have hv := compared hw hc.2 fun _ => coarse_volume h hw hs hc.1.2
    have hu := limit_le hr hp ha hc.1.1
    linarith only [hu,hv]
  | fine v =>
    simp only [test,Bool.and_eq_true,Frac.le_iff,Fast.lit0,Fast.view_alpha,
      Fast.compare_eq,Fast.view_refined] at hc
    have hv := compared hw hc.2 (fine_volume h hw hs hc.1.2)
    have hu := limit_le hr hp ha hc.1.1
    linarith only [hu,hv]

theorem certify {s i j k w m g : ℕ} (hs : s ≤ 2)
    (hi : i ≤ last s) (hj : j ≤ last s) (hk : k ≤ last s)
    (hz : start s i j k w m g) (h : Checked s (job s i j k m g)) :
    Done (aim s) s i j k :=
  finish hs hi hj hk hz (h _ (test_sound s))

end SpherePacking7.TCheck
