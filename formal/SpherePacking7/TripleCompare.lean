module

public import SpherePacking7.TripleEnvelope
public import SpherePacking7.TripleBatch
public import SpherePacking7.TripleRoot

/-! Signs and exact rational square tests for the final volume comparisons. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.TCheck

open Net Triple Slice Real

variable {s v : ℕ} {B : Box} {x i j k : Space} {t : ℚ}

theorem factor_pos : (0:ℝ) < factor := by norm_num [factor]

theorem factor_pi : π^2/120 ≤ 987/12000 := by
  have h := pow_le_pow_left₀ pi_pos.le Comparison.pi_bounds.2 2
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 120)).trans
    (by norm_num [Comparison.piHi])

theorem compared (hb : B.Contains (angles x i j k)) (hc : compareQ B v t)
    (hu : 0 < det x i j k → √(det x i j k) * cap₃ x i j k ≤ π^2/120 * t) :
    (factor:ℝ) * cap₃ x i j k ≤ v := by
  simp only [compareQ,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hl : (minor B:ℝ) ≤ det x i j k := minor_le hb
  have hd : 0 < det x i j k := lt_of_lt_of_le (by exact_mod_cast hc.1) hl
  have hr := hu hd
  have hu₀ : 0 ≤ (t:ℝ) := by
    have a : 0 ≤ √(det x i j k) * cap₃ x i j k :=
      mul_nonneg (sqrt_nonneg _) measureReal_nonneg
    exact nonneg_of_mul_nonneg_right (a.trans hr) (by positivity)
  have hs : (987 / 12000 * (t:ℝ))^2 ≤ ((v:ℝ)/factor)^2 * minor B := by
    have hq : (((987 / 12000 * t)^2:ℚ):ℝ) ≤ ((((v:ℚ)/factor)^2*minor B:ℚ):ℝ) :=
      Rat.cast_le.mpr hc.2
    push_cast at hq
    exact hq
  have hx : (987 / 12000 * (t:ℝ))^2 ≤ (√(det x i j k) * (v/factor:ℝ))^2 := by
    rw [mul_pow (√(det x i j k)),sq_sqrt hd.le,mul_comm (det x i j k)]
    exact hs.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  have hw := le_of_sq_le_sq hx (by positivity)
  have hq := hr.trans ((mul_le_mul_of_nonneg_right factor_pi hu₀).trans hw)
  rw [mul_comm,← le_div_iff₀ factor_pos]
  exact (mul_le_mul_iff_right₀ (sqrt_pos.mpr hd)).mp hq

def aim (s : ℕ) : Target := fun p a b =>
  p.x ≤ p.y → p.y ≤ p.z → (bias:ℝ) ≤ b →
  ∀ x i j k : Space, Separated x i j k → s = shellOf x i j k → p = angles x i j k →
    (factor:ℝ)*cap₃ x i j k + a ≤ bias

theorem limit_le {z : Job} {p : Point} {a : ℝ} (hr : z.ready bits) (hp : Inside p)
    (ha : a ≤ val (dim s) bits z.m p) (he : limit s z v) : a + v ≤ bias := by
  simp only [limit,Bool.and_eq_true,decide_eq_true_eq] at he
  have hw := ha.trans (val_le hp hr.2.1 he.2)
  rw [Nat.cast_sub he.1] at hw
  exact le_sub_iff_add_le.mp hw

end SpherePacking7.TCheck
