module

public import SpherePacking7.Potential
public import SpherePacking7.SignDual
public import SpherePacking7.SignPlain
public import SpherePacking7.ThetaGrid

/-! Strict signs of the actual R140 potential and dual polynomial, including the endpoints. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

theorem plain_neg {t : ℝ} (ht : 7*Q ≤ t) : radialPoly false t < 0 := by
  have h := signPlain t (by unfold Q at ht; linarith)
  rw [certPlain,IntPoly.value_scale,plain_eq] at h
  push_cast at h
  by_contra! hn
  linarith [mul_nonneg (mul_pos positive_denC positive_denL).le hn]

theorem dual_pos {t : ℝ} (ht : 0 ≤ t) : 0 < radialPoly true t := by
  have h := signDual t ht
  rw [certDual,dual_eq] at h
  exact pos_of_mul_pos_right h (mul_pos positive_denC positive_denL).le

theorem g_negative {d : ℝ} (hd : 2*R ≤ d) : g d < 0 := by
  have h := pow_le_pow_left₀ (by have := R_pos; positivity) hd 2
  have hq : 7*Q ≤ beta*d^2 := by unfold beta; linarith [R_sq]
  exact mul_neg_of_pos_of_neg (exp_pos _) (plain_neg hq)

theorem g_far {d : ℝ} (h : E₄ ≤ d) : g d ≤ 0 :=
  (g_negative (two_R_lt_cut.le.trans h)).le

def dualWeight (t : ℝ) := mass beta * kernelRad true ((1/beta)*t)

theorem dualWeight_pos {t : ℝ} (ht : 0 ≤ t) : 0 < dualWeight t := by
  exact mul_pos (mass_pos beta_pos)
    (mul_pos (exp_pos _) (dual_pos (mul_nonneg (one_div_pos.mpr beta_pos).le ht)))

theorem mass_eq : mass beta = √((4*π/7)^7) := by
  rw [mass,beta,show π/(7/4)=4*π/7 by ring]
  symm
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
  rw [← pow_two,← pow_mul, Nat.mul_comm, pow_mul,Real.sq_sqrt (by positivity)]

theorem dualWeight_zero : dualWeight 0 = gHatZero := by
  rw [dualWeight,mul_zero,dual_zero,mass_eq,gHatZero]

end SpherePacking7.Spectral
