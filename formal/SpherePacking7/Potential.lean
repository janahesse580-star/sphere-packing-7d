module

public import SpherePacking7.Laguerre
public import SpherePacking7.LagData

/-! Connecting the integer coefficient table to the normalized Laguerre functions and both R140 polynomials. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Spectral

open Real

open IntPoly

theorem positive_denL : (0:ℝ) < denL := by norm_num [denL]
theorem positive_denC : (0:ℝ) < denC := by norm_num [denC]

theorem lag_table (j : ℕ) (hj : j < 24) (t : ℝ) :
    value (rowL j) t = (denL:ℝ) * lag j t := by
  induction j using Nat.twoStepInduction with
  | zero => simp [rowL,denL,lag,value]
  | one =>
    simp only [denL,rowL,lag,value]
    push_cast
    ring
  | more j hi hk =>
    have ht := certified_recurrence ⟨j+1, by omega⟩
    have he := congrArg (fun p => value p t) ht
    dsimp only at he
    rw [value_scale,value_comb,Nat.succ_sub_one,hi (by omega),hk (by omega)] at he
    push_cast at he
    have hl := lag_recurrence (j+1) t
    rw [Nat.succ_sub_one] at hl
    push_cast at hl
    apply mul_left_cancel₀ (show (2:ℝ)*(j+1)+7 ≠ 0 by positivity)
    linear_combination he - (denL:ℝ) * hl

def coeff (q : Bool) (j : ℕ) := (signed q j:ℝ) / (denC:ℝ)

def radialPoly (q : Bool) (t : ℝ) := ∑ j ∈ Finset.range 24, coeff q j * lag j t

theorem sign_coeff (j : ℕ) : coeff true j = (-1:ℝ)^j * coeff false j := by
  simp [coeff,signed,mul_div_assoc]

theorem combined_value (q : Bool) {n : ℕ} (hn : n ≤ 24) (t : ℝ) :
    value (combined q n) t =
    (denC:ℝ)*denL * ∑ j ∈ Finset.range n, coeff q j * lag j t := by
  induction n with
  | zero => simp [combined,value]
  | succ n ih =>
    rw [combined,value_add,value_scale,ih (by omega),lag_table _ (by omega),
      Finset.sum_range_succ,mul_add]
    congr 1
    unfold coeff
    have h := positive_denC
    field_simp

theorem plain_eq (t : ℝ) : value plain t = (denC:ℝ)*denL * radialPoly false t := by
  rw [← certified_plain]
  exact combined_value _ le_rfl _

theorem dual_eq (t : ℝ) : value dual t = (denC:ℝ)*denL * radialPoly true t := by
  rw [← certified_dual]
  exact combined_value _ le_rfl _

theorem plain_self : radialPoly false 0 = gSelf := by
  apply mul_left_cancel₀ (mul_pos positive_denC positive_denL).ne'
  rw [← plain_eq]
  have he : plain = 38710464579004409552441810213885936993708250000 ::
      plain.tail := by decide +kernel
  rw [he,value,zero_mul,add_zero]
  norm_num [denC,denL,gSelf]

theorem dual_self : radialPoly true 0 = pSharp0 := by
  apply mul_left_cancel₀ (mul_pos positive_denC positive_denL).ne'
  rw [← dual_eq]
  have he : dual = 166930880756938771607750679721378976003342343750 :: dual.tail := by decide +kernel
  rw [he,value,zero_mul,add_zero]
  norm_num [denC,denL,pSharp0]

def kernelRad (q : Bool) (t : ℝ) := exp (-t) * radialPoly q t

theorem kernel_sum (q : Bool) (t : ℝ) : kernelRad q t =
    ∑ j ∈ Finset.range 24, coeff q j * wave j t := by
  rw [kernelRad, radialPoly,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [wave]; ring

theorem kernel_zero : kernelRad false 0 = gSelf := by simp [kernelRad,plain_self]
theorem dual_zero : kernelRad true 0 = pSharp0 := by simp [kernelRad,dual_self]

def beta : ℝ := 7/4
theorem beta_pos : 0 < beta := by norm_num [beta]
def g (d : ℝ) := kernelRad false (beta * d^2)

theorem g_zero : g 0 = gSelf := by simp [g,kernel_zero]

end SpherePacking7.Spectral
