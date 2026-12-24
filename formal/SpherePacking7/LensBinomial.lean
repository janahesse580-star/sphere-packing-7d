module

public import SpherePacking7.LensRadial

/-! Finite lower polynomials for the inverse square root. Differentiation telescopes without using a convergence or truncation assumption. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

def central : ℕ → ℝ
  | 0 => 1
  | n+1 => central n * (2*n+1) / (2*n+2)

def invSum (x : ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n+1), central j * x^j

def proxy (n : ℕ) (t : ℝ) := t * invSum (1-t^2) n

theorem central_pos (n : ℕ) : 0 < central n := by
  induction n with
  | zero => rw [central];norm_num
  | succ n h => rw [central];positivity

theorem proxy_step (n : ℕ) : proxy (n+1) =
    fun t => proxy n t + t * (central (n+1) * (1-t^2)^(n+1)) := by
  funext t
  rw [proxy,proxy,invSum,invSum,Finset.sum_range_succ _ (n+1),mul_add]

theorem proxy_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (proxy n) ((2*n+1)*central n*(1-t^2)^n) t := by
  induction n with
  | zero =>
    have h0 : proxy 0 = fun z => z := by funext z;simp [proxy,invSum,central]
    simpa [h0,central] using hasDerivAt_id' t
  | succ n ih =>
    rw [proxy_step]
    have hh := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).pow 2)
    refine (ih.add ((hasDerivAt_id' t).mul ((hh.pow (n+1)).const_mul (central (n+1))))).congr_deriv ?_
    simp only [Pi.sub_apply,Pi.pow_apply,Nat.succ_sub_one,Nat.cast_succ,show (2:ℕ) - 1 = 1 by decide,
      pow_one,one_mul,mul_one,zero_sub,central,pow_succ (1-t^2) n]
    field_simp
    ring

theorem proxy_le (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : proxy n t ≤ 1 := by
  have h : MonotoneOn (proxy n) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (proxy_deriv n x).continuousAt.continuousWithinAt)
      (fun x _ => (proxy_deriv n x).hasDerivWithinAt) ?_
    intro x hx
    have hu : x ∈ Icc (0:ℝ) 1 := interior_subset hx
    have hb : 0 ≤ 1-x^2 := by nlinarith [hu.1,hu.2]
    have := central_pos n
    positivity
  have he : proxy n 1 = 1 := by
    clear h
    induction n with
    | zero => simp [proxy,invSum,central]
    | succ k hk => simp [proxy_step,hk]
  exact (h ht (right_mem_Icc.mpr zero_le_one) ht.2).trans_eq he

theorem invSum_le {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hw : z^2 ≤ a) (n : ℕ) :
    z * invSum ((a-z^2)/a) n ≤ √a := by
  have he : (a-z^2)/a = 1-(z/√a)^2 := by rw [div_pow,sq_sqrt ha.le,sub_div,div_self ha.ne']
  have ht : z/√a ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_one_of_le₀ (le_sqrt_of_sq_le hw) (sqrt_nonneg _)⟩
  have H := proxy_le n ht
  rw [proxy,← he,div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr ha),one_mul] at H
  exact H

end SpherePacking7.Lens
