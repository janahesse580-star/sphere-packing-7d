module

public import SpherePacking7.XLift

/-! Comparison functions for the first five levels. Only the initial function is discontinuous, and no extension of a polynomial beyond the certified range is used. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


def clampV (v : ℝ) := max Q (min H v)

def clipped (p : Poly) (v : ℝ) := p.eval (arg (clampV v))

theorem cont_clipped (p : Poly) : Continuous (clipped p) :=
  p.cont.comp (cont_arg.comp (show Continuous clampV by unfold clampV;fun_prop))

def outside (v : ℝ) : ℝ := if Q ≤ v then 1 else 0

def Dominates (f : ℝ → ℝ) (p : Poly) : Prop :=
  (∀ v, 0 ≤ f v) ∧ ∀ v w, Q ≤ v → v ≤ H → v ≤ w → p.eval (arg v) ≤ f w

theorem outside_dom {p : Poly} (h : ∀ z ∈ Icc (0:ℝ) 483, p.eval z ≤ 1) :
    Dominates outside p := by
  constructor
  · intro v
    unfold outside
    split <;> norm_num
  · intro v w hv hh hw
    rw [outside,ite_eq_left (hv.trans hw)]
    exact h _ (arg_range hv hh)

theorem clipped_dom {p : Poly} (hp : MonotoneOn p.eval (Icc 0 483)) (h0 : p.eval 0 = 0) :
    Dominates (clipped p) p := by
  have hr (v : ℝ) : arg (clampV v) ∈ Icc (0:ℝ) 483 := by
    exact arg_range (le_max_left _ _) (max_le (by norm_num [Q,H]) (min_le_left _ _))
  constructor
  · intro v
    rw [← h0]
    exact hp (by norm_num) (hr v) (hr v).1
  · intro v w hv hh hw
    have hs : v ≤ clampV w := le_max_of_le_right (le_min hh hw)
    exact hp (arg_range hv hh) (hr w) (by unfold arg;linarith)

theorem clipped_zero {p : Poly} (h0 : p.eval 0 = 0) {v : ℝ} (h : v ≤ Q) :
    clipped p v = 0 := by
  unfold clipped clampV
  rw [max_eq_left ((min_le_right _ _).trans h)]
  simpa [arg] using h0

def average (m : ℕ) (f w : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, density m t * f (w t)

theorem average_nonneg {m : ℕ} {f w : ℝ → ℝ} (hf : ∀ v, 0 ≤ f v) :
    0 ≤ average m f w := by
  exact intervalIntegral.integral_nonneg zero_le_one (fun _ ht =>
    mul_nonneg (density_nonneg ht.1) (hf _))

theorem along_mono {a b s t : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (ht : s ≤ t) :
    along a b s ≤ along a b t :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht _) (sub_nonneg.mpr hab))

theorem along_end {a v w t : ℝ} (h : v ≤ w) : along a v t ≤ along a w t :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub h le_rfl) (sq_nonneg _))

end SpherePacking7.Exterior
