module

public import SpherePacking7.XSupport
public import SpherePacking7.XData

/-! Exact values of the three one-variable integrals and the resulting uniform affine lower bound. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

theorem base_lower : Fext ≤ (base p6).real := by
  have h : Frac.le (2805474856/10^13) (base p6) := by decide +kernel
  rw [Frac.le_real,Frac.real_div,Frac.real_pow,Frac.real_lit10] at h
  rw [show Frac.real 2805474856 = 2805474856 from Frac.real_nat 2805474856] at h
  exact h

theorem slope_bound : 2 * (endSlope p6).real ≤ (totalSlope p6).real := by
  have h : Frac.le (2 * endSlope p6) (totalSlope p6) := by decide +kernel
  rw [Frac.le_real,Frac.real_mul,Frac.real_lit2] at h
  exact h

def J := 2100 * (endSlope p6).real

theorem J_pos : 0 < J := by
  have h : Frac.lt 0 (endSlope p6) := by decide +kernel
  rw [Frac.lt_real,Frac.real_lit0] at h
  exact mul_pos (by norm_num) h

theorem terminal {c q : ℝ} (hc : c₀ ≤ c) (hq : c ≤ q) (hh : q ≤ H) :
    Fext + J * ell c q ≤ ∫ t in (0:ℝ)..1, p6.eval (arg (along c q t)) :=
  edge_lower sign6 base_lower slope_bound hc hq hh

end SpherePacking7.Exterior
