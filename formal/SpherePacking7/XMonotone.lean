module

public import SpherePacking7.XMoment
public import SpherePacking7.XGuard

/-! From sign certificates to monotonicity, convexity and global support. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


variable {p : Poly} {t : Cover} {x y : ℝ}

theorem Poly.mono (h : verify (grad p.coeff) t) : MonotoneOn p.eval (Icc 0 483) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) p.cont.continuousOn
    (f':=p.slope) (fun x _ => (p.deriv x).hasDerivWithinAt)
    (fun _ hx => div_nonneg (verify_ok h (interior_subset hx)) (Nat.cast_nonneg _))

theorem Poly.slope_mono (h : verify (grad (grad p.coeff)) t) :
    MonotoneOn p.slope (Icc 0 483) :=
  Poly.mono (p:=⟨grad p.coeff,p.den⟩) h

theorem Poly.support (h : verify (grad (grad p.coeff)) t)
    (hx : x ∈ Icc (0:ℝ) 483) (hy : y ∈ Icc (0:ℝ) 483) :
    p.eval x + p.slope x * (y-x) ≤ p.eval y := by
  rcases lt_trichotomy x y with h₁|h₁|h₁
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope p.eval p.slope h₁
      p.cont.continuousOn (fun z _ => p.deriv z)
    have hm := Poly.slope_mono h hx
      (show c ∈ Icc (0:ℝ) 483 from ⟨hx.1.trans hc.1.le,hc.2.le.trans hy.2⟩) hc.1.le
    have hh := (le_div_iff₀ (sub_pos.mpr h₁)).mp (hm.trans_eq he)
    linarith
  · simp [h₁]
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope p.eval p.slope h₁
      p.cont.continuousOn (fun z _ => p.deriv z)
    have hm := Poly.slope_mono h
      (show c ∈ Icc (0:ℝ) 483 from ⟨hy.1.trans hc.1.le,hc.2.le.trans hx.2⟩) hx hc.2.le
    have hh := (div_le_iff₀ (sub_pos.mpr h₁)).mp (he.symm.trans_le hm)
    linarith

theorem cont_reference : Continuous reference := by unfold reference; fun_prop

theorem ref_range {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : reference u ∈ Icc (0:ℝ) 483 := by
  unfold reference
  constructor <;> nlinarith [hu.1,hu.2]

end SpherePacking7.Exterior
