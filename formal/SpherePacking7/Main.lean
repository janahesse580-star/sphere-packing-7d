module

public import SpherePacking7.E7Basis
public import SpherePacking7.AllCaps
public import SpherePacking7.FanBalance

/-! Seven-dimensional sphere packing: the E₇ lower bound and a general upper bound, for the supremum of upper volume densities over arbitrary sets of centres. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7


/-- The saturated cubic estimate, with all local, spectral and geometric inputs proved. -/
theorem cubic_upper {a : ℝ} {X : Set Space} (ha : 0 < a) (hX : IsPacking X)
    (hc : Cubic a X) (hs : Saturated X) : upperDensity X < U :=
  saturated_density_of_quad hX ha hc
    (period_assembly hX ha hc hs Spectral.g (all_caps hX) (Fan.exterior_bound hX hs)
      (Spectral.spectral_bound ha hX hc))

/-- No periodicity, maximality, or regularity assumption on the packing. -/
theorem packing_upper {X : Set Space} (hX : IsPacking X) :
    upperDensity X ≤ (63274791 : ℝ) / 200000000 := by
  apply arbitrary_of_saturated_cubic _ hX
  intro a ha Y hY hc hs
  exact (cubic_upper (by linarith : 0 < a) hY hc hs).le

theorem upper_bound : delta7 ≤ (63274791 : ℝ) / 200000000 :=
  delta7_le fun _ hX => packing_upper hX

/-- Bounds on the supremum of upper densities of seven-dimensional unit-ball packings. -/
theorem density_bounds :
    Real.pi ^ 3 / 105 ≤ delta7 ∧ delta7 ≤ (63274791 : ℝ) / 200000000 :=
  ⟨lower_bound, upper_bound⟩

end SpherePacking7
