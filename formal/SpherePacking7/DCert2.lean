module

public import SpherePacking7.DData

/-! Consecutive rational strips on closed shell 2. Each positive sign is decided by kernel reduction. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur IntPoly

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem part2_0 : Good (residual 2) 204800 438272 458783 :=
  verify (by decide) [14405, 6106] (by decide +kernel)

private theorem part2_1 : Good (residual 2) 204800 458783 461836 :=
  verify (by decide) [1978, 1075] (by decide +kernel)

private theorem part2_2 : Good (residual 2) 204800 461836 482304 :=
  verify (by decide) [1935, 18533] (by decide +kernel)

theorem certD2 (x : ℝ) (hl : lo 2 ≤ x) (hu : x ≤ hi 2) :
    0 < value (residual 2) x := by
  have h := (join part2_0 (join part2_1 part2_2))
  norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
  exact h x (by push_cast; linarith) (by push_cast; linarith)

end SpherePacking7.R140
