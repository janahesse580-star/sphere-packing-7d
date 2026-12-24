module

public import SpherePacking7.DData

/-! Consecutive rational strips on closed shell 1. Each positive sign is decided by kernel reduction. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur IntPoly

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem part1_0 : Good (residual 1) 204800 410624 416861 :=
  verify (by decide) [3240, 2997] (by decide +kernel)

private theorem part1_1 : Good (residual 1) 204800 416861 419372 :=
  verify (by decide) [1701, 810] (by decide +kernel)

private theorem part1_2 : Good (residual 1) 204800 419372 420074 :=
  verify (by decide) [432, 270] (by decide +kernel)

private theorem part1_3 : Good (residual 1) 204800 420074 427229 :=
  verify (by decide) [270, 6885] (by decide +kernel)

private theorem part1_4 : Good (residual 1) 204800 427229 438272 :=
  verify (by decide) [10260, 783] (by decide +kernel)

theorem certD1 (x : ℝ) (hl : lo 1 ≤ x) (hu : x ≤ hi 1) :
    0 < value (residual 1) x := by
  have h := (join (join part1_0 part1_1) (join part1_2 (join part1_3 part1_4)))
  norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
  exact h x (by push_cast; linarith) (by push_cast; linarith)

end SpherePacking7.R140
