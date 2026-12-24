module

public import SpherePacking7.DData

/-! Consecutive rational strips on closed shell 0. Each positive sign is decided by kernel reduction. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur IntPoly

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem part0_0 : Good (residual 0) 204800 409600 409667 :=
  verify (by decide) [35, 32] (by decide +kernel)

private theorem part0_1 : Good (residual 0) 204800 409667 410083 :=
  verify (by decide) [103, 313] (by decide +kernel)

private theorem part0_2 : Good (residual 0) 204800 410083 410342 :=
  verify (by decide) [195, 64] (by decide +kernel)

private theorem part0_3 : Good (residual 0) 204800 410342 410386 :=
  verify (by decide) [27, 17] (by decide +kernel)

private theorem part0_4 : Good (residual 0) 204800 410386 410624 :=
  verify (by decide) [37, 201] (by decide +kernel)

theorem certD0 (x : ℝ) (hl : lo 0 ≤ x) (hu : x ≤ hi 0) :
    0 < value (residual 0) x := by
  have h := (join (join part0_0 part0_1) (join part0_2 (join part0_3 part0_4)))
  norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
  exact h x (by push_cast; linarith) (by push_cast; linarith)

end SpherePacking7.R140
