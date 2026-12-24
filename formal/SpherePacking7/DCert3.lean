module

public import SpherePacking7.DData

/-! Consecutive rational strips on closed shell 3. Each positive sign is decided by kernel reduction. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur IntPoly

set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

private theorem part3_0 : Good (residual 3) 1024000 2411520 2563556 :=
  verify (by decide) [111735, 40301] (by decide +kernel)

private theorem part3_1 : Good (residual 3) 1024000 2563556 2583611 :=
  verify (by decide) [13370, 6685] (by decide +kernel)

private theorem part3_2 : Good (residual 3) 1024000 2583611 2589341 :=
  verify (by decide) [3629, 2101] (by decide +kernel)

private theorem part3_3 : Good (residual 3) 1024000 2589341 2592397 :=
  verify (by decide) [1337, 1719] (by decide +kernel)

private theorem part3_4 : Good (residual 3) 1024000 2592397 2607104 :=
  verify (by decide) [14707] (by decide +kernel)

theorem certD3 (x : ℝ) (hl : lo 3 ≤ x) (hu : x ≤ hi 3) :
    0 < value (residual 3) x := by
  have h := (join (join part3_0 part3_1) (join part3_2 (join part3_3 part3_4)))
  norm_num [lo,hi,E₀,E₁,E₂,E₃,E₄] at hl hu
  exact h x (by push_cast; linarith) (by push_cast; linarith)

end SpherePacking7.R140
