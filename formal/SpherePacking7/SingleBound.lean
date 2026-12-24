module

public import SpherePacking7.DTransfer
public import SpherePacking7.DCert0
public import SpherePacking7.DCert1
public import SpherePacking7.DCert2
public import SpherePacking7.DCert3

/-! The unconditional singleton bound (D) for every packing centre and every neighbour, including the last part of the fourth shell. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

open Spectral Slice IntPoly

theorem residual_pos (s : Shell) (x : ℝ) (hl : lo s ≤ x) (hu : x ≤ hi s) :
    0 < value (residual s) x := by
  fin_cases s
  · exact certD0 x hl hu
  · exact certD1 x hl hu
  · exact certD2 x hl hu
  · exact certD3 x hl hu

theorem singleton {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ E₄) :
    sPlus x + g x + chargeD x < 0 :=
  dEstimate hl hu (residual_pos _ _ (shell_interval hl hu).1 (shell_interval hl hu).2)

theorem boundD {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X)
    (i : Space) (hi : i ∈ nb hX x) : cap₁ x i + g (dist x i) + cost₁ x i ≤ 0 := by
  obtain ⟨hi',hne,hcut⟩ := (mem_nb hX).mp hi
  have h := singleton (hX hx hi' hne) hcut.le
  rw [cost₁]
  linarith [cap₁_le hne]

end SpherePacking7.R140
