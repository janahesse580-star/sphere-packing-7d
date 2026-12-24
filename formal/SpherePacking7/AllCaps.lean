module

public import SpherePacking7.SpectralBound
public import SpherePacking7.SingleBound
public import SpherePacking7.PairBound
public import SpherePacking7.TripleBound

/-! The local estimate with all three cap arguments supplied. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical

namespace SpherePacking7


open Spectral MeasureTheory

theorem all_caps {X : Set Space} (hX : IsPacking X) (x : Space) (hx : x ∈ X) :
    volume.real (capUnion hX x) + localG hX g x ≤ theta + Ltail + Hcost hX x :=
  cap_cost_le hX hx g (R140.boundD hX hx) (boundP hX hx) (boundT hX hx)

end SpherePacking7
