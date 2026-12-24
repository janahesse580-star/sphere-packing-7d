module

public import SpherePacking7.TripleComplete
public import SpherePacking7.Assembly

/-! The inner and outer triple estimates together, for every packing without a periodicity assumption. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

open R140

theorem boundT {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    trips (nb hX x) (cap₃ x)/6 + trips (nb hX x) (cost₃ x)/6 ≤ Ltail :=
  trip_cost_le hX hx (TCheck.inner hX hx) (Triple.outer hX hx)

end SpherePacking7
