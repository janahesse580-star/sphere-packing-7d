module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords01

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed0045 : seed 0 0 4 5 dim0045 575 init0045 :=
  by decide +kernel

theorem seed0046 : seed 0 0 4 6 dim0046 959 init0046 :=
  by decide +kernel

theorem seed0100 : seed 0 1 0 0 dim0100 671 init0100 :=
  by decide +kernel

theorem seed0101 : seed 0 1 0 7 dim0101 863 init0101 :=
  by decide +kernel

theorem seed0110 : seed 0 1 1 0 dim0110 863 init0110 :=
  by decide +kernel

theorem seed0111 : seed 0 1 1 7 dim0111 671 init0111 :=
  by decide +kernel

theorem seed0120 : seed 0 1 2 0 dim0120 895 init0120 :=
  by decide +kernel

theorem seed0130 : seed 0 1 3 0 dim0130 1087 init0130 :=
  by decide +kernel

theorem seed0140 : seed 0 1 4 0 dim0140 959 init0140 :=
  by decide +kernel

theorem seed0200 : seed 0 2 0 7 dim0200 1183 init0200 :=
  by decide +kernel

end SpherePacking7.PCheck
