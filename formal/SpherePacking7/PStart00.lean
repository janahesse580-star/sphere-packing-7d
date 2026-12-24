module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords00

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed0000 : seed 0 0 0 6 dim0000 863 init0000 :=
  by decide +kernel

theorem seed0001 : seed 0 0 0 7 dim0001 863 init0001 :=
  by decide +kernel

theorem seed0010 : seed 0 0 1 6 dim0010 767 init0010 :=
  by decide +kernel

theorem seed0020 : seed 0 0 2 6 dim0020 1183 init0020 :=
  by decide +kernel

theorem seed0030 : seed 0 0 3 6 dim0030 1247 init0030 :=
  by decide +kernel

theorem seed0040 : seed 0 0 4 0 dim0040 543 init0040 :=
  by decide +kernel

theorem seed0041 : seed 0 0 4 1 dim0041 543 init0041 :=
  by decide +kernel

theorem seed0042 : seed 0 0 4 2 dim0042 543 init0042 :=
  by decide +kernel

theorem seed0043 : seed 0 0 4 3 dim0043 607 init0043 :=
  by decide +kernel

theorem seed0044 : seed 0 0 4 4 dim0044 575 init0044 :=
  by decide +kernel

end SpherePacking7.PCheck
