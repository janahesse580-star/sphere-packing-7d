module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords03

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed0330 : seed 0 3 3 0 dim0330 1279 init0330 :=
  by decide +kernel

theorem seed0340 : seed 0 3 4 0 dim0340 735 init0340 :=
  by decide +kernel

theorem seed1100 : seed 1 1 0 7 dim1100 767 init1100 :=
  by decide +kernel

theorem seed1110 : seed 1 1 1 0 dim1110 863 init1110 :=
  by decide +kernel

theorem seed1111 : seed 1 1 1 7 dim1111 863 init1111 :=
  by decide +kernel

theorem seed1120 : seed 1 1 2 0 dim1120 863 init1120 :=
  by decide +kernel

theorem seed1130 : seed 1 1 3 0 dim1130 1311 init1130 :=
  by decide +kernel

theorem seed1140 : seed 1 1 4 0 dim1140 927 init1140 :=
  by decide +kernel

theorem seed1200 : seed 1 2 0 7 dim1200 991 init1200 :=
  by decide +kernel

theorem seed1210 : seed 1 2 1 0 dim1210 671 init1210 :=
  by decide +kernel

end SpherePacking7.PCheck
