module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords02

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed0210 : seed 0 2 1 0 dim0210 639 init0210 :=
  by decide +kernel

theorem seed0211 : seed 0 2 1 7 dim0211 671 init0211 :=
  by decide +kernel

theorem seed0220 : seed 0 2 2 0 dim0220 863 init0220 :=
  by decide +kernel

theorem seed0221 : seed 0 2 2 7 dim0221 799 init0221 :=
  by decide +kernel

theorem seed0230 : seed 0 2 3 0 dim0230 1055 init0230 :=
  by decide +kernel

theorem seed0240 : seed 0 2 4 0 dim0240 895 init0240 :=
  by decide +kernel

theorem seed0300 : seed 0 3 0 7 dim0300 1087 init0300 :=
  by decide +kernel

theorem seed0310 : seed 0 3 1 7 dim0310 991 init0310 :=
  by decide +kernel

theorem seed0320 : seed 0 3 2 0 dim0320 671 init0320 :=
  by decide +kernel

theorem seed0321 : seed 0 3 2 7 dim0321 959 init0321 :=
  by decide +kernel

end SpherePacking7.PCheck
