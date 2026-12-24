module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords04
public import SpherePacking7.PStart00

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed1211 : seed 1 2 1 7 dim1211 799 init1211 :=
  by decide +kernel

theorem seed1220 : seed 1 2 2 0 dim1220 799 init1220 :=
  by decide +kernel

theorem seed1221 : seed 1 2 2 7 dim1221 671 init1221 :=
  by decide +kernel

theorem seed1230 : seed 1 2 3 0 dim1230 1119 init1230 :=
  by decide +kernel

theorem seed1240 : seed 1 2 4 0 dim1240 895 init1240 :=
  by decide +kernel

theorem seed1300 : seed 1 3 0 7 dim1300 1087 init1300 :=
  by decide +kernel

theorem seed1310 : seed 1 3 1 7 dim1310 1279 init1310 :=
  by decide +kernel

theorem seed1320 : seed 1 3 2 0 dim1320 671 init1320 :=
  by decide +kernel

theorem seed1321 : seed 1 3 2 7 dim1321 703 init1321 :=
  by decide +kernel

theorem seed1330 : seed 1 3 3 0 dim1330 927 init1330 :=
  by decide +kernel

end SpherePacking7.PCheck
