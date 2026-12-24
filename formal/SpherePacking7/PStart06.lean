module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords06
public import SpherePacking7.PStart02

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed2320 : seed 2 3 2 0 dim2320 671 init2320 :=
  by decide +kernel

theorem seed2321 : seed 2 3 2 7 dim2321 895 init2321 :=
  by decide +kernel

theorem seed2330 : seed 2 3 3 0 dim2330 895 init2330 :=
  by decide +kernel

theorem seed2331 : seed 2 3 3 7 dim2331 735 init2331 :=
  by decide +kernel

theorem seed2340 : seed 2 3 4 0 dim2340 735 init2340 :=
  by decide +kernel

theorem seed3300 : seed 3 3 0 7 dim3300 1279 init3300 :=
  by decide +kernel

theorem seed3310 : seed 3 3 1 7 dim3310 1311 init3310 :=
  by decide +kernel

theorem seed3320 : seed 3 3 2 7 dim3320 895 init3320 :=
  by decide +kernel

theorem seed3330 : seed 3 3 3 0 dim3330 959 init3330 :=
  by decide +kernel

theorem seed3331 : seed 3 3 3 7 dim3331 959 init3331 :=
  by decide +kernel

end SpherePacking7.PCheck
