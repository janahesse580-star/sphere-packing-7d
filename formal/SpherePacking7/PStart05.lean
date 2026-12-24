module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords05
public import SpherePacking7.PStart01

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed1331 : seed 1 3 3 7 dim1331 959 init1331 :=
  by decide +kernel

theorem seed1340 : seed 1 3 4 0 dim1340 703 init1340 :=
  by decide +kernel

theorem seed2200 : seed 2 2 0 7 dim2200 1215 init2200 :=
  by decide +kernel

theorem seed2210 : seed 2 2 1 7 dim2210 831 init2210 :=
  by decide +kernel

theorem seed2220 : seed 2 2 2 0 dim2220 831 init2220 :=
  by decide +kernel

theorem seed2221 : seed 2 2 2 7 dim2221 831 init2221 :=
  by decide +kernel

theorem seed2230 : seed 2 2 3 0 dim2230 895 init2230 :=
  by decide +kernel

theorem seed2240 : seed 2 2 4 0 dim2240 927 init2240 :=
  by decide +kernel

theorem seed2300 : seed 2 3 0 7 dim2300 927 init2300 :=
  by decide +kernel

theorem seed2310 : seed 2 3 1 7 dim2310 1055 init2310 :=
  by decide +kernel

end SpherePacking7.PCheck
