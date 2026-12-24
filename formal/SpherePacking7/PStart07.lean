module

public import SpherePacking7.PSeed
public import SpherePacking7.PWords07
public import SpherePacking7.PStart03

/-! Checks of the two initial nets by exact reduction. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem seed3340 : seed 3 3 4 0 dim3340 511 init3340 :=
  by decide +kernel

end SpherePacking7.PCheck
