module

public import SpherePacking7.LocalEnergy
public import SpherePacking7.PolyAlgebra

/-! Integer coordinates for the 14 radial basis functions. Equality is checked against the harmonic recurrence on every shell. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur IntPoly

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

def phiDen : ℤ := 1327684662027

def rawPhi : Fin 14 → Coeff :=
  ![[1327684662027],
    [-1063475414283627, 531073864810800],
    [1277765046419446827, -1276170497140352400, 318644318886480000],
    [-1705815627986351991627, 2555530623912758464800, -1276170497140352400000, 212429545924320000000],
    [1327684662027],
    [-40764836474829, 19669402400400],
    [1876783348648611, -1811770509992400, 437097831120000],
    [-96013156530603109, 139040658191186400, -67102611481200000, 10792539040000000],
    [1327684662027],
    [-27757872352611, 12350554995600],
    [869835945285171, -774638298212400, 172333325520000],
    [1327684662027],
    [-34067971353897, 13902457194000],
    [1310596322109687, -1070198053002000, 218363202000000]]

def phiZ (s : Shell) (i : Fin 14) : Coeff :=
  if off s ≤ i.val ∧ i.val < off s + len s then rawPhi i else []

theorem value_phiZ (s : Shell) (i : Fin 14) (x : ℝ) :
    value (phiZ s i) x = (phiDen:ℝ) * phiAt s x i := by
  fin_cases s <;> fin_cases i <;>
    norm_num [phiZ,phiDen,rawPhi,phiAt,off,len,node,lo,hi,E₀,E₁,E₂,E₃,E₄,
      P,gegen,Harmonic.c,Harmonic.d,value] <;> ring

end SpherePacking7.R140
