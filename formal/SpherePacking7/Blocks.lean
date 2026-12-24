module

public import SpherePacking7.R140A0
public import SpherePacking7.R140A1
public import SpherePacking7.R140A2
public import SpherePacking7.R140A3
public import SpherePacking7.R140A4
public import SpherePacking7.R140B0
public import SpherePacking7.R140B1
public import SpherePacking7.R140B2
public import SpherePacking7.R140M
public import SpherePacking7.Constants
public import Mathlib.Tactic.FinCases

/-! The full R140 block families. In the augmented blocks coordinate zero is the constant feature. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Schur

def A : Fin 15 → ZMat 14 :=
  ![tail A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14]

theorem A_pd (j : Fin 15) : PD (A j) := by
  fin_cases j
  · exact A0_pd.tail
  · exact A1_pd
  · exact A2_pd
  · exact A3_pd
  · exact A4_pd
  · exact A5_pd
  · exact A6_pd
  · exact A7_pd
  · exact A8_pd
  · exact A9_pd
  · exact A10_pd
  · exact A11_pd
  · exact A12_pd
  · exact A13_pd
  · exact A14_pd

def M : Fin 7 → ZMat 7 :=
  ![tail M0, M1, M2, M3, M4, M5, M6]

theorem M_pd (j : Fin 7) : PD (M j) := by
  fin_cases j
  · exact M0_pd.tail
  · exact M1_pd
  · exact M2_pd
  · exact M3_pd
  · exact M4_pd
  · exact M5_pd
  · exact M6_pd

abbrev Family := Fin 3

def width : Family → ℕ := ![11,11,7]

def fam0 (j : Fin 11) : ZMat (11-j.val) :=
  match j with
  | ⟨0,_⟩ => tail B0_0
  | ⟨1,_⟩ => B0_1
  | ⟨2,_⟩ => B0_2
  | ⟨3,_⟩ => B0_3
  | ⟨4,_⟩ => B0_4
  | ⟨5,_⟩ => B0_5
  | ⟨6,_⟩ => B0_6
  | ⟨7,_⟩ => B0_7
  | ⟨8,_⟩ => B0_8
  | ⟨9,_⟩ => B0_9
  | ⟨10,_⟩ => B0_10

theorem fam0_pd (j : Fin 11) : PD (fam0 j) := by
  fin_cases j
  · exact B0_0_pd.tail
  · exact B0_1_pd
  · exact B0_2_pd
  · exact B0_3_pd
  · exact B0_4_pd
  · exact B0_5_pd
  · exact B0_6_pd
  · exact B0_7_pd
  · exact B0_8_pd
  · exact B0_9_pd
  · exact B0_10_pd

def fam1 (j : Fin 11) : ZMat (11-j.val) :=
  match j with
  | ⟨0,_⟩ => tail B1_0
  | ⟨1,_⟩ => B1_1
  | ⟨2,_⟩ => B1_2
  | ⟨3,_⟩ => B1_3
  | ⟨4,_⟩ => B1_4
  | ⟨5,_⟩ => B1_5
  | ⟨6,_⟩ => B1_6
  | ⟨7,_⟩ => B1_7
  | ⟨8,_⟩ => B1_8
  | ⟨9,_⟩ => B1_9
  | ⟨10,_⟩ => B1_10

theorem fam1_pd (j : Fin 11) : PD (fam1 j) := by
  fin_cases j
  · exact B1_0_pd.tail
  · exact B1_1_pd
  · exact B1_2_pd
  · exact B1_3_pd
  · exact B1_4_pd
  · exact B1_5_pd
  · exact B1_6_pd
  · exact B1_7_pd
  · exact B1_8_pd
  · exact B1_9_pd
  · exact B1_10_pd

def fam2 (j : Fin 7) : ZMat (7-j.val) :=
  match j with
  | ⟨0,_⟩ => tail B2_0
  | ⟨1,_⟩ => B2_1
  | ⟨2,_⟩ => B2_2
  | ⟨3,_⟩ => B2_3
  | ⟨4,_⟩ => B2_4
  | ⟨5,_⟩ => B2_5
  | ⟨6,_⟩ => B2_6

theorem fam2_pd (j : Fin 7) : PD (fam2 j) := by
  fin_cases j
  · exact B2_0_pd.tail
  · exact B2_1_pd
  · exact B2_2_pd
  · exact B2_3_pd
  · exact B2_4_pd
  · exact B2_5_pd
  · exact B2_6_pd

def B : (l : Family) → (j : Fin (width l)) → ZMat (width l - j.val)
  | ⟨0,_⟩ => fam0
  | ⟨1,_⟩ => fam1
  | ⟨2,_⟩ => fam2

def Bplus : (l : Family) → ZMat (width l + 1)
  | ⟨0,_⟩ => B0_0
  | ⟨1,_⟩ => B1_0
  | ⟨2,_⟩ => B2_0

theorem width_pos (l : Family) : 0 < width l := by fin_cases l <;> decide

theorem B_pd (l : Family) (j : Fin (width l)) : PD (B l j) := by
  revert j
  fin_cases l
  · exact fam0_pd
  · exact fam1_pd
  · exact fam2_pd

theorem Bplus_pd (l : Family) : PD (Bplus l) := by
  fin_cases l
  · exact B0_0_pd
  · exact B1_0_pd
  · exact B2_0_pd

theorem B_zero (l : Family) : B l ⟨0,width_pos l⟩ = tail (Bplus l) := by
  fin_cases l <;> rfl

def scale : ℝ := 10^17
theorem scale_pos : 0 < scale := by norm_num [scale]

theorem A_corner : (A0 0 0:ℝ) / scale = 2 * theta := by
  have h : A0 0 0 = 2132275979860000000 := by decide
  rw [h]
  norm_num [theta,scale]

def price : Family → ℝ := ![10728844546931/10^17,1138490672993/10^17,2400645909/(2*10^16)]
def bump : ℝ := 126622183/10^17

theorem price_pos (l : Family) : 0 < price l := by
  fin_cases l <;> norm_num [price]

theorem bump_pos : 0 < bump := by norm_num [bump]

end SpherePacking7.R140
