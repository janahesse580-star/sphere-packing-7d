module

public import SpherePacking7.E7Fundamental
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! Identification of the binary model with the scaled E₇ root lattice.
Rows generate exactly the lattice, with twice the simply-laced Cartan Gram matrix. -/

@[expose] public section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace SpherePacking7.E7


def rows : Axis → Grid :=
  ![![ 2, 0, 0, 0, 0, 0, 0],
    ![-1, 0,-1, 0,-1, 0,-1],
    ![-1, 0, 1, 0, 1, 0,-1],
    ![ 0,-1,-1, 0, 0,-1, 1],
    ![-1, 0, 1, 0,-1, 0, 1],
    ![ 0, 1,-1,-1, 1, 0, 0],
    ![ 0, 0, 0, 2, 0, 0, 0]]

def twiceInv : Axis → Grid :=
  ![![ 1, 0, 0, 0, 0, 0, 0],
    ![ 2, 1, 1, 0, 2, 2, 1],
    ![ 1, 0, 1, 0, 1, 0, 0],
    ![ 0, 0, 0, 0, 0, 0, 1],
    ![-1,-1, 0, 0,-1, 0, 0],
    ![-4,-2,-3,-2,-3,-2,-1],
    ![-1,-1,-1, 0, 0, 0, 0]]

def cartan : Axis → Grid :=
  ![![ 2,-1,-1, 0,-1, 0, 0],
    ![-1, 2, 0, 0, 0, 0, 0],
    ![-1, 0, 2,-1, 0, 0, 0],
    ![ 0, 0,-1, 2, 0, 0, 0],
    ![-1, 0, 0, 0, 2,-1, 0],
    ![ 0, 0, 0, 0,-1, 2,-1],
    ![ 0, 0, 0, 0, 0,-1, 2]]

def parity : Axis → Word := ![0,1,1,2,1,6,0]
def markIndex (u : Word) (i : Axis) : ℤ :=
  (∑ k : Axis, (symbol u k : ℤ) * twiceInv k i) / 2

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem rows_mod_two : ∀ i j : Axis, rows i j % 2 = (symbol (parity i) j : ℤ) := by
  decide +kernel

theorem gram_z : ∀ i j : Axis, ∑ k : Axis, rows i k * rows j k = 2 * cartan i j := by
  decide +kernel

theorem rows_inv : ∀ i j : Axis,
    ∑ k : Axis, rows i k * twiceInv k j = if i = j then 2 else 0 := by
  decide +kernel

theorem inv_rows : ∀ i j : Axis,
    ∑ k : Axis, twiceInv i k * rows k j = if i = j then 2 else 0 := by
  decide +kernel

theorem mark_index : ∀ (u : Word) (i : Axis),
    ∑ j : Axis, markIndex u j * rows j i = (symbol u i : ℤ) := by
  decide +kernel

end SpherePacking7.E7
