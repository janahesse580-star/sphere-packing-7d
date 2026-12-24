module

public import SpherePacking7.Energy
public import SpherePacking7.TriangleData

/-! The concrete R140 radial, projected and localized energies with their zero-degree augmentations. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

def lo : Shell → ℝ := ![E₀,E₁,E₂,E₃]
def hi : Shell → ℝ := ![E₁,E₂,E₃,E₄]
def off : Shell → ℕ := ![0,4,8,11]
def len : Shell → ℕ := ![4,4,3,3]
def node (s : Shell) (d : ℝ) := 2 * (d-lo s)/(hi s-lo s)-1

def L (m : ℕ) (t : ℝ) : Vec m := fun i => P 3 i.val t

def phiAt (s : Shell) (d : ℝ) : Vec 14 := fun i =>
  if off s ≤ i.val ∧ i.val < off s + len s then P 3 (i.val-off s) (node s d) else 0

def phi (d : ℝ) : Vec 14 := phiAt (shell d) d

def K₂ (d e t : ℝ) := ∑ j : Fin 15, P 7 j.val t * bil (A j) (phi d) (phi e)
def radialLin (d : ℝ) := linear A0 (phi d)

def anchor (l : Family) (a b t : ℝ) :=
  ∑ j : Fin (width l), W j.val a b t *
    bil (B l j) (L (width l-j.val) a) (L (width l-j.val) b)

def anchorLin (l : Family) (t : ℝ) := linear (Bplus l) (L (width l) t)
def anchorC (l : Family) := corner (Bplus l)

def H₀ (t : ℝ) := max ((t+1/25)*(1/20-t)) 0
def hStar (t : ℝ) := 500 * H₀ t
def H₁ (t : ℝ) := 100 * max ((t+3/5)*(-2/5-t)) 0
def H₂ (t : ℝ) := 400 * max (-t*(t+1/10)) 0

def spot (t : ℝ) : Vec 7 :=
  ![1,t,(3*t^2-1)/2,hStar t,(20*t-1/10)*hStar t,H₁ t,H₂ t]

def localK (a b t : ℝ) :=
  ∑ j : Fin 7, W j.val a b t * bil (M j) (spot a) (spot b)

def localLin (t : ℝ) := linear M0 (spot t)
def localC := corner M0

def toll (l : Family) (t : ℝ) :=
  price l * max (t-1/2) 0 + if l = 0 then bump * H₀ t else 0

theorem toll_nonneg (l : Family) (t : ℝ) : 0 ≤ toll l t := by
  refine add_nonneg (mul_nonneg (price_pos l).le (le_max_right _ _)) ?_
  split
  · exact mul_nonneg bump_pos.le (le_max_right _ _)
  · exact le_rfl

theorem K₂_symm (d e t : ℝ) : K₂ d e t = K₂ e d t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bil_symm (A_pd j)]

theorem anchor_symm (l : Family) (a b t : ℝ) : anchor l a b t = anchor l b a t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W_swap, bil_symm (B_pd l j)]

theorem localK_symm (a b t : ℝ) : localK a b t = localK b a t := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W_swap, bil_symm (M_pd j)]

variable {α : Type} {s : Finset α} {u : Space} {v : α → Space}

theorem radial_nonneg (hv : ∀ i ∈ s, ‖v i‖ = 1) (r : α → ℝ) :
    0 ≤ theta + (∑ i ∈ s, radialLin (r i)) +
      (∑ i ∈ s, ∑ k ∈ s, K₂ (r i) (r k) ⟪v i,v k⟫)/2 := by
  have h := sum_degrees (m:=fun _ : Fin 15 => 14) (s:=s) 0 A A0 A_pd A0_pd rfl
    (fun _ i => phi (r i)) (fun j i k => P 7 j.val ⟪v i,v k⟫)
    (fun j => P_factors hv _) (fun _ _ _ _ => rfl)
  have hc : corner A0 = 2 * theta := A_corner
  rw [hc] at h
  unfold radialLin K₂
  linarith

theorem anchor_nonneg (hu : ‖u‖ = 1) (hv : ∀ i ∈ s, ‖v i‖ = 1) (l : Family) :
    0 ≤ (∑ i ∈ s, ∑ k ∈ s, anchor l ⟪u,v i⟫ ⟪u,v k⟫ ⟪v i,v k⟫) +
      2 * (∑ i ∈ s, anchorLin l ⟪u,v i⟫) + anchorC l :=
  sum_degrees (s:=s) (m:=fun j : Fin (width l) => width l-j.val) ⟨0,width_pos l⟩
    (B l) (Bplus l) (B_pd l) (Bplus_pd l) (B_zero l)
    (fun j i => L (width l-j.val) ⟪u,v i⟫)
    (fun j i k => W j.val ⟪u,v i⟫ ⟪u,v k⟫ ⟪v i,v k⟫)
    (fun j => W_factors hu hv j.val) (fun _ _ _ _ => rfl)

theorem local_nonneg (hu : ‖u‖ = 1) (hv : ∀ i ∈ s, ‖v i‖ = 1) :
    0 ≤ (∑ i ∈ s, ∑ k ∈ s, localK ⟪u,v i⟫ ⟪u,v k⟫ ⟪v i,v k⟫) +
      2 * (∑ i ∈ s, localLin ⟪u,v i⟫) + localC :=
  sum_degrees (s:=s) (m:=fun _ : Fin 7 => 7) 0 M M0 M_pd M0_pd rfl
    (fun _ i => spot ⟪u,v i⟫) (fun j i k => W j.val ⟪u,v i⟫ ⟪u,v k⟫ ⟪v i,v k⟫)
    (fun j => W_factors hu hv j.val) (fun _ _ _ _ => rfl)

theorem L_one (m : ℕ) : L m 1 = fun _ => 1 := by
  ext i
  exact P_one (by decide : 3 ≤ 3) _

theorem anchor_diag (l : Family) (u : ℝ) : anchor l u u 1 =
    ∑ j : Fin (width l), (1-u^2)^j.val *
      bil (B l j) (L (width l-j.val) u) (L (width l-j.val) u) := by
  simp only [anchor,W_diag]

theorem anchor_vertex (l : Family) (u : ℝ) :
    anchor l 1 u u = bil (tail (Bplus l)) (fun _ => 1) (L (width l) u) := by
  let z : Fin (width l) := ⟨0,width_pos l⟩
  unfold anchor
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · have hz : W z.val 1 u u = 1 := rfl
    rw [hz,one_mul,L_one]
    exact congrArg (fun A => bil A (fun _ => 1) (L (width l) u)) (B_zero l)
  · intro j _ hne
    have hj : j.val ≠ 0 := fun h => hne (Fin.ext h)
    have hw : W j.val 1 u u = 0 := by
      have hh := diagonal (by decide : 3 ≤ 6) j.val 0
      simpa [W,zero_pow hj] using hh
    rw [hw,zero_mul]

end SpherePacking7.R140
