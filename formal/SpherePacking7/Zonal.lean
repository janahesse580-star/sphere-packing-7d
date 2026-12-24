module

public import SpherePacking7.KernelTrace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! Normalized homogeneous Gegenbauer recurrence and its differential invariants. The recurrence never divides by the norm of an argument. -/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped Classical RealInnerProductSpace ContDiff

namespace SpherePacking7.Harmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def c (n j : ℝ) := (n+2*j-2)/(n+j-2)
def d (n j : ℝ) := -j/(n+j-2)

/-- The inputs are the dot product and the product of squared norms. -/
def gegen (n : ℕ) (t s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | j+2 => c n (j+1) * (t * gegen n t s (j+1)) +
           d n (j+1) * (s * gegen n t s j)

def Z (n j : ℕ) : Kernel E := fun x y => gegen n ⟪x,y⟫ (sq x * sq y) j

def P (n j : ℕ) (t : ℝ) := gegen n t 1 j

def nextK (n j : ℝ) (f g : Kernel E) := lin (c n j) (d n j) (dotK * f) (radK * g)

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {f g h : Kernel E} {j : ℝ}

theorem Z_step (n j : ℕ) :
    (Z n (j+2) : Kernel E) = nextK n (j+1) (Z n (j+1)) (Z n j) := rfl

theorem regular_next (hf : Regular f) (hg : Regular g) (n j : ℝ) :
    Regular (nextK n j f g) :=
  (regular_dot.mul hf).lin (regular_rad.mul hg) _ _

theorem Z_regular (n j : ℕ) : Regular (Z n j : Kernel E) := by
  induction j using Nat.twoStepInduction with
  | zero => exact regular_unit
  | one => exact regular_dot
  | more j h₁ h₂ => exact regular_next h₂ h₁ _ _

theorem Z_previous (hn : 3 ≤ n) (k : ℕ) (x y : E) :
    ((n:ℝ) + ((k:ℝ)+1) - 3) * Z n (k+1) x y =
    ((n:ℝ) + 2*((k:ℝ)+1) - 4) * ⟪x,y⟫ * Z n k x y -
    ((k:ℝ)+1-1) * (sq x * sq y) * Z n (k-1) x y := by
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  cases k with
  | zero => simp only [Z,gegen,Nat.cast_zero]; ring
  | succ k =>
    rw [Z_step,Nat.succ_sub_one, Nat.cast_succ]
    simp only [nextK,lin,Pi.mul_apply,dotK,radK,c,d]
    have hp : 0 < (n:ℝ) + ((k:ℝ)+1) - 2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    field_simp
    ring

structure Identities (j : ℝ) (f g : Kernel E) : Prop where
  e₁ : ∀ x y, dx f x x y = j * f x y
  e₂ : ∀ x y, dy f y x y = j * f x y
  l : ∀ x y, dx f y x y = j * sq y * g x y
  r : ∀ x y, dy f x x y = j * sq x * g x y
  tr : ∀ x y, traceK b f x y = j * (n+2*j-2) * g x y

theorem identities_zero : Identities b 0 unitK unitK := by
  constructor <;> intros <;> simp only [dx_unit,dy_unit,trace_unit,zero_mul]

theorem identities_one : Identities b 1 dotK unitK := by
  constructor <;> intros <;> simp only [dx_dot,dy_dot,trace_dot,dotK,unitK,sq] <;> ring

theorem dx_next (hf : Regular f) (hg : Regular g) (n j : ℝ) (v x y : E) :
    dx (nextK n j f g) v x y =
      c n j * (⟪x,y⟫ * dx f v x y + f x y * ⟪v,y⟫) +
      d n j * (sq x * sq y * dx g v x y + g x y * (2*⟪v,x⟫ * sq y)) := by
  rw [nextK,dx_lin (regular_dot.mul hf) (regular_rad.mul hg),dx_mul regular_dot hf,
    dx_mul regular_rad hg,dx_dot,dx_rad]
  rfl

theorem dy_next (hf : Regular f) (hg : Regular g) (n j : ℝ) (v x y : E) :
    dy (nextK n j f g) v x y =
      c n j * (⟪x,y⟫ * dy f v x y + f x y * ⟪x,v⟫) +
      d n j * (sq x * sq y * dy g v x y + g x y * (2*⟪v,y⟫ * sq x)) := by
  rw [nextK,dy_lin (regular_dot.mul hf) (regular_rad.mul hg),dy_mul regular_dot hf,
    dy_mul regular_rad hg,dy_dot,dy_rad]
  rfl

set_option maxHeartbeats 1500000 in
theorem identities_step (hf : Regular f) (hg : Regular g)
    (hi : Identities b j f g) (hg' : Identities b (j-1) g h)
    (hden : 0 < (n:ℝ) + j - 2)
    (hp : ∀ x y, ((n:ℝ)+j-3) * f x y =
      ((n:ℝ)+2*j-4) * ⟪x,y⟫ * g x y - (j-1) * (sq x * sq y) * h x y) :
    Identities b (j+1) (nextK n j f g) f := by
  constructor
  · intro x y
    rw [dx_next hf hg,hi.e₁,hg'.e₁]
    simp only [nextK,lin,Pi.mul_apply,dotK,radK,sq]
    ring
  · intro x y
    rw [dy_next hf hg,hi.e₂,hg'.e₂]
    simp only [nextK,lin,Pi.mul_apply,dotK,radK,sq]
    ring
  · intro x y
    rw [dx_next hf hg,hi.l,hg'.l,real_inner_comm x y,← sq]
    unfold c d
    field_simp
    linear_combination -j * sq y * hp x y
  · intro x y
    rw [dy_next hf hg,hi.r,hg'.r,← sq]
    unfold c d
    field_simp
    linear_combination -j * sq x * hp x y
  · intro x y
    rw [nextK, trace_lin b (regular_dot.mul hf) (regular_rad.mul hg),
      trace_dot_mul b hf,trace_rad_mul b hg,hi.tr,hi.e₁,hi.e₂,hg'.tr,hg'.l,hg'.r]
    unfold c d
    field_simp
    linear_combination -j * ((n:ℝ)+2*j) * hp x y

theorem identities (hn : 3 ≤ n) (k : ℕ) :
    Identities b k (Z n k) (Z n (k-1)) := by
  induction k using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero]; exact identities_zero _
  | one => rw [Nat.cast_one]; exact identities_one _
  | more k h₁ h₂ =>
    have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.succ_sub_one,Nat.cast_succ,Nat.cast_succ,Z_step]
    rw [Nat.succ_sub_one,Nat.cast_succ] at h₂
    exact identities_step b (Z_regular n _) (Z_regular n _) h₂
      (by rwa [add_sub_cancel_right]) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
        (Z_previous hn k)

end SpherePacking7.Harmonic
