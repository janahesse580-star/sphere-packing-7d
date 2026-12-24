module

public import SpherePacking7.Payment
public import SpherePacking7.TriangleSum

/-! The fixed one-, two-, three-index coefficients, with all price terms on the kernel side. The result applies directly to an arbitrary packing. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

def baseD (d : ℝ) := radialLin d + K₂ d d 1 / 2

def star₁ (d : ℝ) := if shell d = 0 then starD else 0
def star₂ (d e u : ℝ) := if shell d = 0 ∧ shell e = 0 then starP u else 0
def star₃ (d e r a b c : ℝ) :=
  if shell d = 0 ∧ shell e = 0 ∧ shell r = 0 then starT a b c else 0

def pay₁ (l : Family) (d : ℝ) := if (shell d).val ≤ l.val then layerD l else 0
def pay₂ (l : Family) (d e u : ℝ) :=
  if (shell d).val ≤ l.val ∧ (shell e).val ≤ l.val then layerP l u + pricePair l u else 0
def pay₃ (l : Family) (d e r a b c : ℝ) :=
  if (shell d).val ≤ l.val ∧ (shell e).val ≤ l.val ∧ (shell r).val ≤ l.val then
    layerT l a b c - priceTriple l a b c else 0

def chargeD (d : ℝ) := baseD d + star₁ d + ∑ l, pay₁ l d
def chargeP (d e u : ℝ) := K₂ d e u + star₂ d e u + ∑ l, pay₂ l d e u
def chargeT (d e r a b c : ℝ) := (0:ℝ) + star₃ d e r a b c + ∑ l, pay₃ l d e r a b c

def cost₁ (x i : Space) := chargeD (dist x i)
def cost₂ (x i j : Space) := chargeP (dist x i) (dist x j) (cosine x i j)
def cost₃ (x i j k : Space) :=
  chargeT (dist x i) (dist x j) (dist x k) (cosine x i j) (cosine x i k) (cosine x j k)

variable {X : Set Space} {x : Space}

theorem near_unit (hX : IsPacking X) (x : Space) (b : ℝ) :
    ∀ i ∈ near hX x b, ‖direction x i‖ = 1 :=
  fun _ hi => norm_direction ((mem_near hX).mp hi).2.1

theorem radial_energy (hX : IsPacking X) (x : Space) :
    0 ≤ theta + energy (nb hX x) (fun i => baseD (dist x i))
      (fun i j => K₂ (dist x i) (dist x j) (cosine x i j)) (fun _ _ _ => 0) := by
  unfold energy
  rw [show trips (nb hX x) (fun _ _ _ => 0) = 0 by simp [trips,pairs],zero_div,add_zero,← add_assoc]
  exact radial_expansion (near_unit hX x E₄) (dist x)

theorem star_energy (hX : IsPacking X) (x : Space) :
    0 ≤ energy (nb hX x) (fun i => star₁ (dist x i))
      (fun i j => star₂ (dist x i) (dist x j) (cosine x i j))
      (fun i j k => star₃ (dist x i) (dist x j) (dist x k)
        (cosine x i j) (cosine x i k) (cosine x j k)) := by
  have h : 0 ≤ energy (near hX x E₁) (fun _ => starD) (fun i j => starP (cosine x i j))
      (fun i j k => starT (cosine x i j) (cosine x i k) (cosine x j k)) :=
    star_expansion (near_unit hX x E₁)
  rw [first_near,energy_filter] at h
  exact h

theorem family_energy (hX : IsPacking X) (hx : x ∈ X) (l : Family) :
    0 ≤ energy (nb hX x) (fun i => pay₁ l (dist x i))
      (fun i j => pay₂ l (dist x i) (dist x j) (cosine x i j))
      (fun i j k => pay₃ l (dist x i) (dist x j) (dist x k)
        (cosine x i j) (cosine x i k) (cosine x j k)) := by
  have h := paid_layer (near_unit hX x (edge l)) l (quota_bound hX hx l)
  rw [nested_near,energy_filter] at h
  exact h

theorem combined_energy (hX : IsPacking X) (hx : x ∈ X) :
    0 ≤ theta + energy (nb hX x) (cost₁ x) (cost₂ x) (cost₃ x) := by
  unfold cost₁ cost₂ cost₃ chargeD chargeP chargeT
  rw [energy_add,energy_add,energy_sum,← add_assoc,← add_assoc]
  exact add_nonneg (add_nonneg (radial_energy hX x) (star_energy hX x))
    (Finset.sum_nonneg (fun l _ => family_energy hX hx l))

theorem chargeT_outer {d e r a b c : ℝ} (h : E₃ ≤ d ∨ E₃ ≤ e ∨ E₃ ≤ r) :
    chargeT d e r a b c = 0 := by
  have hh (l : Family) : edge l ≤ E₃ := by fin_cases l <;> norm_num [edge,E₁,E₂,E₃]
  have he : E₁ ≤ E₃ := (cut_order.2.1.trans cut_order.2.2.1).le
  have h₁ : ¬ (d < E₁ ∧ e < E₁ ∧ r < E₁) := by
    rintro ⟨hd,he',hr⟩
    rcases h with h|h|h <;> linarith
  have h₂ (l : Family) : ¬ (d < edge l ∧ e < edge l ∧ r < edge l) := by
    rintro ⟨hd,he',hr⟩
    rcases h with h|h|h <;> linarith [hh l]
  simp [chargeT,star₃,pay₃,cut_iff,shell_zero,h₁,h₂]

end SpherePacking7.R140
