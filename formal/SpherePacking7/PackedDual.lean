module

public import SpherePacking7.BoxTree

/-! Certified linear combinations of two rounded nets. A smaller digit mask supplies explicit room for the multipliers. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

variable {d : Dim} {b m g c u v a W : ℕ} {p : Point}

def small (b l W x : ℕ) := (x &&& copies (b+2) l W) == x

def dual (d : Dim) (b W m g u v c : ℕ) :=
  decide (W < 2^b) && decide (W*u + W*v < 2^b) &&
  small b (size d) W m && small b (size d) W g && below b (size d) (m*u+g*v) c

theorem small_le {l : ℕ} (hw : W < 2^b) (h : small b l W m) (j : ℕ) :
    digit (b+2) m j ≤ W := by
  rw [← eq_of_beq h,digit_and]
  refine Nat.and_le_right.trans ?_
  rw [digit_copies (by omega) (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  split <;> omega

theorem dual_entries (h : dual d b W m g u v c) {i : ℕ} (hi : i < size d) :
    digit (b+2) m i * u + digit (b+2) g i * v ≤ c := by
  simp only [dual,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,hb⟩,hm⟩,hg⟩,hc⟩ := h
  have he (j : ℕ) : digit (b+2) m j * u + digit (b+2) g j * v < 2^b := by
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (small_le hw hm j))
      (Nat.mul_le_mul_right _ (small_le hw hg j))) hb
  have hb' (j : ℕ) := (he j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b+2))
  have hu (j : ℕ) : digit (b+2) m j * u < 2^(b+2) := by have := hb' j; omega
  have hv (j : ℕ) : digit (b+2) g j * v < 2^(b+2) := by have := hb' j; omega
  have hs (j : ℕ) : digit (b+2) (m*u) j + digit (b+2) (g*v) j < 2^(b+2) := by
    rw [digit_mul hu,digit_mul hv]
    exact hb' j
  have hh (j : ℕ) : digit (b+2) (m*u+g*v) j = digit (b+2) m j * u + digit (b+2) g j * v := by
    rw [digit_add hs,digit_mul hu,digit_mul hv]
  rw [← hh]
  exact below_sound (fun j => by rw [hh];exact he j) hc hi

theorem dual_le (hp : Inside p) (h : dual d b W m g u v c) :
    u * val d b m p + v * val d b g p ≤ c := by
  rw [val,val,← tensor_lin,← tensor_const d p (c:ℝ)]
  refine tensor_mono hp fun i hi j hj k hk => ?_
  unfold entry
  rw [mul_comm (u:ℝ),mul_comm (v:ℝ)]
  exact_mod_cast dual_entries h (loc_lt hi hj hk)

theorem dual_imp {x y : ℝ} (hp : Inside p)
    (hx : x ≤ val d b m p) (hy : y ≤ val d b g p)
    (hu : 0 < u) (h : dual d b W m g u v ((u+v)*a)) (ha : (a:ℝ) ≤ y) :
    x ≤ a := by
  have hh := dual_le hp h
  push_cast at hh
  have h₁ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) u)
  have h₂ := mul_le_mul_of_nonneg_left (ha.trans hy) (Nat.cast_nonneg (α:=ℝ) v)
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hu : (0:ℝ) < u)).mp
  linarith

end SpherePacking7.Net
