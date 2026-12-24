module

public import SpherePacking7.GridInk

/-! A simultaneous affine comparison with a nonnegative multiplier for the opposite-edge inequality. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

def lineTest (d : Dim) (b W m g u v : ℕ) (l : Line) :=
  decide (W < 2^b) && decide (W*u + W*v < 2^b) &&
  small b (size d) W m && small b (size d) W g && l.good d b &&
    leFields b (size d) (m*u+g*v) (l.ink d b)

variable {d : Dim} {b W m g u v c : ℕ} {l : Line} {p : Point}

theorem line_entries (h : lineTest d b W m g u v l)
    {i j k : ℕ} (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    digit (b+2) m (loc d i j k) * u + digit (b+2) g (loc d i j k) * v ≤ l.atIdx d i j k := by
  simp only [lineTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hw,hb⟩,hm⟩,hg⟩,hl⟩,hc⟩ := h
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
  rw [← hh,← Line.digit_ink hl hi hj hk]
  exact leFields_sound (fun j => by rw [hh];exact he j) (Line.tame hl) hc (loc_lt hi hj hk)

theorem line_le (hp : Inside p) (h : lineTest d b W m g u v l) :
    u * val d b m p + v * val d b g p ≤ l.atPoint d p := by
  rw [val,val,← tensor_lin,← eval_line]
  refine tensor_mono hp fun i hi j hj k hk => ?_
  unfold entry
  rw [mul_comm (u:ℝ),mul_comm (v:ℝ)]
  exact_mod_cast line_entries h hi hj hk

theorem line_imp {x y : ℝ} (hp : Inside p)
    (hx : x ≤ val d b m p) (hy : y ≤ val d b g p)
    (hu : 0 < u) (h : lineTest d b W m g u v (l.price u v c)) (ha : (c:ℝ) ≤ y) :
    x ≤ l.atPoint d p := by
  have hh := line_le hp h
  rw [Line.priced] at hh
  have h₁ := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) u)
  have h₂ := mul_le_mul_of_nonneg_left (ha.trans hy) (Nat.cast_nonneg (α:=ℝ) v)
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hu : (0:ℝ) < u)).mp
  linarith

end SpherePacking7.Net
