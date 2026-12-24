module

public import SpherePacking7.IntPoly

/-! A chain of adjacent closed intervals. Integer widths and both endpoints are verified at every step. -/

@[expose] public section

namespace SpherePacking7.IntPoly

def test (p : Coeff) (d h : ℤ) : ℤ → List ℤ → Bool
  | _, [] => false
  | l, w::q => decide (0 < w) && decide (0 < low (affine l w d p)) &&
    (if q.isEmpty then decide (l+w = h) else test p d h (l+w) q)

def Good (p : Coeff) (d l h : ℤ) :=
  ∀ x : ℝ, (l:ℝ) ≤ (d:ℝ)*x → (d:ℝ)*x ≤ h → 0 < value p x

theorem verify {p : Coeff} {d l h : ℤ} (hd : 0 < d) (q : List ℤ) (ht : test p d h l q) :
    Good p d l h := by
  induction q generalizing l with
  | nil => simp [test] at ht
  | cons w q ih =>
    rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ht
    intro x hl hu
    by_cases hx : d*x ≤ (l:ℝ)+w
    · exact interval hd ht.1.1 ht.1.2 x hl hx
    have hn : ¬ l+w = h := by intro he; rw [← he,Int.cast_add] at hu; exact hx hu
    have hc : test p d h (l+w) q := by
      have he := ht.2
      split at he
      · exact (hn (of_decide_eq_true he)).elim
      · exact he
    exact ih hc x (by rw [Int.cast_add]; exact (lt_of_not_ge hx).le) hu

theorem join {p : Coeff} {d l m h : ℤ} (hl : Good p d l m) (hr : Good p d m h) :
    Good p d l h := by
  intro x hx hx'
  rcases le_total ((d:ℝ)*x) (m:ℝ) with h|h
  · exact hl x hx h
  · exact hr x h hx'

end SpherePacking7.IntPoly
