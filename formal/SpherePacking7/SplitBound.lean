module

public import SpherePacking7.Bernstein
public import SpherePacking7.PackedSplit

/-! Comparison with exact Bernstein evaluation. Each midpoint rounds upwards; this invariant is preserved on both half intervals. -/

@[expose] public section

noncomputable section
namespace SpherePacking7.Packed

open Bernstein

variable {b s n r p i j k x : ℕ}

def entry (b x i : ℕ) : ℝ := digit (b+2) x i

def line (b s n p j x : ℕ) (i : ℕ) := entry b x (index s n p j i)

theorem half_avg (hx : Tame b x) (hj : j < s) (hi : i < n) (hp : p < r) :
    (1-1/2)*line b s n p j x i + 1/2*line b s n p j x (i+1) ≤
      line b s n p j (half b (lanes s n r) s x) i := by
  have hh : index s n p j i < lanes s n r := index_lt hj hi.le hp
  unfold line entry
  rw [half_digit hx hh,show index s n p j (i+1) = index s n p j i + s by unfold index;ring]
  have h (a c : ℕ) : (1-1/2)*(a:ℝ) + 1/2*c ≤ ((↑((a+c+1)/2 : ℕ)):ℝ) := by
    have he : (a:ℝ)+c ≤ 2*↑((a+c+1)/2 : ℕ) := by
      exact_mod_cast (show a+c ≤ 2*((a+c+1)/2) by omega)
    linarith
  exact h _ _

theorem rounds_bound (hx : Tame b x) (hj : j < s) (hi : i+k ≤ n) (hp : p < r) :
    eval k (1/2) (fun m => line b s n p j x (i+m)) ≤
      line b s n p j (rounds b s n r k x) i := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ (ih (half_tame _ _ _ _) (by omega))
    rw [eval,cone,← cone_lin]
    refine eval_mono (t:=1/2) (by constructor <;> norm_num) ?_
    intro t ht
    simp only [← add_assoc]
    exact half_avg hx hj (by omega) hp

theorem split_left (hx : Tame b x) (hj : j < s) (hp : p < r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    eval n (t/2) (line b s n p j x) ≤
      eval n t (line b s n p j (split b s n r x).1) := by
  rw [← eval_left]
  apply eval_mono ht
  intro i hi
  have he := rounds_bound (i:=0) (n:=n) (k:=i) hx hj (by omega) hp
  simp only [zero_add] at he
  unfold line entry at he ⊢
  rw [left_field b hj hi hp]
  exact he

theorem split_right (hx : Tame b x) (hj : j < s) (hp : p < r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    eval n ((1+t)/2) (line b s n p j x) ≤
      eval n t (line b s n p j (split b s n r x).2) := by
  rw [← eval_right]
  apply eval_mono ht
  intro i hi
  unfold line entry
  rw [right_field b hj hi hp]
  exact rounds_bound (i:=i) (n:=n) (k:=n-i) hx hj (by omega) hp

end SpherePacking7.Packed
