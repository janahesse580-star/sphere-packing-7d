module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Homogeneous Bernstein evaluation by de Casteljau recursion. The subdivision identities hold for every degree and without a sign condition on the entries. -/

@[expose] public section

noncomputable section
namespace SpherePacking7.Bernstein

abbrev Row := ℕ → ℝ

def cone : ℕ → ℝ → ℝ → Row → ℝ
  | 0, _, _, f => f 0
  | n+1, a, b, f =>
      a * cone n a b f + b * cone n a b (fun i => f (i+1))

def eval (n : ℕ) (t : ℝ) (f : Row) := cone n (1-t) t f

theorem cone_congr {n : ℕ} {f g : Row} (a b : ℝ) (he : ∀ i ≤ n, f i = g i) :
    cone n a b f = cone n a b g := by
  induction n generalizing f g with
  | zero => exact he _ le_rfl
  | succ n ih =>
    rw [cone,cone,ih (f:=f) (g:=g) (fun i hi => he i (by omega)),
      ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i hi => he _ (by omega))]

theorem cone_lin (n : ℕ) (a b r s : ℝ) (f g : Row) :
    cone n a b (fun i => r*f i+s*g i) = r*cone n a b f+s*cone n a b g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [cone,cone,cone,ih,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem cone_const (n : ℕ) (a b c : ℝ) :
    cone n a b (fun _ => c) = (a+b)^n*c := by
  induction n with
  | zero => simp [cone]
  | succ n ih => rw [cone,ih,pow_succ];ring

theorem cone_mono {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f g : Row}
    (h : ∀ i ≤ n, f i ≤ g i) : cone n a b f ≤ cone n a b g := by
  induction n generalizing f g with
  | zero => exact h _ le_rfl
  | succ n ih =>
    rw [cone,cone]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) ha)
      (mul_le_mul_of_nonneg_left (ih fun i hi => h (i+1) (by omega)) hb)

theorem cone_swap (n m : ℕ) (a b c d : ℝ) (f : ℕ → Row) :
    cone n a b (fun i => cone m c d (f i)) =
      cone m c d (fun j => cone n a b (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [cone,ih,ih (fun i => f (i+1))]
    exact (cone_lin m c d a b (fun j => cone n a b (fun i => f i j))
      (fun j => cone n a b (fun i => f (i+1) j))).symm

theorem cone_left (n : ℕ) (a b t : ℝ) (f : Row) :
    cone n a b (fun i => eval i t f) = cone n (a+b*(1-t)) (b*t) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [cone,cone]
    have h (i : ℕ) : eval (i+1) t f =
        (1-t)*eval i t f + t*eval i t (fun j => f (j+1)) := rfl
    simp_rw [h]
    rw [cone_lin n a b (1-t) t (fun i => eval i t f)
      (fun i => eval i t (fun j => f (j+1))),ih,ih]
    ring

theorem cone_right (n : ℕ) (a b t : ℝ) (f : Row) :
    cone n a b (fun i => eval (n-i) t (fun j => f (i+j))) =
      cone n (a*(1-t)) (a*t+b) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [cone,cone]
    have h₁ : cone n a b (fun i => eval (n+1-i) t (fun j => f (i+j))) =
        (1-t)*cone n a b (fun i => eval (n-i) t (fun j => f (i+j))) +
        t*cone n a b (fun i => eval (n-i) t (fun j => f (i+j+1))) := by
      rw [← cone_lin]
      apply cone_congr
      intro i hi
      rw [show n+1-i = n-i+1 by omega,eval,cone]
      simp only [eval,add_assoc]
    have h₂ : cone n a b (fun i => eval (n+1-(i+1)) t (fun j => f (i+1+j))) =
        cone n a b (fun i => eval (n-i) t (fun j => f (i+j+1))) := by
      apply cone_congr
      intro i hi
      simp only [Nat.add_sub_add_right,show (fun j => f (i+1+j)) =
        (fun j => f (i+j+1)) by funext j;rw [Nat.add_right_comm]]
    rw [h₁,h₂,ih,ih (fun j => f (j+1))]
    ring

theorem eval_left (n : ℕ) (t : ℝ) (f : Row) :
    eval n t (fun i => eval i (1/2) f) = eval n (t/2) f := by
  rw [eval,cone_left,eval,show 1-t+t*(1-1/2) = 1-t/2 by ring,show t*(1/2) = t/2 by ring]

theorem eval_right (n : ℕ) (t : ℝ) (f : Row) :
    eval n t (fun i => eval (n-i) (1/2) (fun j => f (i+j))) = eval n ((1+t)/2) f := by
  rw [eval,cone_right,eval,show (1-t)*(1-1/2) = 1-(1+t)/2 by ring,
    show (1-t)*(1/2)+t = (1+t)/2 by ring]

theorem eval_const (n : ℕ) (t c : ℝ) : eval n t (fun _ => c) = c := by
  rw [eval,cone_const,sub_add_cancel,one_pow,one_mul]

theorem eval_mono {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {f g : Row}
    (h : ∀ i ≤ n, f i ≤ g i) : eval n t f ≤ eval n t g :=
  cone_mono (sub_nonneg.mpr ht.2) ht.1 h

end SpherePacking7.Bernstein
