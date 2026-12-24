module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! A transparent integer-polynomial evaluator. The head is the constant coefficient. -/

@[expose] public section

namespace SpherePacking7.IntPoly

abbrev Coeff := List ℤ

noncomputable def value : Coeff → ℝ → ℝ
  | [], _ => 0
  | a::p, t => a + t * value p t

def add : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def scale (n : ℤ) (p : Coeff) := p.map (fun a => n*a)

def comb (j : ℕ) (p q : Coeff) : Coeff :=
  add (scale (4*(j:ℤ)+7) p) (add (0::scale (-4) p) (scale (-2*(j:ℤ)) q))

theorem value_add (p q : Coeff) (t : ℝ) :
    value (add p q) t = value p t + value q t := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q =>
      rw [add,value,value,value,ih,Int.cast_add]
      ring

theorem value_scale (n : ℤ) (p : Coeff) (t : ℝ) : value (scale n p) t = n * value p t := by
  induction p with
  | nil => simp [value,scale]
  | cons a p ih =>
    rw [show scale n (a::p) = (n*a)::scale n p from rfl,value,ih,value,Int.cast_mul]
    ring

theorem value_comb (j : ℕ) (p q : Coeff) (t : ℝ) :
    value (comb j p q) t =
    (4*(j:ℝ)+7-4*t) * value p t - 2*(j:ℝ)*value q t := by
  rw [comb,value_add,value_add,value]
  simp only [value_scale]
  push_cast
  ring

/-- Affine substitution with a positive common denominator. -/
def affine (a b d : ℤ) : Coeff → Coeff
  | [] => []
  | z::p =>
    let q := affine a b d p
    add [z*d^(p.length+1)] (add (scale a q) (0::scale b q))

theorem value_affine (a b d : ℤ) (hd : 0 < d) (p : Coeff) (t : ℝ) :
    value (affine a b d p) t =
    (d:ℝ)^p.length * value p (((a:ℝ)+b*t)/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction p with
  | nil => simp [value,affine]
  | cons z p ih =>
    rw [affine]
    dsimp only
    simp only [value_add,value,value_scale,ih,List.length_cons,Int.cast_zero,
      Int.cast_mul,Int.cast_pow,pow_succ]
    field_simp
    ring

/-- A lower bound on the unit interval, certified without division. -/
def low : Coeff → ℤ
  | [] => 0
  | z::p => z + min 0 (low p)

theorem low_le (p : Coeff) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : (low p:ℝ) ≤ value p t := by
  induction p with
  | nil => simp [low,value]
  | cons z p ih =>
    rw [low,value,Int.cast_add,Int.cast_min,Int.cast_zero]
    apply add_le_add_right
    rcases le_total 0 (value p t) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg ht h)
    · exact (min_le_right _ _).trans (ih.trans (le_mul_of_le_one_left h hu))

def allPos : Coeff → Bool
  | [] => true
  | z::p => decide (0 < z) && allPos p

theorem nonneg_allPos {p : Coeff} (hp : allPos p) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ value p t := by
  induction p with
  | nil => exact le_rfl
  | cons z p ih =>
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [value]
    exact add_nonneg (by exact_mod_cast hp.1.le) (mul_nonneg ht (ih hp.2))

theorem pos_allPos {p : Coeff} (hp : allPos p) (hne : p ≠ []) {t : ℝ} (ht : 0 ≤ t) :
    0 < value p t := by
  cases p with
  | nil => contradiction
  | cons z p =>
    simp only [allPos, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [value]
    exact add_pos_of_pos_of_nonneg (by exact_mod_cast hp.1) (mul_nonneg ht (nonneg_allPos hp.2 ht))

theorem interval {a b d : ℤ} {p : Coeff}
    (hd : 0 < d) (hb : 0 < b) (h : 0 < low (affine a b d p))
    (x : ℝ) (hl : (a:ℝ) ≤ d*x) (hu : d*x ≤ (a:ℝ) + b) : 0 < value p x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  let t : ℝ := (d*x-a)/b
  have h₁ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hb'.le
  have h₂ : t ≤ 1 := (div_le_one hb').mpr (by linarith)
  have hp : (0:ℝ) < (low (affine a b d p) : ℝ) := by exact_mod_cast h
  have hh := hp.trans_le (low_le _ h₁ h₂)
  have he : ((a:ℝ)+b*t)/d = x := by unfold t; field_simp; ring
  rw [value_affine a b d hd,he] at hh
  exact pos_of_mul_pos_right hh (by positivity)

theorem ray {a : ℤ} {p : Coeff} (h : allPos (affine a 1 1 p))
    (hne : affine a 1 1 p ≠ []) (x : ℝ) (hl : (a:ℝ) ≤ x) : 0 < value p x := by
  have ht := pos_allPos h hne (sub_nonneg.mpr hl)
  rw [value_affine _ _ _ (by decide)] at ht
  simpa using ht

end SpherePacking7.IntPoly
