module

public import SpherePacking7.ControlZonal

/-! The three compactly supported profiles as piecewise polynomials on closed intervals. -/

@[expose] public section

namespace SpherePacking7.Control

open R140 Harmonic Schur Net
open scoped Classical

variable {l : Layout} {p : Point} {a b t : Node} {x y u : ℝ} {j k : ℕ}

def OnBand (t r s : ℝ) (on : Prop) := if on then r ≤ t ∧ t ≤ s else t ≤ r ∨ s ≤ t

def Bands (j : ℕ) (t : ℝ) : Prop :=
  OnBand t (-1/25) (1/20) (j = 4 ∨ j = 5) ∧
  OnBand t (-3/5) (-2/5) (j = 1) ∧ OnBand t (-1/10) 0 (j = 3 ∨ j = 4)

theorem OnBand.eq {t r s : ℝ} {on : Prop} [Decidable on] (h : OnBand t r s on) (hrs : r ≤ s) :
    max ((t-r)*(s-t)) 0 = if on then (t-r)*(s-t) else 0 := by
  unfold OnBand at h
  by_cases he : on
  · rw [ite_eq_left he] at h ⊢
    exact max_eq_left (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2))
  rw [ite_eq_right he] at h ⊢
  apply max_eq_right
  rcases h with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (h.trans hrs))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hrs.trans h)) (sub_nonpos.mpr h)

def profile (l : Layout) (on : Bool) (r s t : Node) :=
  if on then (Node.sub l t r).mul (Node.sub l s t) else whole 0

theorem profile_ok {on : Prop} [Decidable on] (h : OnBand u x y on) (hxy : x ≤ y)
    (ha : Agree l p a x) (hb : Agree l p b y) (ht : Agree l p t u) :
    Agree l p (profile l (decide on) a b t) (max ((u-x)*(y-u)) 0) := by
  rw [h.eq hxy]
  unfold profile
  by_cases he : on
  · simpa only [he,decide_true,ite_true] using (ht.sub ha).mul (hb.sub ht)
  · simpa only [he,decide_false,Bool.false_eq_true,ite_false] using constant_zero l p

def prof₀ (l : Layout) (j : ℕ) (t : Node) :=
  profile l (decide (j = 4 ∨ j = 5)) (rat (-1) 25) (rat 1 20) t

theorem prof₀_ok (h : Bands j u) (ht : Agree l p t u) :
    Agree l p (prof₀ l j t) (H₀ u) := by
  unfold H₀
  rw [show u + 1/25 = u - -1/25 by ring]
  apply profile_ok h.1 (by norm_num) _ _ ht
  · simpa using rat_ok l p (-1) (d:=25) (by decide)
  · simpa using rat_ok l p 1 (d:=20) (by decide)

def prof₁ (l : Layout) (j : ℕ) (t : Node) :=
  (profile l (decide (j = 1)) (rat (-3) 5) (rat (-2) 5) t).smul 100

theorem prof₁_ok (h : Bands j u) (ht : Agree l p t u) :
    Agree l p (prof₁ l j t) (H₁ u) := by
  unfold H₁
  rw [show u + 3/5 = u - -3/5 by ring]
  have H := profile_ok h.2.1 (by norm_num)
    (a:=rat (-3) 5) (b:=rat (-2) 5)
    (by simpa using rat_ok l p (-3) (d:=5) (by decide))
    (by simpa using rat_ok l p (-2) (d:=5) (by decide)) ht
  simpa only [Int.cast_ofNat,prof₁] using H.smul 100

def prof₂ (l : Layout) (j : ℕ) (t : Node) :=
  (profile l (decide (j = 3 ∨ j = 4)) (rat (-1) 10) (whole 0) t).smul 400

theorem prof₂_ok (h : Bands j u) (ht : Agree l p t u) :
    Agree l p (prof₂ l j t) (H₂ u) := by
  unfold H₂
  rw [show -u * (u+1/10) = (u - -1/10)*(0-u) by ring]
  have H := profile_ok h.2.2 (by norm_num)
    (a:=rat (-1) 10) (by simpa using rat_ok l p (-1) (d:=10) (by decide)) (constant_zero _ _) ht
  simpa only [Int.cast_ofNat,prof₂] using H.smul 400

def localized (l : Layout) (j : ℕ) (t : Node) : Fin 7 → Node :=
  let h := (prof₀ l j t).smul 500
  ![whole 1,t,(Node.sub l ((t.pow 2).smul 3) (whole 1)).divide 2,h,
    (Node.sub l (t.smul 20) (rat 1 10)).mul h,prof₁ l j t,prof₂ l j t]

theorem localized_ok (h : Bands j u) (ht : Agree l p t u) (i : Fin 7) :
    Agree l p (localized l j t i) (spot u i) := by
  have he : Agree l p ((prof₀ l j t).smul 500) (hStar u) := by
    simpa only [hStar,Int.cast_ofNat] using (prof₀_ok h ht).smul 500
  fin_cases i
  · exact constant_one _ _
  · exact ht
  · have hw := (((ht.pow 2).smul 3).sub (constant_one _ _)).divide (d:=2) (by decide)
    simpa [localized,spot] using hw
  · exact he
  · have hw := ((ht.smul 20).sub (rat_ok l p 1 (d:=10) (by decide))).mul he
    simpa [localized,spot] using hw
  · exact prof₁_ok h ht
  · exact prof₂_ok h ht

def locK (l : Layout) (j k : ℕ) (a b t : Node) :=
  addAll l 7 fun i => (projectedK l i.val a b t).mul
    (matrix l (M i) (localized l j a) (localized l k b))

theorem locK_ok (hj : Bands j x) (hk : Bands k y) (ha : Agree l p a x)
    (hb : Agree l p b y) (ht : Agree l p t u) :
    Agree l p (locK l j k a b t) (localK x y u) :=
  addAll_ok fun i => (projectedK_ok i.val ha hb ht).mul
    (matrix_ok (M i) (localized_ok hj ha) (localized_ok hk hb))

end SpherePacking7.Control
