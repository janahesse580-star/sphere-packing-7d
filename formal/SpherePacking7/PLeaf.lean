module

public import SpherePacking7.PCheck

/-! Soundness of every pair leaf, including rejection by an upper endpoint of the opposite edge. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open MeasureTheory

noncomputable def edge (k : ℕ) := (edgeF k).real

noncomputable def width (x y z : ℝ) := x^2+y^2-2*z*x*y

theorem width_eq (x i j : Space) :
    width (dist x i) (dist x j) (cosine x i j) = dist i j ^ 2 := by
  rw [width,cosine_rule x i j]
  ring

theorem width_mono {a b x y z t : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) (hz : z ≤ t) (ht : t*x ≤ 2) (hu : t*b ≤ 2) :
    width a b t ≤ width x y z := by
  have h₁ : 0 ≤ (x-a)*(x+a-2*t*b) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ (y-b)*(y+b-2*t*x) := mul_nonneg (by linarith) (by linarith)
  have h₃ : 0 ≤ (t-z)*x*y := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  unfold width
  linarith only [h₁,h₂,h₃]

theorem away_sound {B : Box} {p : Point} {k : ℕ}
    (h : away k B) (hp : B.Contains p) :
    k < 4 ∧ edge (k+1)^2 < width p.x p.y p.z := by
  simp only [away,Bool.and_eq_true,decide_eq_true_eq,Frac.le_real,Frac.lt_real,
    widthF,Frac.real_lo,Frac.real_hi,Frac.real_pow,Frac.real_mul,Frac.real_add,
    Frac.real_sub,Frac.real_lit2,and_assoc] at h
  obtain ⟨hk,ha,hb,hx,hy,hw⟩ := h
  refine ⟨hk,lt_of_lt_of_le hw (width_mono ha hb hp.1.1 hp.2.1.1 hp.2.2.2 ?_ ?_)⟩
  · linarith only [below_edge (ha.trans hp.1.1) hp.1.2 le_rfl hx]
  · linarith only [below_edge hb (hp.2.1.1.trans hp.2.1.2) le_rfl hy]

def aim (k : ℕ) : Target := fun p a b =>
  (bias:ℝ) ≤ b → ∀ x i j : Space, x ≠ i → x ≠ j → p = actual x i j →
    (k < 4 → dist i j ^ 2 ≤ edge (k+1)^2) →
      a ≤ (bias:ℝ) + factor * cap₂ x i j

theorem test_sound (d : Dim) (k : ℕ) (z : Job) (c : Mark) (hc : test d k z c) :
    Proved d bits z (aim k) := by
  intro hr p hp a b ha hb hy x i j hi hj he hw
  have hz : (bias:ℝ) ≤ bias + factor * cap₂ x i j :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  cases c with
  | zero =>
    rw [test] at hc
    exact (ha.trans (val_le hp hr.2.1 hc)).trans hz
  | dual u v =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact (dual_imp hp ha hb hc.1 hc.2 hy).trans hz
  | infeasible =>
    rw [test] at hc
    have han := hy.trans (hb.trans (val_le hp hr.2.2 hc))
    have hn : bias ≤ bias - 1 := by exact_mod_cast han
    norm_num [bias,TCheck.bias] at hn
  | outside =>
    rw [test] at hc
    obtain ⟨hk,h⟩ := away_sound hc (hr.1.contains hp)
    rw [he] at h
    simp only [actual,width_eq] at h
    exact (not_lt_of_ge (hw hk) h).elim
  | affine n c e l u v =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact (line_imp hp ha hb hc.1.1 hc.1.2 hy).trans (plane_sound hr.1 hp hc.2 hi hj he)

theorem replay_sound {d : Dim} {k : ℕ} {j : Job} (h : Checked d k j) :
    Proved d bits j (aim k) := h _ (test_sound d k)

end SpherePacking7.PCheck
