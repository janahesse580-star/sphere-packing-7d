module

public import SpherePacking7.PRange

/-! Closed-sector labels and canonical radial intervals. The label only selects the local polynomial after its endpoint conditions are validated. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control Set TCheck.Fast

def radial (s : Shell) : Span :=
  ![⟨400,401,200⟩,⟨401,428,200⟩,⟨428,471,200⟩,⟨2355,2546,1000⟩] s

theorem radial_eq (s : Shell) :
    (radial s).left = R140.lo s ∧ (radial s).right = R140.hi s := by
  fin_cases s <;> norm_num [radial,R140.lo,R140.hi,Span.left,Span.right,E₀,E₁,E₂,E₃,E₄]

def coversBand (z : Span) (a b : Frac) (on : Bool) :=
  if on then Frac.le a (lo z) && Frac.le (hi z) b
  else Frac.le (hi z) a || Frac.le b (lo z)

def coversSector (s j : ℕ) (z : Span) :=
  (if j = 7 then Frac.le (1/2) (lo z) else Frac.le (hi z) (1/2)) &&
  (if s = 0 then
    coversBand z (-1/25) (1/20) (decide (j = 4 ∨ j = 5)) &&
    coversBand z (-3/5) (-2/5) (decide (j = 1)) &&
    coversBand z (-1/10) 0 (decide (j = 3 ∨ j = 4))
  else true)

def boxOk (s r : Shell) (j : ℕ) (B : Box) :=
  decide B.Valid && decide (B.x = radial s) && decide (B.y = radial r) && coversSector r.val j B.z

theorem coversBand_sound {z : Span} {u : ℝ} {a b : Frac} {on : Prop} [Decidable on]
    (h : coversBand z a b (decide on)) (hu : u ∈ Icc z.left z.right) :
    OnBand u a.real b.real on := by
  simp only [coversBand,decide_eq_true_eq] at h
  unfold OnBand
  split <;> rename_i he
  · rw [ite_eq_left he,Bool.and_eq_true,Frac.le_real,Frac.le_real,Frac.real_lo,Frac.real_hi] at h
    exact ⟨h.1.trans hu.1,hu.2.trans h.2⟩
  · rw [ite_eq_right he,Bool.or_eq_true,Frac.le_real,Frac.le_real,Frac.real_lo,Frac.real_hi] at h
    exact h.imp (hu.2.trans ·) (·.trans hu.1)

theorem coversSector_sound {s j : ℕ} {z : Span} {u : ℝ}
    (h : coversSector s j z) (hu : u ∈ Icc z.left z.right) :
    Sector s j u := by
  rw [coversSector,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · split <;> rename_i he
    · rw [ite_eq_left he,Frac.le_real,Frac.real_lo,Frac.real_div,Frac.real_lit1,Frac.real_lit2] at h₁
      exact h₁.trans hu.1
    · rw [ite_eq_right he,Frac.le_real,Frac.real_hi,Frac.real_div,Frac.real_lit1,Frac.real_lit2] at h₁
      exact hu.2.trans h₁
  · intro hs
    rw [ite_eq_left hs,Bool.and_eq_true,Bool.and_eq_true] at h₂
    have ha := coversBand_sound h₂.1.1 hu
    have hb := coversBand_sound h₂.1.2 hu
    have hc := coversBand_sound h₂.2 hu
    simpa only [Bands,Frac.real_div,Frac.real_neg,Frac.real_lit0,Frac.real_lit1,Frac.real_lit2,
      Frac.real_lit3,Frac.real_lit5,Frac.real_lit10,Frac.real_lit20,Frac.real_lit25] using
        And.intro ha (And.intro hb hc)

theorem radial_at (s : Shell) (z : Span) (h : z = radial s) (v : ℝ) :
    R140.node s (z.atVal v) = ((-1:ℤ)*(1-v)+(1:ℤ)*v)/(1:ℕ) := by
  rw [h,Span.at_eq,(radial_eq s).1,(radial_eq s).2,R140.node]
  have hh := sub_ne_zero.mpr (radial_limits s).2.1.ne'
  push_cast
  field_simp
  ring

end SpherePacking7.PCheck
