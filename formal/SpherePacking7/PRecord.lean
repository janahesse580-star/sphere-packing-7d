module

public import SpherePacking7.PBand

/-! Combining the two root checks and a replay. The node must only be identified at an actual point of its half-open shell. -/

@[expose] public noncomputable section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control Set

def Handles (s r : Shell) (k : ℕ) (a b : ℝ) :=
  ∀ x i j, Config x i j → shell (dist x i) = s → shell (dist x j) = r →
    bucket (dist i j) = k → cosine x i j ∈ Icc a b →
    R140.cost₂ x i j ≤ cap₂ x i j + triH x i j

variable {s r : Shell} {k n w : ℕ} {d : Dim} {z : Job}

theorem Handles.glue {a b c e : ℝ} (h : Handles s r k a b) (g : Handles s r k c e)
    (hw : c ≤ b) : Handles s r k a e := by
  intro x i j h₀ hs hr hk hu
  rcases le_total (cosine x i j) b with h₁|h₁
  · exact h x i j h₀ hs hr hk ⟨hu.1,h₁⟩
  · exact g x i j h₀ hs hr hk ⟨hw.trans h₁,hu.2⟩

theorem record (hb : boxOk s r n z.box) (hs : seed s r k n d w z) (hr : Checked d k z) :
    Handles s r k z.box.z.left z.box.z.right := by
  intro x i j cfg hx hy hk hu
  subst s r k
  simp only [boxOk,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hb
  obtain ⟨hv,h₁,h₂,h₃⟩ := hb
  have hpt : z.box.Contains (actual x i j) := by
    unfold Box.Contains actual
    dsimp only
    rw [h₁,h₂,(radial_eq _).1,(radial_eq _).2,(radial_eq _).1,(radial_eq _).2]
    exact ⟨radial_mem cfg.xi cfg.hi,radial_mem cfg.xj cfg.hj,hu⟩
  obtain ⟨p,hp,he⟩ := hpt.preimage
  have hpx : z.box.x.atVal p.x = dist x i := congrArg Point.x he
  have hpy : z.box.y.atVal p.y = dist x j := congrArg Point.y he
  have hpz : z.box.z.atVal p.z = cosine x i j := congrArg Point.z he
  let l : Layout := ⟨d,w⟩
  have ha : Agree l p (TCheck.coord l dx z.box.x) (dist x i) := by
    rw [← hpx]; exact input_x _ _ _ _ hv.1.1
  have he' : Agree l p (TCheck.coord l dy z.box.y) (dist x j) := by
    rw [← hpy]; exact input_y _ _ _ _ hv.2.1.1
  have hc : Agree l p (TCheck.coord l dz z.box.z) (cosine x i j) := by
    rw [← hpz]; exact input_z _ _ _ _ hv.2.2.1
  have hn : Agree l p (lerp l dx (-1) 1 1) (R140.node (shell (dist x i)) (dist x i)) := by
    rw [← hpx] at h₁ ⊢
    rw [radial_at _ _ h₁]
    exact input_x _ _ _ _ (by decide)
  have hm : Agree l p (lerp l dy (-1) 1 1) (R140.node (shell (dist x j)) (dist x j)) := by
    rw [← hpy] at h₂ ⊢
    rw [radial_at _ _ h₂]
    exact input_y _ _ _ _ (by decide)
  have hf := expr_ok cfg.hi cfg.hj ha he' hc hn hm (coversSector_sound h₃ hu)
  have hg := legal_ok (k:=bucket (dist i j)) ha he' hc
  rw [width_eq] at hg
  simp only [seed,Bool.and_eq_true] at hs
  obtain ⟨tm,f⟩ := check_sound hs.1 hp hf
  obtain ⟨tg,g⟩ := check_sound hs.2 hp hg
  have hside := sides cfg.ij
  have hl : (bias:ℝ) ≤ bias + factor * (dist i j ^ 2 - edge (bucket (dist i j))^2) :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hside.1))
  have h := replay_sound hr ⟨hv,tm,tg⟩ p hp _ _ f g hl x i j cfg.ne₁ cfg.ne₂ he hside.2
  have hfac : (0:ℝ) < factor := by norm_num [factor,TCheck.factor]
  have hh := (mul_le_mul_iff_right₀ hfac).mp (le_of_add_le_add_left h)
  exact sub_le_iff_le_add.mp hh

end SpherePacking7.PCheck
