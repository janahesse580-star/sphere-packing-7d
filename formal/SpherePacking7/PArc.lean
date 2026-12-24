module

public import SpherePacking7.PRecord

/-! No admissible angles are lost. Both endpoints follow from monotonicity of the cosine-law expression, with no lower restriction other than minus one in the last bucket. -/

@[expose] public noncomputable section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control Set

def leftArc (s r : Shell) (k : ℕ) :=
  if k < 4 then angleBound (R140.lo s) (R140.lo r) (edge (k+1)^2) else -1
def rightArc (s r : Shell) (k : ℕ) :=
  angleBound (R140.hi s) (R140.hi r) (edge k^2)
def Full (s r : Shell) (k : ℕ) := Handles s r k (leftArc s r k) (rightArc s r k)
def All := ∀ s r : Shell, s ≤ r → ∀ k : ℕ, k ≤ 4 → Full s r k

theorem Handles.full {s r : Shell} {k : ℕ} {a b : ℝ} (h : Handles s r k a b)
    (ha : a ≤ leftArc s r k) (hb : rightArc s r k ≤ b) : Full s r k := by
  intro x i j cfg hx hy hk hu
  exact h x i j cfg hx hy hk ⟨ha.trans hu.1,hu.2.trans hb⟩

theorem angle_mono {a b c d w : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : a ≤ c) (hd : b ≤ d) (he : c ≤ E₄) (hf : d ≤ E₄) (hw : 4 ≤ w) :
    angleBound a b w ≤ angleBound c d w := by
  refine (angleBound_mono_left ha hb hw (hd.trans hf) hc).trans ?_
  rw [angleBound_swap c b,angleBound_swap c d]
  exact angleBound_mono_left hb (ha.trans hc) hw he hd

variable {x i j : Space}

theorem Config.arc (h : Config x i j) :
    cosine x i j ∈ Icc
      (leftArc (shell (dist x i)) (shell (dist x j)) (bucket (dist i j)))
      (rightArc (shell (dist x i)) (shell (dist x j)) (bucket (dist i j))) := by
  have h₁ := radial_mem h.xi h.hi
  have h₂ := radial_mem h.xj h.hj
  have hs := sides h.ij
  have hL := radial_limits (shell (dist x i))
  have hR := radial_limits (shell (dist x j))
  constructor
  · unfold leftArc
    split <;> rename_i hk
    · have hw := hs.2 hk
      have hh : 4 ≤ edge (bucket (dist i j)+1)^2 := by nlinarith [h.ij]
      refine (angle_mono hL.1 hR.1 h₁.1 h₂.1 h.hi.le h.hj.le hh).trans ?_
      rw [angleBound,div_le_iff₀ (by have := dist_pos.mpr h.ne₁; have := dist_pos.mpr h.ne₂; positivity)]
      linarith only [cosine_rule x i j,hw]
    · exact (abs_le.mp (cosine_abs h.ne₁ h.ne₂)).1
  · have hh : 4 ≤ edge (bucket (dist i j))^2 := by
      nlinarith [edge_lower _ (bucket_le (dist i j))]
    exact (cosine_bound h.ne₁ h.ne₂ hs.1).trans
      (angle_mono h.xi h.xj h₁.2 h₂.2 hL.2.2 hR.2.2 hh)

theorem ordered (h : All) (cfg : Config x i j) (hs : shell (dist x i) ≤ shell (dist x j)) :
    R140.cost₂ x i j ≤ cap₂ x i j + triH x i j :=
  h _ _ hs _ (bucket_le _) x i j cfg rfl rfl rfl cfg.arc

theorem cost_swap (x i j : Space) : R140.cost₂ x i j = R140.cost₂ x j i := by
  unfold R140.cost₂ R140.chargeP R140.star₂ R140.pay₂
  rw [cosine_swap x i j,R140.K₂_symm]
  simp only [and_comm]

theorem arbitrary (h : All) (cfg : Config x i j) :
    R140.cost₂ x i j ≤ cap₂ x i j + triH x i j := by
  rcases le_total (shell (dist x i)) (shell (dist x j)) with hs|hs
  · exact ordered h cfg hs
  · rw [cost_swap,triH_swap,cap₂,inter_comm]
    exact ordered h cfg.swap hs

end SpherePacking7.PCheck
