module

public import SpherePacking7.Variance

/-! Near equality in weighted variance forces all six edges into short ranges. Direct evaluation of the Gram determinant on unnormalized displacements gives a uniform Jacobian bound. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def wa := 2/(12-E₃^2)
def wb := 1/2-wa
theorem wa_pos : 0 < wa := by norm_num [wa,E₃]
theorem wb_pos : 0 < wb := by norm_num [wb,wa,E₃]

variable {x i j k z : Space}

theorem sep_sq {a b : Space} (h : 2 ≤ dist a b) : 4 ≤ dist a b^2 :=
  by nlinarith

theorem moment_floor (h : Separated x i j k) (hl : E₃ ≤ dist x i) :
    Q - moment wa wb wb x i j k ≤ epsTail := by
  have hi := pow_le_pow_left₀ (by norm_num [E₃] : 0 ≤ E₃) hl 2
  have hj := sep_sq h.xj
  have hk := sep_sq h.xk
  have hij := sep_sq h.ij
  have hik := sep_sq h.ik
  have hjk := sep_sq h.jk
  norm_num [moment,wa,wb,E₃,Q,epsTail] at hi ⊢
  linarith

structure ShortEdges (x i j k : Space) : Prop where
  xi : 11/2 ≤ dist x i^2 ∧ dist x i^2 ≤ 28/5
  xj : 4 ≤ dist x j^2 ∧ dist x j^2 ≤ 81/20
  xk : 4 ≤ dist x k^2 ∧ dist x k^2 ≤ 81/20
  ij : 4 ≤ dist i j^2 ∧ dist i j^2 ≤ 81/20
  ik : 4 ≤ dist i k^2 ∧ dist i k^2 ≤ 81/20
  jk : 4 ≤ dist j k^2 ∧ dist j k^2 ≤ 81/20

theorem short_edges (h : Separated x i j k) (hl : E₃ ≤ dist x i)
    (hz : z ∈ region x i j k) : ShortEdges x i j k := by
  have hm := moment_lt wa_pos.le wb_pos.le wb_pos.le hz
  have hi := pow_le_pow_left₀ (by norm_num [E₃] : 0 ≤ E₃) hl 2
  have hj := sep_sq h.xj
  have hk := sep_sq h.xk
  have hij := sep_sq h.ij
  have hik := sep_sq h.ik
  have hjk := sep_sq h.jk
  norm_num [moment,wa,wb,E₃,Q] at hi hm
  constructor <;> constructor <;> linarith

theorem det_lower {X Y Z a b c : ℝ}
    (hx : 11/2 ≤ X ∧ X ≤ 28/5) (hy : 4 ≤ Y ∧ Y ≤ 81/20)
    (hz : 4 ≤ Z ∧ Z ≤ 81/20) (ha : 27/10 ≤ a ∧ a ≤ 57/20)
    (hb : 27/10 ≤ b ∧ b ≤ 57/20) (hc : 19/10 ≤ c ∧ c ≤ 21/10) :
    16 ≤ det₃ X Y Z a b c := by
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨yl,yr⟩ := hy
  obtain ⟨zl,zr⟩ := hz
  obtain ⟨al,ar⟩ := ha
  obtain ⟨bl,br⟩ := hb
  obtain ⟨cl,cr⟩ := hc
  have h₁ : 11/2*4*4 ≤ X*Y*Z := by gcongr
  have h₂ : 2*(27/10)*(27/10)*(19/10) ≤ 2*a*b*c := by gcongr
  have h₃ : X*c^2 ≤ 28/5*(21/10)^2 := by gcongr
  have h₄ : Y*b^2 ≤ 81/20*(57/20)^2 := by gcongr
  have h₅ : Z*a^2 ≤ 81/20*(57/20)^2 := by gcongr
  unfold det₃
  linarith

theorem edge_inner (x i j : Space) :
    ⟪j-x,i-x⟫ = (dist x i^2 + dist x j^2 - dist i j^2)/2 := by
  have he := norm_sub_sq_real (j-x) (i-x)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm j i,dist_comm j x,dist_comm i x] at he
  linarith

theorem short_gram (h : ShortEdges x i j k) :
    16 ≤ gram₃ (i-x) (j-x) (k-x) := by
  rw [gram₃,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,dist_comm i x,dist_comm j x,
    dist_comm k x,edge_inner,edge_inner,edge_inner]
  refine det_lower h.xi h.xj h.xk ?_ ?_ ?_ <;> constructor <;>
    linarith [h.xi.1,h.xi.2,h.xj.1,h.xj.2,h.xk.1,h.xk.2,h.ij.1,h.ij.2,
      h.ik.1,h.ik.2,h.jk.1,h.jk.2]

end SpherePacking7.Triple
