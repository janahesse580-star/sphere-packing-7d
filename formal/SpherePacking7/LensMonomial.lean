module

public import SpherePacking7.LensTangent
public import SpherePacking7.LensSeries

/-! A separate supporting plane for every positive monomial. The reference width and the true width may differ. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

structure InRange (h : ℝ) : Prop where
  lower : 1 ≤ h
  chord_pos : 0 < chord h

variable {t h w v : ℝ}

theorem InRange.pos (r : InRange h) : 0 < h := by linarith [r.lower]

theorem InRange.upper (r : InRange h) : h < R := by
  apply (sq_lt_sq₀ r.pos.le R_pos.le).mp
  rw [R_sq]
  exact sub_pos.mp r.chord_pos

theorem unitCost_pos (r : InRange h) (hw : 0 < w) : 0 < unitCost h w := by
  unfold unitCost amp
  have := r.pos
  have := r.chord_pos
  have := Q_pos
  have := omega5_pos
  positivity

def component (h w : ℝ) (i j : ℕ) :=
  unitCost h w * (w/Q)^i * (w/chord h)^j

def constant (i : ℕ) := (omega5/(7*Q))^2 / Q^(2*i)

theorem constant_pos (i : ℕ) : 0 < constant i := by
  have := Q_pos
  have := omega5_pos
  unfold constant
  positivity

theorem component_pos (r : InRange h) (hw : 0 < w) (i j : ℕ) :
    0 < component h w i j := by
  have := unitCost_pos r hw
  have := r.chord_pos
  have := Q_pos
  unfold component
  positivity

theorem component_sq (r : InRange h) (hw : 0 < w) (i j : ℕ) :
    (component h w i j)^2 = constant i * h^2 * w^(2*(i+j)+9) /
      (chord h * chord h^(2*j)) := by
  have := r.chord_pos
  have := Q_pos
  rw [component,mul_pow,mul_pow,unitCost,mul_pow,mul_pow,amp,div_pow,
    mul_pow (7*Q),sq_sqrt r.chord_pos.le,← pow_mul, mul_comm (9:ℕ), pow_mul,
    sq_sqrt hw.le,← pow_mul,← pow_mul, Nat.mul_comm i 2,Nat.mul_comm j 2,
    div_pow,div_pow,pow_add w (2*(i+j)) 9,mul_add (2:ℕ) i j,pow_add w]
  unfold constant
  ring

theorem ratio_power (rt : InRange t) (rh : InRange h) (hv : 0 < v) (hw : 0 < w) (i j : ℕ) :
    (w/v)^(2*(i+j)+9) ≤ (component h w i j/component t v i j)^2 *
      (tangent t h)^4 * (chord h/chord t)^(2*j) := by
  have hc := constant_pos i
  have ht := rt.pos
  have hh := rh.pos
  have ha := rt.chord_pos
  have hb := rh.chord_pos
  rw [div_pow,div_pow,component_sq rh hw,component_sq rt hv,div_pow]
  field_simp
  linarith only [tangent_four rt.lower ha rh.lower rh.upper.le]

def slopeTerm (t : ℝ) (j : ℕ) := Q/(t*chord t) + 2*j*t/chord t

def plane (t v h w : ℝ) (n j : ℕ) :=
  1 + (2*n+9:ℝ)/2 * (w/v-1) + slopeTerm t j * (h-t)

theorem component_support (rt : InRange t) (rh : InRange h) (hv : 0 < v) (hw : 0 < w)
    (i j : ℕ) :
    component t v i j * plane t v h w (i+j) j ≤ component h w i j := by
  have ht := rt.pos
  have ha := rt.chord_pos
  have H := mean (Nat.le_add_left j i) (div_pos hw hv)
    (div_pos (component_pos rh hw i j) (component_pos rt hv i j))
    (tangent_pos rt.lower ha rh.upper.le) (div_pos rh.chord_pos ha)
    (ratio_power rt rh hv hw i j)
  rw [mul_comm,← le_div_iff₀ (component_pos rt hv i j)]
  refine le_trans ?_ H
  have hu : (chord h / chord t - 1) ≤ -2*t/chord t * (h-t) := by
    field_simp
    unfold chord
    nlinarith [sq_nonneg (h-t)]
  have he : -2*(tangent t h-1) = Q/(t*chord t)*(h-t) := by
    unfold tangent slope; field_simp;ring
  unfold plane slopeTerm
  have he' : 2*(j:ℝ)*t/chord t*(h-t) = -((j:ℝ)*(-2*t/chord t * (h-t))) := by ring
  rw [add_mul _ _ (h-t),he']
  linarith only [he,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) j)]

end SpherePacking7.Lens
