module

public import SpherePacking7.DiffKernel

/-! The mixed trace in an orthonormal frame and its two product rules. -/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped Classical RealInnerProductSpace ContDiff

namespace SpherePacking7.Harmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitK : Kernel E := fun _ _ => 1
def dotK : Kernel E := fun x y => ⟪x,y⟫
def radK : Kernel E := fun x y => sq x * sq y

theorem dx_unit (v x y : E) : dx unitK v x y = 0 := D_const _ _ _
theorem dy_unit (v x y : E) : dy unitK v x y = 0 := D_const _ _ _

theorem regular_unit : Regular (unitK : Kernel E) where
  left _ := differentiable_const _
  right _ := differentiable_const _
  cross v x := by
    rw [show dx unitK v x = fun _ => 0 from funext (dx_unit _ _)]
    exact differentiable_const _

theorem dx_dot (v x y : E) : dx dotK v x y = ⟪v,y⟫ := D_inner₁ _ _ _
theorem dy_dot (v x y : E) : dy dotK v x y = ⟪x,v⟫ := D_inner₂ _ _ _

theorem mixed_dot (v x y : E) : mixed dotK v x y = sq v := by
  rw [mixed,dy,show dx dotK v x = fun w => ⟪v,w⟫ from funext (dx_dot _ _)]
  exact D_inner₂ _ _ _

theorem regular_dot : Regular (dotK : Kernel E) where
  left y := differentiable_id.inner ℝ (differentiable_const y)
  right x := (differentiable_const x).inner ℝ differentiable_id
  cross v x := by
    rw [show dx dotK v x = fun w => ⟪v,w⟫ from funext (dx_dot _ _)]
    exact (differentiable_const v).inner ℝ differentiable_id

theorem sq_diff : Differentiable ℝ (sq : E → ℝ) := sq_smooth.differentiable (by simp)

theorem dx_rad (v x y : E) : dx radK v x y = 2 * ⟪v,x⟫ * sq y := by
  unfold dx radK
  rw [D_mul sq_diff (differentiable_const _),D_const,D_sq]
  ring

theorem dy_rad (v x y : E) : dy radK v x y = 2 * ⟪v,y⟫ * sq x := by
  unfold dy radK
  rw [D_mul (differentiable_const _) sq_diff,D_const,D_sq]
  ring

theorem mixed_rad (v x y : E) : mixed radK v x y = 4 * (⟪x,v⟫ * ⟪v,y⟫) := by
  rw [mixed,dy,show dx radK v x = fun w => 2 * ⟪v,x⟫ * sq w from funext (dx_rad _ _),
    D_mul (differentiable_const _) sq_diff,D_const,D_sq,real_inner_comm x v]
  ring

theorem regular_rad : Regular (radK : Kernel E) where
  left y := sq_diff.mul_const (sq y)
  right x := sq_diff.const_mul (sq x)
  cross v x := by
    rw [show dx radK v x = fun w => 2 * ⟪v,x⟫ * sq w from funext (dx_rad _ _)]
    exact sq_diff.const_mul _

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) {f g : Kernel E}

def traceK (f : Kernel E) (x y : E) := ∑ i, mixed f (b i) x y

theorem dx_basis (f : Kernel E) (v x y : E) :
    ∑ i, ⟪b i,v⟫ * dx f (b i) x y = dx f v x y := by
  have h := congrArg (fun z => dx f z x y) (b.sum_repr v)
  simpa [dx,D,map_sum,OrthonormalBasis.repr_apply_apply] using h

theorem dy_basis (f : Kernel E) (v x y : E) :
    ∑ i, ⟪b i,v⟫ * dy f (b i) x y = dy f v x y := by
  have h := congrArg (fun z => dy f z x y) (b.sum_repr v)
  simpa [dy,D,map_sum,OrthonormalBasis.repr_apply_apply] using h

theorem sq_basis (i : Fin n) : sq (b i) = 1 := by
  rw [sq_eq, b.orthonormal.norm_eq_one, one_pow]

theorem trace_unit (x y : E) : traceK b unitK x y = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mixed,dy,show dx unitK (b i) x = fun _ => 0 from funext (dx_unit _ _)]
  exact D_const _ _ _

theorem trace_dot (x y : E) : traceK b dotK x y = (n:ℝ) := by
  simp [traceK,mixed_dot,sq_basis]

theorem trace_lin (hf : Regular f) (hg : Regular g) (c d : ℝ) (x y : E) :
    traceK b (lin c d f g) x y = c * traceK b f x y + d * traceK b g x y := by
  simp only [traceK,mixed_lin hf hg,Finset.sum_add_distrib,Finset.mul_sum]

theorem trace_dot_mul (hf : Regular f) (x y : E) :
    traceK b (dotK * f) x y = ⟪x,y⟫ * traceK b f x y + dx f x x y +
      ((n:ℝ) * f x y + dy f y x y) := by
  have he (i : Fin n) : mixed (dotK*f) (b i) x y = ⟪x,y⟫ * mixed f (b i) x y +
      ⟪b i,x⟫ * dx f (b i) x y + (f x y + ⟪b i,y⟫ * dy f (b i) x y) := by
    rw [mixed_mul regular_dot hf,dx_dot,dy_dot,mixed_dot,sq_basis,real_inner_comm x (b i),dotK]
    ring
  simp only [traceK,he,Finset.sum_add_distrib,← Finset.mul_sum,dx_basis,dy_basis,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem trace_rad_mul (hf : Regular f) (x y : E) :
    traceK b (radK * f) x y = sq x * sq y * traceK b f x y + 2*sq x * dx f y x y +
      (4 * f x y * ⟪x,y⟫ + 2*sq y * dy f x x y) := by
  have he (i : Fin n) : mixed (radK*f) (b i) x y = sq x * sq y * mixed f (b i) x y +
      2*sq x * (⟪b i,y⟫ * dx f (b i) x y) +
      (4 * f x y * (⟪x,b i⟫ * ⟪b i,y⟫) + 2 * sq y * (⟪b i,x⟫ * dy f (b i) x y)) := by
    rw [mixed_mul regular_rad hf,dx_rad,dy_rad,mixed_rad,radK]
    ring
  simp only [traceK,he,Finset.sum_add_distrib,← Finset.mul_sum,dx_basis,dy_basis,
    OrthonormalBasis.sum_inner_mul_inner]

end SpherePacking7.Harmonic
