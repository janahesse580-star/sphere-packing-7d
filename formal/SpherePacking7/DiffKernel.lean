module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring

/-! Elementary differential identities for bivariate kernels. Both arguments are independent even at a repeated point. -/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped Classical RealInnerProductSpace ContDiff

namespace SpherePacking7.Harmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Kernel (E : Type) := E → E → ℝ

def D (f : E → ℝ) (v x : E) := fderiv ℝ f x v

def dx (f : Kernel E) (v x y : E) := D (fun z => f z y) v x
def dy (f : Kernel E) (v x y : E) := D (f x) v y
def mixed (f : Kernel E) (v x y : E) := dy (dx f v) v x y

structure Regular (f : Kernel E) : Prop where
  left : ∀ y, Differentiable ℝ fun x => f x y
  right : ∀ x, Differentiable ℝ (f x)
  cross : ∀ v x, Differentiable ℝ (dx f v x)

variable {f g : Kernel E} {p q : E → ℝ} {ι : Type}

theorem smooth_D (hp : ContDiff ℝ ∞ p) (v : E) : ContDiff ℝ ∞ (D p v) :=
  (hp.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem D_const (a : ℝ) (v x : E) : D (fun _ => a) v x = 0 := by
  simp [D]

theorem D_mul (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (v x : E) :
    D (fun z => p z * q z) v x = p x * D q v x + q x * D p v x := by
  rw [D, fderiv_fun_mul (hp x) (hq x)]
  rfl

theorem D_add (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (v x : E) :
    D (fun z => p z + q z) v x = D p v x + D q v x := by
  rw [D, fderiv_fun_add (hp x) (hq x)]
  rfl

theorem D_lin (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) (c d : ℝ) (v x : E) :
    D (fun z => c * p z + d * q z) v x = c * D p v x + d * D q v x := by
  rw [D_add (hp.const_mul c) (hq.const_mul d),
    D_mul (differentiable_const c) hp, D_mul (differentiable_const d) hq, D_const, D_const]
  ring

theorem D_sum (s : Finset ι) {a : ι → E → ℝ} (ha : ∀ i ∈ s, Differentiable ℝ (a i)) (v x : E) :
    D (fun z => ∑ i ∈ s, a i z) v x = ∑ i ∈ s, D (a i) v x := by
  rw [D, fderiv_fun_sum (fun i hi => ha i hi x)]
  simp [D]

theorem D_inner₁ (w v x : E) : D (fun z => ⟪z,w⟫) v x = ⟪v,w⟫ := by
  rw [D, fderiv_inner_apply ℝ (f := fun z => z) (g := fun _ => w)
    (differentiableAt_id) (differentiableAt_const _)]
  simp

theorem D_inner₂ (w v x : E) : D (fun z => ⟪w,z⟫) v x = ⟪w,v⟫ := by
  rw [D, fderiv_inner_apply ℝ (f := fun _ => w) (g := fun z => z)
    (differentiableAt_const _) differentiableAt_id]
  simp

def sq (x : E) := ⟪x,x⟫

theorem sq_eq (x : E) : sq x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem sq_smooth : ContDiff ℝ ∞ (sq : E → ℝ) := contDiff_id.inner ℝ contDiff_id

theorem D_sq (v x : E) : D sq v x = 2 * ⟪v,x⟫ := by
  unfold sq
  rw [D, fderiv_inner_apply ℝ (f := fun z => z) (g := fun z => z)
    differentiableAt_id differentiableAt_id]
  simp [real_inner_comm x v,two_mul]

def lin (c d : ℝ) (f g : Kernel E) : Kernel E := fun x y => c * f x y + d * g x y

theorem dx_lin (hf : Regular f) (hg : Regular g) (c d : ℝ) (v x y : E) :
    dx (lin c d f g) v x y = c * dx f v x y + d * dx g v x y :=
  D_lin (hf.left y) (hg.left y) c d v x

theorem dy_lin (hf : Regular f) (hg : Regular g) (c d : ℝ) (v x y : E) :
    dy (lin c d f g) v x y = c * dy f v x y + d * dy g v x y :=
  D_lin (hf.right x) (hg.right x) c d v y

theorem mixed_lin (hf : Regular f) (hg : Regular g) (c d : ℝ) (v x y : E) :
    mixed (lin c d f g) v x y = c * mixed f v x y + d * mixed g v x y := by
  have he : dx (lin c d f g) v x = fun z => c * dx f v x z + d * dx g v x z :=
    funext (dx_lin hf hg c d v x)
  rw [mixed,dy,he]
  exact D_lin (hf.cross v x) (hg.cross v x) c d v y

theorem Regular.lin (hf : Regular f) (hg : Regular g) (c d : ℝ) : Regular (lin c d f g) where
  left y := ((differentiable_const c).mul (hf.left y)).add ((differentiable_const d).mul (hg.left y))
  right x := ((differentiable_const c).mul (hf.right x)).add ((differentiable_const d).mul (hg.right x))
  cross v x := by
    rw [show dx (Harmonic.lin c d f g) v x = _ from funext (dx_lin hf hg c d v x)]
    exact ((differentiable_const c).mul (hf.cross v x)).add ((differentiable_const d).mul (hg.cross v x))

theorem dx_mul (hf : Regular f) (hg : Regular g) (v x y : E) :
    dx (f*g) v x y = f x y * dx g v x y + g x y * dx f v x y :=
  D_mul (hf.left y) (hg.left y) v x

theorem dy_mul (hf : Regular f) (hg : Regular g) (v x y : E) :
    dy (f*g) v x y = f x y * dy g v x y + g x y * dy f v x y :=
  D_mul (hf.right x) (hg.right x) v y

theorem mixed_mul (hf : Regular f) (hg : Regular g) (v x y : E) :
    mixed (f*g) v x y = (f x y * mixed g v x y + dx g v x y * dy f v x y) +
      (g x y * mixed f v x y + dx f v x y * dy g v x y) := by
  have he : dx (f*g) v x = fun z => f x z * dx g v x z + g x z * dx f v x z :=
    funext (dx_mul hf hg v x)
  rw [mixed,dy,he, D_add (p:=fun z => f x z * dx g v x z) (q:=fun z => g x z * dx f v x z)
    ((hf.right x).mul (hg.cross v x)) ((hg.right x).mul (hf.cross v x)),
    D_mul (hf.right x) (hg.cross v x),D_mul (hg.right x) (hf.cross v x)]
  rfl

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (f*g) where
  left y := (hf.left y).mul (hg.left y)
  right x := (hf.right x).mul (hg.right x)
  cross v x := by
    rw [show dx (f*g) v x = _ from funext (dx_mul hf hg v x)]
    exact ((hf.right x).mul (hg.cross v x)).add ((hg.right x).mul (hf.cross v x))

end SpherePacking7.Harmonic
