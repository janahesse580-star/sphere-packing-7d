module

public import SpherePacking7.Zonal

/-! A finite sum of squares for every normalized homogeneous Gegenbauer kernel. Raise the degree by subtracting a multiple of each directional derivative from coordinate multiplication. -/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped Classical RealInnerProductSpace ContDiff

namespace SpherePacking7.Harmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

inductive Gram (f : Kernel E) : Prop where
  | ofFeatures {ι : Type} [Fintype ι] (φ : ι → E → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (φ i))
      (he : ∀ x y, f x y = ∑ i, φ i x * φ i y) : Gram f

variable {ι : Type} [Fintype ι] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    {f g : Kernel E} {φ : ι → E → ℝ}

theorem unit_gram : Gram (unitK : Kernel E) := by
  refine .ofFeatures (fun (_ : Unit) (_ : E) => (1:ℝ)) (fun _ => contDiff_const) ?_
  intro x y
  simp [unitK]

theorem dot_gram (b : OrthonormalBasis (Fin n) ℝ E) : Gram (dotK : Kernel E) := by
  refine .ofFeatures (fun i (x : E) => ⟪b i,x⟫) (fun i => contDiff_const.inner ℝ contDiff_id) ?_
  intro x y
  rw [dotK,← b.sum_inner_mul_inner x y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) x]

theorem Gram.scale (hf : Gram f) {r : ℝ} (hr : 0 ≤ r) :
    Gram (fun x y => r * f x y) := by
  obtain ⟨φ,hs,he⟩ := hf
  refine .ofFeatures (fun i x => Real.sqrt r * φ i x) (fun i => contDiff_const.mul (hs i)) ?_
  intro x y
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm (Real.sqrt r),← pow_two,Real.sq_sqrt hr]

theorem dx_features (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (he : ∀ x y, f x y = ∑ i, φ i x * φ i y)
    (v x y : E) : dx f v x y = ∑ i, D (φ i) v x * φ i y := by
  have hd (i : ι) : Differentiable ℝ (φ i) := (hs i).differentiable (by simp)
  rw [dx,show (fun z => f z y) = _ from funext (fun z => he z y),
    D_sum (a := fun i z => φ i z * φ i y) _ (fun i _ => (hd i).mul_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul (hd i) (differentiable_const (φ i y)),D_const]
  ring

theorem dy_features (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (he : ∀ x y, f x y = ∑ i, φ i x * φ i y)
    (v x y : E) : dy f v x y = ∑ i, φ i x * D (φ i) v y := by
  have hd (i : ι) : Differentiable ℝ (φ i) := (hs i).differentiable (by simp)
  rw [dy,show f x = _ from funext (he x),
    D_sum (a := fun i z => φ i x * φ i z) _ (fun i _ => (hd i).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul (differentiable_const (φ i x)) (hd i),D_const]
  ring

theorem mixed_features (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (he : ∀ x y, f x y = ∑ i, φ i x * φ i y)
    (v x y : E) : mixed f v x y = ∑ i, D (φ i) v x * D (φ i) v y := by
  have hd (i : ι) : Differentiable ℝ (φ i) := (hs i).differentiable (by simp)
  rw [mixed,dy,show dx f v x = _ from funext (dx_features hs he v x),
    D_sum (a := fun i z => D (φ i) v x * φ i z) _ (fun i _ => (hd i).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_mul (differentiable_const _) (hd i),D_const]
  ring

def raised (r : ℝ) (φ : ι → E → ℝ) (v : E) (i : ι) (x : E) :=
  ⟪v,x⟫ * φ i x - r * sq x * D (φ i) v x

omit [Fintype ι] in
theorem raised_smooth (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (r : ℝ) (v : E) (i : ι) :
    ContDiff ℝ ∞ (raised r φ v i) :=
  ((contDiff_const.inner ℝ contDiff_id).mul (hs i)).sub
    ((contDiff_const.mul sq_smooth).mul (smooth_D (hs i) v))

theorem raised_sum (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (he : ∀ x y, f x y = ∑ i, φ i x * φ i y)
    (r : ℝ) (v x y : E) :
    ∑ i, raised r φ v i x * raised r φ v i y =
      ⟪x,v⟫ * ⟪v,y⟫ * f x y - r*sq x * (⟪v,y⟫ * dx f v x y) -
      r*sq y * (⟪v,x⟫ * dy f v x y) + r^2*(sq x*sq y) * mixed f v x y := by
  rw [dx_features hs he,dy_features hs he,mixed_features hs he,he]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm v x]
  unfold raised
  ring

theorem Gram.raise (hf : Gram f) (b : OrthonormalBasis (Fin n) ℝ E) (r : ℝ) :
    Gram (fun x y => ⟪x,y⟫ * f x y - r*sq x * dx f y x y -
      r*sq y * dy f x x y + r^2*(sq x*sq y)*traceK b f x y) := by
  obtain @⟨ι,inst,φ,hs,he⟩ := hf
  refine .ofFeatures (fun p : Fin n × ι => raised r φ (b p.1) p.2)
    (fun _ => raised_smooth hs _ _ _) ?_
  intro x y
  rw [Fintype.sum_prod_type]
  simp only [raised_sum hs he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, OrthonormalBasis.sum_inner_mul_inner, dx_basis, dy_basis, traceK]

set_option maxHeartbeats 700000 in
theorem Gram.next (hf : Gram f) (b : OrthonormalBasis (Fin n) ℝ E) {j : ℝ}
    (hi : Identities b j f g) (hn : 3 ≤ n) (hj : 0 ≤ j) :
    Gram (nextK n j f g) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)+j-2 := by linarith
  have hq : 0 < (n:ℝ)+2*j-2 := by linarith
  have hc : 0 ≤ c n j := (div_pos hq hp).le
  have h := (hf.raise b (1/((n:ℝ)+2*j-2))).scale hc
  convert h using 1
  funext x y
  rw [hi.l,hi.r,hi.tr]
  simp only [nextK,lin,Pi.mul_apply,dotK,radK,c,d]
  field_simp
  ring

theorem Z_gram (b : OrthonormalBasis (Fin n) ℝ E) (hn : 3 ≤ n) (j : ℕ) :
    Gram (Z n j : Kernel E) := by
  induction j with
  | zero => exact unit_gram
  | succ j ih =>
    cases j with
    | zero => exact dot_gram b
    | succ j =>
      have hi := identities b hn (j+1)
      rw [Nat.succ_sub_one,Nat.cast_succ] at hi
      rw [Z_step]
      exact ih.next b hi hn (by positivity)

end SpherePacking7.Harmonic
