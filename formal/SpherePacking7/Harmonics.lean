module

public import SpherePacking7.GramLift
public import SpherePacking7.Neighbors
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Positivity with arbitrary real weights, and the projected kernels used by the anchored sums. -/

@[expose] public noncomputable section

open Set Metric Filter Topology
open scoped Classical RealInnerProductSpace ContDiff

namespace SpherePacking7.Harmonic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {α : Type} {s : Finset α} {v : α → E}

def Factors (s : Finset α) (K : α → α → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → α → ℝ),
    ∀ i ∈ s, ∀ j ∈ s, K i j = ∑ l, p l i * p l j

theorem Gram.factors {f : Kernel E} (hf : Gram f) {K : α → α → ℝ} (v : α → E)
    (he : ∀ i ∈ s, ∀ j ∈ s, K i j = f (v i) (v j)) : Factors s K := by
  obtain @⟨ι,inst,φ,_,eq⟩ := hf
  exact ⟨ι,inst,fun k i => φ k (v i),fun i hi j hj => (he i hi j hj).trans (eq _ _)⟩

theorem Factors.nonneg {K : α → α → ℝ} (h : Factors s K) (a : α → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * K i j := by
  obtain ⟨ι,inst,p,hp⟩ := h
  have he : (∑ i ∈ s, ∑ j ∈ s, a i * a j * K i j) =
      ∑ k : ι, (∑ i ∈ s, a i * p k i)^2 := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hp i hi j hj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Factors.sum_nonneg {K : α → α → ℝ} (h : Factors s K) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, K i j := by
  simpa using h.nonneg (fun _ => 1)

theorem Gram.nonneg {f : Kernel E} (hf : Gram f) (s : Finset α) (v : α → E) (a : α → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * f (v i) (v j) :=
  (hf.factors (s:=s) (K:=fun i j => f (v i) (v j)) v (fun _ _ _ _ => rfl)).nonneg a

theorem Z_gram_of_rank [FiniteDimensional ℝ E] {n : ℕ} (hn : 3 ≤ n)
    (he : Module.finrank ℝ E = n) (j : ℕ) : Gram (Z n j : Kernel E) :=
  Z_gram ((stdOrthonormalBasis ℝ E).reindex (finCongr he)) hn j

theorem Z_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n j : ℕ) :
    Z n j x y = P n j ⟪x,y⟫ := by simp only [Z,P,sq_eq,hx,hy,one_pow,one_mul]

theorem P_factors {v : α → Space} (hv : ∀ i ∈ s, ‖v i‖ = 1) (j : ℕ) :
    Factors s (fun i k => P 7 j ⟪v i,v k⟫) :=
  (Z_gram_of_rank (show 3 ≤ 7 by decide) (show Module.finrank ℝ Space = 7 from
    finrank_euclideanSpace_fin) j).factors v fun i hi k hk =>
      (Z_unit (hv i hi) (hv k hk) 7 j).symm

theorem diagonal {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (t : ℝ) : gegen n t (t*t) j = t^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [gegen]
  | one => simp [gegen]
  | more j h₀ h₁ =>
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ)+((j:ℝ)+1)-2 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [gegen,h₁,h₀,pow_succ,pow_succ,c,d]
    field_simp
    ring

theorem P_one {n : ℕ} (hn : 3 ≤ n) (j : ℕ) : P n j 1 = 1 := by
  simpa [P] using diagonal hn j 1

def W (j : ℕ) (a b t : ℝ) : ℝ := gegen 6 (t-a*b) ((1-a^2)*(1-b^2)) j

theorem W_diag (j : ℕ) (u : ℝ) : W j u u 1 = (1-u^2)^j := by
  unfold W
  rw [← pow_two u]
  exact diagonal (by decide) _ _

theorem W_swap (j : ℕ) (a b t : ℝ) : W j a b t = W j b a t := by
  rw [W,W,mul_comm a b,mul_comm (1-a^2)]

open Submodule
open scoped InnerProductSpace

abbrev Plane (u : Space) := (ℝ ∙ u)ᗮ

variable {u : Space}

theorem plane_rank (hu : ‖u‖ = 1) : Module.finrank ℝ (Plane u) = 6 := by
  have hu' : u ≠ 0 := fun h => by simp [h] at hu
  let _ : Fact (Module.finrank ℝ Space = 6+1) := ⟨finrank_euclideanSpace_fin⟩
  exact Submodule.finrank_orthogonal_span_singleton hu'

def projected (hu : ‖u‖ = 1) (x : Space) : Plane u :=
  ⟨x - ⟪u,x⟫ • u,by
    rw [mem_orthogonal_singleton_iff_inner_right,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring⟩

theorem proj_dot (hu : ‖u‖ = 1) (x y : Space) :
    ⟪projected hu x, projected hu y⟫ = ⟪x,y⟫ - ⟪u,x⟫ * ⟪u,y⟫ := by
  rw [Submodule.coe_inner]
  change ⟪x - ⟪u,x⟫ • u,y - ⟪u,y⟫ • u⟫ = _
  rw [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,real_inner_comm u x]
  ring

theorem proj_sq (hu : ‖u‖ = 1) {x : Space} (hx : ‖x‖ = 1) :
    sq (projected hu x) = 1 - ⟪u,x⟫^2 := by
  rw [sq,proj_dot,real_inner_self_eq_norm_sq,hx,one_pow,pow_two]

theorem W_eq_Z (hu : ‖u‖ = 1) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (j : ℕ) :
    W j ⟪u,x⟫ ⟪u,y⟫ ⟪x,y⟫ = Z 6 j (projected hu x) (projected hu y) := by
  rw [Z,proj_dot,proj_sq hu hx,proj_sq hu hy]
  rfl

theorem W_factors (hu : ‖u‖ = 1) {v : α → Space} (hv : ∀ i ∈ s, ‖v i‖ = 1) (j : ℕ) :
    Factors s (fun i k => W j ⟪u,v i⟫ ⟪u,v k⟫ ⟪v i,v k⟫) :=
  (Z_gram_of_rank (by decide : 3 ≤ 6) (plane_rank hu) j).factors (fun i => projected hu (v i))
    fun i hi k hk => W_eq_Z hu (hv i hi) (hv k hk) j

end SpherePacking7.Harmonic
