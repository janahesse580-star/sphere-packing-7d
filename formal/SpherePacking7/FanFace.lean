module

public import SpherePacking7.FanIntegral

/-! A cell and its successive faces, with exact equations for the affine span. We keep just the centers chosen along the flag, even at nonsimple faces. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


structure Cell where
  X : Set Space
  x : Space
  pack : IsPacking X
  sat : Saturated X
  mem : x ∈ X

structure Face (C : Cell) (n : ℕ) where
  e : E n →ᵃⁱ[ℝ] Space
  A : Finset Space
  center : C.x ∈ A
  sub : ∀ y ∈ A, y ∈ C.X
  count : A.card + n = 8
  locus : ∀ v, v ∈ Set.range e ↔ ∀ y ∈ A, dist v C.x = dist v y

def Cell.top (C : Cell) : Face C 7 where
  e := AffineIsometry.id
  A := {C.x}
  center := Finset.mem_singleton_self _
  sub := by simp [C.mem]
  count := by simp
  locus v := by
    constructor
    · simp
    · intro _
      exact ⟨v,rfl⟩

variable {C : Cell} {n : ℕ}

namespace Face

variable (F : Face C n)

def region := F.e ⁻¹' vor C.X C.x
def radiusSq (p : E n) := dist (F.e p) C.x ^ 2
def margin (y : Space) (p : E n) := (dist (F.e p) y ^ 2 - F.radiusSq p)/2
def raw (y : Space) := F.e.linearIsometry.toLinearMap.adjoint (y-C.x)
def normal (p : E n) (y : Space) := (F.margin y p)⁻¹ • F.raw y

theorem compact : IsCompact F.region :=
  F.e.isometry.isClosedEmbedding.isCompact_preimage (C.sat.vor_compact C.x)

theorem convex : Convex ℝ F.region := (vor_convex _ _).affine_preimage F.e.toAffineMap

theorem rcont : Continuous F.radiusSq := (F.e.continuous.dist continuous_const).pow _

theorem mcont (y : Space) : Continuous (F.margin y) :=
  (((F.e.continuous.dist continuous_const).pow _).sub F.rcont).div_const _

theorem equal (p : E n) (y : Space) (hy : y ∈ F.A) :
    dist (F.e p) C.x = dist (F.e p) y := (F.locus _).mp ⟨p,rfl⟩ y hy

theorem margin_iff (p : E n) (y : Space) :
    0 ≤ F.margin y p ↔ dist (F.e p) C.x ≤ dist (F.e p) y := by
  rw [margin,radiusSq,le_div_iff₀ (by norm_num),zero_mul,sub_nonneg,
    sq_le_sq₀ dist_nonneg dist_nonneg]

theorem margin_zero (p : E n) (y : Space) :
    F.margin y p = 0 ↔ dist (F.e p) C.x = dist (F.e p) y := by
  rw [margin,radiusSq,div_eq_zero_iff]
  simp only [show (2:ℝ) ≠ 0 by norm_num,or_false,sub_eq_zero,sq_eq_sq₀ dist_nonneg dist_nonneg]
  exact eq_comm

theorem mem_iff (p : E n) :
    p ∈ F.region ↔ ∀ y ∈ contenders C.pack C.x, 0 ≤ F.margin y p := by
  rw [region,mem_preimage,finite_halfspaces C.pack C.sat]
  simp only [mem_iInter,F.margin_iff,keep_iff]

theorem margin_nonneg {p : E n} (hp : p ∈ F.region) {y : Space} (hy : y ∈ C.X) :
    0 ≤ F.margin y p := (F.margin_iff p y).mpr (hp y hy)

theorem margin_affine (y : Space) (p z : E n) :
    F.margin y z = F.margin y p - score p (F.raw y) z := by
  have he : F.e.linearIsometry.toLinearMap (z-p) = F.e z-F.e p := F.e.map_vsub z p
  have ha : F.e z-y = (F.e z-F.e p)+(F.e p-y) := by abel
  have hb : F.e z-C.x = (F.e z-F.e p)+(F.e p-C.x) := by abel
  simp only [margin,radiusSq,dist_eq_norm,score,raw,LinearMap.adjoint_inner_right,he]
  rw [ha,hb,norm_add_sq_real,norm_add_sq_real]
  simp only [inner_sub_right]
  ring

theorem margin_factor {y : Space} {p : E n} (hy : 0 < F.margin y p) (z : E n) :
    F.margin y z = F.margin y p * (1-score p (F.normal p y) z) := by
  rw [F.margin_affine y p z,normal,score,score,real_inner_smul_right]
  field_simp

end Face
end SpherePacking7.Fan
