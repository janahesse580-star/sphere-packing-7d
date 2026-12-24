module

public import SpherePacking7.CoarseIntegral

/-! Weighted variance on four points and affine distance differences on a triple cap. All identities hold without affine independence. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def region (x i j k : Space) := cap x i ∩ (cap x j ∩ cap x k)

theorem region_measurable (x i j k : Space) : MeasurableSet (region x i j k) :=
  (measurable_cap x i).inter ((measurable_cap x j).inter (measurable_cap x k))

def center (A B C : ℝ) (x i j k : Space) :=
  (1-A-B-C) • x + A • i + B • j + C • k

def moment (A B C : ℝ) (x i j k : Space) :=
  (1-A-B-C) * (A * dist x i^2 + B * dist x j^2 + C * dist x k^2) +
    A*B*dist i j^2 + A*C*dist i k^2 + B*C*dist j k^2

def gap (A : ℝ) (x i z : Space) := A * (dist z x^2 - dist z i^2)

theorem variance (A B C : ℝ) (x i j k z : Space) :
    dist z (center A B C x i j k)^2 + gap A x i z + gap B x j z + gap C x k z +
      moment A B C x i j k = dist z x^2 := by
  simp only [center,gap,moment,dist_eq_norm,← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_comm]
  ring

theorem gap_slack (A : ℝ) (p x i z : Space) :
    slack p ((2*A) • (i-x)) (gap A x i p) z = gap A x i z := by
  simp only [slack,gap,real_inner_smul_right,inner_sub_left,inner_sub_right,
    dist_eq_norm,norm_sub_sq_real,real_inner_comm]
  ring

theorem gap_nonneg {x i z : Space} {A : ℝ} (hA : 0 ≤ A) (h : z ∈ cap x i) :
    0 ≤ gap A x i z :=
  mul_nonneg hA (sub_nonneg.mpr ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr h.2))

theorem ball_limit {x i z : Space} (h : z ∈ cap x i) : dist z x^2 < Q := by
  rw [← R_sq]
  exact (sq_lt_sq₀ dist_nonneg R_pos.le).mpr h.1

theorem moment_lt {x i j k z : Space} {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : z ∈ region x i j k) : moment A B C x i j k < Q := by
  linarith [variance A B C x i j k z,ball_limit h.1,
    sq_nonneg (dist z (center A B C x i j k)),gap_nonneg hA h.1,gap_nonneg hB h.2.1,
    gap_nonneg hC h.2.2]

theorem weighted_volume {x i j k : Space} {A B C M : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hm : 0 ≤ M)
    (hd : 0 < gram₃ (i-x) (j-x) (k-x)) (hv : Q - moment A B C x i j k ≤ M) :
    (2*A * (2*B) * (2*C)) * √(gram₃ (i-x) (j-x) (k-x)) * cap₃ x i j k ≤
      π^2/120 * M^5 := by
  let p := center A B C x i j k
  have he := gram₃_scale (i-x) (j-x) (k-x) (2*A) (2*B) (2*C)
  have hg : 0 < gram₃ ((2*A) • (i-x)) ((2*B) • (j-x)) ((2*C) • (k-x)) :=
    he.symm ▸ (by positivity : 0 < (2*A * (2*B) * (2*C))^2 * gram₃ (i-x) (j-x) (k-x))
  have h := slack7 (p:=p) (region_measurable x i j k) hg hm
    (gap A x i p) (gap B x j p) (gap C x k p)
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at h
  apply h
  intro z hz
  simp only [gap_slack]
  refine ⟨gap_nonneg hA.le hz.1,gap_nonneg hB.le hz.2.1,gap_nonneg hC.le hz.2.2,?_⟩
  unfold p
  linarith [variance A B C x i j k z,ball_limit hz.1]

structure Separated (x i j k : Space) : Prop where
  xi : 2 ≤ dist x i
  xj : 2 ≤ dist x j
  xk : 2 ≤ dist x k
  ij : 2 ≤ dist i j
  ik : 2 ≤ dist i k
  jk : 2 ≤ dist j k

theorem separated {X : Set Space} (hX : IsPacking X) {x i j k : Space} (hx : x ∈ X)
    (hi : i ∈ nb hX x) (hj : j ∈ nb hX x) (hk : k ∈ nb hX x)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Separated x i j k := by
  obtain ⟨iX,xi,_⟩ := (mem_nb hX).mp hi
  obtain ⟨jX,xj,_⟩ := (mem_nb hX).mp hj
  obtain ⟨kX,xk,_⟩ := (mem_nb hX).mp hk
  exact ⟨hX hx iX xi,hX hx jX xj,hX hx kX xk,hX iX jX hij,hX iX kX hik,hX jX kX hjk⟩

end SpherePacking7.Triple
