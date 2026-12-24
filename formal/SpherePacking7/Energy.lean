module

public import SpherePacking7.Harmonics
public import SpherePacking7.Blocks

/-! Weighted Schur products and the one extra coordinate in the degree-zero block. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

variable {n : ℕ} {A : ZMat n} {α : Type} {s : Finset α}

def bil (A : ZMat n) (v w : Vec n) := form A v w / scale
def linear (A : ZMat (n+1)) (v : Vec n) := row A v / scale
def corner (A : ZMat (n+1)) := (A 0 0:ℝ) / scale

theorem bil_symm (h : PD A) (v w : Vec n) : bil A v w = bil A w v := by
  unfold bil form
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.symm j i,mul_comm (v j)]

theorem bil_left (A : ZMat n) (s : Finset α) (v : α → Vec n) (w : Vec n) :
    bil A (∑ i ∈ s, v i) w = ∑ i ∈ s, bil A (v i) w := by
  unfold bil form
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm (s:=s) (t:=Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem bil_right (h : PD A) (v : Vec n) (s : Finset α) (w : α → Vec n) :
    bil A v (∑ i ∈ s, w i) = ∑ i ∈ s, bil A v (w i) := by
  rw [bil_symm h,bil_left]
  exact Finset.sum_congr rfl fun _ _ => bil_symm h _ _

theorem bil_smul (A : ZMat n) (c d : ℝ) (v w : Vec n) :
    bil A (c • v) (d • w) = c*d * bil A v w := by
  unfold bil form
  rw [← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum,Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bil_sum (h : PD A) (s : Finset α) (v : α → Vec n) :
    bil A (∑ i ∈ s, v i) (∑ i ∈ s, v i) =
    ∑ i ∈ s, ∑ j ∈ s, bil A (v i) (v j) := by
  rw [bil_left]
  exact Finset.sum_congr rfl fun _ _ => bil_right h _ _ _

theorem linear_sum (D : ZMat (n+1)) (s : Finset α) (v : α → Vec n) :
    linear D (∑ i ∈ s, v i) = ∑ i ∈ s, linear D (v i) := by
  unfold linear row
  rw [← Finset.sum_div]
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem bil_product (h : PD A) {K : α → α → ℝ} (hK : Factors s K) (v : α → Vec n) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, K i j * bil A (v i) (v j) := by
  obtain ⟨ι,inst,p,hp⟩ := hK
  have he : (∑ i ∈ s, ∑ j ∈ s, K i j * bil A (v i) (v j)) =
      ∑ k : ι, bil A (∑ i ∈ s, p k i • v i) (∑ i ∈ s, p k i • v i) := by
    simp_rw [fun k => bil_sum h s (fun i => p k i • v i)]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hp i hi j hj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (bil_smul _ _ _ _ _).symm
  rw [he]
  exact Finset.sum_nonneg fun _ _ => div_nonneg (h.nonneg _) scale_pos.le

theorem augmented {D : ZMat (n+1)} (hd : PD D) (s : Finset α) (v : α → Vec n) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, bil (tail D) (v i) (v j)) +
      2 * (∑ i ∈ s, linear D (v i)) + corner D := by
  let w : Vec (n+1) := Fin.cons 1 (∑ i ∈ s, v i)
  have ht : rest w = ∑ i ∈ s, v i := by ext i; simp [rest,w]
  have h : 0 ≤ form D w w / scale := div_nonneg (hd.nonneg _) scale_pos.le
  rw [split_form D (fun _ => hd.symm _ _),ht,show w 0 = 1 by simp [w]] at h
  rw [← bil_sum hd.tail,← linear_sum]
  unfold bil linear corner
  simp only [add_div, one_mul] at h
  linarith

theorem sum_degrees {ι : Type} [Fintype ι] {m : ι → ℕ}
    (o : ι) (A : (j : ι) → ZMat (m j)) (D : ZMat (m o+1))
    (hA : ∀ j, PD (A j)) (hD : PD D) (h0 : A o = tail D)
    (v : (j : ι) → α → Vec (m j))
    (K : ι → α → α → ℝ) (hK : ∀ j, Factors s (K j))
    (h1 : ∀ i ∈ s, ∀ k ∈ s, K o i k = 1) :
    0 ≤ (∑ i ∈ s, ∑ k ∈ s, ∑ j, K j i k * bil (A j) (v j i) (v j k)) +
      2 * (∑ i ∈ s, linear D (v o i)) + corner D := by
  let f (j : ι) (i k : α) := K j i k * bil (A j) (v j i) (v j k)
  have hh : ∑ i ∈ s, ∑ k ∈ s, ∑ j, f j i k = ∑ j, ∑ i ∈ s, ∑ k ∈ s, f j i k := by
    rw [Finset.sum_comm (s:=Finset.univ) (t:=s)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have ho : (∑ i ∈ s, ∑ k ∈ s, f o i k) = ∑ i ∈ s, ∑ k ∈ s, bil (tail D) (v o i) (v o k) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
    unfold f
    rw [h1 i hi k hk,one_mul,h0]
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase o, ∑ i ∈ s, ∑ k ∈ s, f j i k :=
    Finset.sum_nonneg fun j _ => bil_product (hA j) (hK j) (v j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o),ho] at hh
  change 0 ≤ (∑ i ∈ s, ∑ k ∈ s, ∑ j, f j i k) + _ + _
  rw [hh]
  linarith [augmented hD s (v o)]

end SpherePacking7.R140
