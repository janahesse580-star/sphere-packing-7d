module

public import SpherePacking7.FineIntegral

/-! The moving center of the radial profile on each triangle. Parallel loss and the norm bound for the zero-sum plane use separate scalars. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def normals (x i j k : Space) := direction x i + direction x j + direction x k
def loss (x i j k : Space) :=
  radialLoss (dist x i) (dist x j) (dist x k)
    (cosine x i j) (cosine x i k) (cosine x j k)
def total (x i j k y : Space) := cut x i y + cut x j y + cut x k y
def move (x i j k r : Space) (t : ℝ) := cut x r (mid x i j k) +
  (t+loss x i j k)/‖normals x i j k‖^2 * ⟪normals x i j k,direction x r⟫
def coeffA (M Y q : ℝ) := M - Y^2/q
def coeffB (Y q : ℝ) := 1 + 2*Y/q

variable {x i j k y : Space} {Y q L : ℝ}

theorem normals_sq (h : Separated x i j k) :
    ‖normals x i j k‖^2 =
      6 + 2*deviation (cosine x i j) (cosine x i k) (cosine x j k) := by
  rw [normals,unit_sum_sq h.dir.1 h.dir.2.1 h.dir.2.2]
  unfold deviation cosine
  ring

theorem normals_det (h : Separated x i j k) :
    gram₃ (normals x i j k) (direction x i) (direction x j) = det x i j k := by
  rw [normals,gram_sum,det_eq h]

theorem normals_pos (h : Separated x i j k) (hd : 0 < det x i j k) :
    0 < ‖normals x i j k‖^2 := by
  rw [← normals_det h] at hd
  have hn := (gram₃_split hd).1
  exact pow_pos (norm_pos_iff.mpr hn) 2

theorem total_mid (h : Separated x i j k) :
    total x i j k (mid x i j k) = -loss x i j k := by
  have he : ⟪mid x i j k-x,normals x i j k⟫ = 1/2 * ‖normals x i j k‖^2 := by
    change ⟪x+(1/2:ℝ) • normals x i j k-x,normals x i j k⟫ = _
    rw [add_sub_cancel_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [normals_sq h] at he
  unfold normals at he
  rw [inner_add_right,inner_add_right] at he
  unfold total cut loss radialLoss excess shift deviation
  unfold deviation at he
  linarith

theorem total_slack (h : Separated x i j k) (y : Space) :
    slack (mid x i j k) (normals x i j k) (-loss x i j k) y = total x i j k y := by
  rw [← total_mid h]
  unfold slack normals total
  rw [inner_add_right,inner_add_right]
  simp only [cut,inner_sub_left]
  ring

theorem total_inner (h : Separated x i j k) (y : Space) :
    ⟪y-mid x i j k,normals x i j k⟫ = total x i j k y + loss x i j k := by
  have he := total_slack h y
  unfold slack at he
  linarith

theorem move_cont (x i j k r : Space) : Continuous (move x i j k r) := by
  unfold move
  fun_prop

theorem move_sum (h : Separated x i j k) (hs : 0 < ‖normals x i j k‖^2) (t : ℝ) :
    move x i j k i t + move x i j k j t + move x i j k k t = t := by
  have he := total_mid h
  unfold total at he
  have hn : ⟪normals x i j k,direction x i⟫ + ⟪normals x i j k,direction x j⟫ +
      ⟪normals x i j k,direction x k⟫ = ‖normals x i j k‖^2 := by
    rw [← inner_add_right,← inner_add_right,← real_inner_self_eq_norm_sq]
    rfl
  have ht := div_mul_cancel₀ (t+loss x i j k) hs.ne'
  unfold move
  linear_combination he + ht + ((t+loss x i j k)/‖normals x i j k‖^2) * hn

theorem orth_cut (h : Separated x i j k) (r y : Space) :
    ⟪orth (y-mid x i j k) (normals x i j k),direction x r⟫ =
      cut x r y - move x i j k r (total x i j k y) := by
  rw [orth,total_inner h,inner_sub_left,real_inner_smul_left,move]
  simp only [cut,inner_sub_left]
  ring

theorem second_loss {T X d : ℝ} (ht : 0 ≤ T) (hy : 0 ≤ Y) (hY : Y ≤ X)
    (hd : 0 < d) (hq : d ≤ q) :
    Y^2/q + (2*Y/q)*T + (1/q)*T^2 ≤ (T+X)^2/d := by
  calc
    _ = (T+Y)^2/q := by ring
    _ ≤ _ := div_le_div₀ (sq_nonneg _) (by gcongr) hd hq

theorem lower_loss (h : Separated x i j k) (hs : 0 < ‖normals x i j k‖^2)
    (hq : ‖normals x i j k‖^2 ≤ q) (hL : width (direction x i) (direction x j) (direction x k) ≤ L)
    (hp : 0 < L) (hy : 0 ≤ Y) (hY : Y ≤ loss x i j k) (ht : 0 ≤ total x i j k y) :
    Y^2/q + (2*Y/q)*total x i j k y + (1/q)*total x i j k y^2 +
    (1/L)*norm3 (cut x i y-move x i j k i (total x i j k y))
      (cut x j y-move x i j k j (total x i j k y))
      (cut x k y-move x i j k k (total x i j k y)) ≤ dist y (mid x i j k)^2 := by
  have hv := transverse h.dir.1 h.dir.2.1 h.dir.2.2 hp hL hs (y-mid x i j k)
  change ⟪y-mid x i j k,normals x i j k⟫^2/‖normals x i j k‖^2 +
    (1/L)*norm3 ⟪orth (y-mid x i j k) (normals x i j k),direction x i⟫
      ⟪orth (y-mid x i j k) (normals x i j k),direction x j⟫
      ⟪orth (y-mid x i j k) (normals x i j k),direction x k⟫ ≤ _ at hv
  rw [total_inner h,orth_cut h,orth_cut h,orth_cut h,← dist_eq_norm] at hv
  exact (add_le_add_left (second_loss ht hy hY hs hq) _).trans hv

end SpherePacking7.Triple
