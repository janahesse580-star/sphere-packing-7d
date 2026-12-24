module

public import SpherePacking7.CellShape
public import SpherePacking7.Constants
public import Mathlib.Tactic.FieldSimp

/-! Finite neighbour windows, separation inequalities and normalized directions. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

variable {X : Set Space} {x y z : Space} {a b : ℝ}

def near (hX : IsPacking X) (x : Space) (b : ℝ) : Finset Space :=
  (hX.finite_ball x b).toFinset.erase x

def nb (hX : IsPacking X) (x : Space) : Finset Space := near hX x E₄

theorem mem_near (hX : IsPacking X) :
    y ∈ near hX x b ↔ y ∈ X ∧ x ≠ y ∧ dist x y < b := by
  simp only [near,Finset.mem_erase,Set.Finite.mem_toFinset,mem_inter_iff,mem_ball,
    dist_comm y x, ne_comm (a:=y) (b:=x), and_left_comm]

theorem mem_nb (hX : IsPacking X) :
    y ∈ nb hX x ↔ y ∈ X ∧ x ≠ y ∧ dist x y < E₄ := mem_near hX

theorem near_mono (hX : IsPacking X) (x : Space) (h : a ≤ b) : near hX x a ⊆ near hX x b := by
  intro y hy
  obtain ⟨h1,h2,h3⟩ := (mem_near hX).mp hy
  exact (mem_near hX).mpr ⟨h1,h2,h3.trans_le h⟩

theorem near_dist (hX : IsPacking X) (hx : x ∈ X) (hy : y ∈ near hX x b) :
    2 ≤ dist x y ∧ dist x y < b := by
  obtain ⟨h1,h2,h3⟩ := (mem_near hX).mp hy
  exact ⟨hX hx h1 h2,h3⟩

theorem near_translate (hX : IsPacking X) (hc : Cubic a X) (hy : y ∈ near hX x b)
    (g : periods a) : g +ᵥ y ∈ near hX (g +ᵥ x) b := by
  obtain ⟨h1,h2,h3⟩ := (mem_near hX).mp hy
  refine (mem_near hX).mpr ⟨hc.of_same (periods.same g y) h1,fun h => h2 (add_left_cancel h),?_⟩
  change dist (g.val + x) (g.val + y) < b
  rwa [dist_add_left]

def direction (x y : Space) := (dist x y)⁻¹ • (y-x)

theorem norm_direction (hxy : x ≠ y) : ‖direction x y‖ = 1 := by
  rw [direction, norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm, dist_comm y x, inv_mul_cancel₀ (dist_ne_zero.mpr hxy)]

theorem direction_mul (x y : Space) : dist x y • direction x y = y-x := by
  by_cases h : x = y
  · simp [h]
  rw [direction,smul_smul,mul_inv_cancel₀ (dist_ne_zero.mpr h),one_smul]

def cosine (x y z : Space) : ℝ := ⟪direction x y,direction x z⟫

theorem cosine_swap (x y z : Space) : cosine x z y = cosine x y z := real_inner_comm _ _

theorem cosine_abs (hy : x ≠ y) (hz : x ≠ z) : |cosine x y z| ≤ 1 := by
  have h := abs_real_inner_le_norm (direction x y) (direction x z)
  rwa [norm_direction hy,norm_direction hz,one_mul] at h

theorem cosine_rule (x y z : Space) :
    dist y z ^ 2 = dist x y ^ 2 + dist x z ^ 2 - 2 * dist x y * dist x z * cosine x y z := by
  have he : ⟪y-x,z-x⟫ = dist x y * dist x z * cosine x y z := by
    calc
      _ = ⟪dist x y • direction x y,dist x z • direction x z⟫ := by
        rw [direction_mul,direction_mul]
      _ = _ := by rw [real_inner_smul_left,real_inner_smul_right, cosine,mul_assoc]
  have ht := norm_sub_sq_real (y-x) (z-x)
  rw [sub_sub_sub_cancel_right,he,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
    dist_comm y x, dist_comm z x] at ht
  linarith

def angleBound (d e w : ℝ) := (d^2 + e^2 - w)/(2*d*e)

theorem angleBound_swap (d e w : ℝ) : angleBound d e w = angleBound e d w := by
  unfold angleBound; ring

theorem cosine_bound (hy : x ≠ y) (hz : x ≠ z) {w : ℝ} (hw : w ≤ dist y z^2) :
    cosine x y z ≤ angleBound (dist x y) (dist x z) w := by
  have hd := dist_pos.mpr hy
  have he := dist_pos.mpr hz
  rw [angleBound, le_div_iff₀ (by positivity)]
  linarith [cosine_rule x y z]

theorem angleBound_mono_left {d d' e w : ℝ} (hd : 2 ≤ d) (he : 2 ≤ e) (hw : 4 ≤ w)
    (he' : e ≤ E₄) (hdd : d ≤ d') : angleBound d e w ≤ angleBound d' e w := by
  have h0 : 0 < d := by linarith
  have h1 : 0 < e := by linarith
  have h2 : 0 < d' := h0.trans_le hdd
  have hm : 0 ≤ d*d' - e^2 + w := by
    nlinarith [cut_order.2.2.2.2]
  rw [angleBound, angleBound, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * e) (sub_nonneg.mpr hdd)) hm]

theorem angleBound_cap {d e r : ℝ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (hdr : d ≤ r) (her : e ≤ r) (hr : r ≤ E₄) : angleBound d e 4 ≤ 1 - 2/r^2 := by
  calc
    _ ≤ angleBound r e 4 := angleBound_mono_left hd he le_rfl (her.trans hr) hdr
    _ = angleBound e r 4 := angleBound_swap _ _ _
    _ ≤ angleBound r r 4 := angleBound_mono_left he (hd.trans hdr) le_rfl hr her
    _ = _ := by
      have hrp : 0 < r := by linarith
      unfold angleBound
      field_simp
      ring

theorem angleBound_linear {d e : ℝ} (hd : 2 ≤ d) (he : 2 ≤ e) :
    angleBound d e 4 ≤ (d + e - 2)/4 := by
  have h0 : 0 < d := by linarith
  have h1 : 0 < e := by linarith
  rw [angleBound,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he))
    (show 0 ≤ d+e+2 by linarith)]

theorem near_cosine (hX : IsPacking X) (hx : x ∈ X) (hy : y ∈ near hX x b)
    (hz : z ∈ near hX x b) (hne : y ≠ z) (hb : b ≤ E₄) : cosine x y z ≤ 1 - 2/b^2 := by
  obtain ⟨hdy,hay⟩ := near_dist hX hx hy
  obtain ⟨hdz,haz⟩ := near_dist hX hx hz
  obtain ⟨h1,h2,_⟩ := (mem_near hX).mp hy
  obtain ⟨h3,h4,_⟩ := (mem_near hX).mp hz
  exact (cosine_bound h2 h4 (show 4 ≤ dist y z ^ 2 by nlinarith [hX h1 h3 hne])).trans
    (angleBound_cap hdy hdz hay.le haz.le hb)

end SpherePacking7
