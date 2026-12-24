module

public import SpherePacking7.Averaging

/-! From a uniform estimate in translated cubes to actual covered volume in growing balls. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology

namespace SpherePacking7

variable {X : Set Space} {b M : ℝ}

theorem volume_ratio_identity {L : ℝ} (hL : 0 < L) (hb : 0 < b) (M c : ℝ)
    (hc : 0 ≤ L+c) :
    M * volume.real (ball (0 : Space) (L+c)) / b^7 * V / volume.real (ball (0 : Space) L)
      = (M*V/b^7)*(1+c/L)^7 := by
  rw [real_ball _ hc, real_ball _ hL.le]
  have hv := V_pos
  field_simp

theorem density_le_of_cube_count (hX : IsPacking X) (hb : 0 < b)
    (h : ∀ c : Space, ((inCube hX c hb.le).card : ℝ) ≤ M) :
    upperDensity X ≤ M * V / b^7 := by
  let k := M * V / b^7
  let c := 1+3*b
  have ht : Tendsto (fun L : ℝ => k*(1+c/L)^7) atTop (𝓝 k) := by
    simpa using (radius_ratio c).const_mul k
  refine density_le_of_eventual ht ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hc : 0 ≤ L+c := by dsimp [c]; positivity
  have hcount : ((centres hX (L+1)).card : ℝ) ≤
      M * volume.real (ball (0 : Space) (L+c)) / b^7 := by
    rw [le_div_iff₀ (pow_pos hb 7), show L+c = L+1+3*b by dsimp [c]; ring]
    exact count_in_large_ball_le hX hb.le (L+1) h
  calc
    fraction X L ≤ _ := div_le_div_of_nonneg_right
      ((observation_le_count hX L).trans (mul_le_mul_of_nonneg_right hcount V_pos.le))
      (real_ball_pos 0 hL).le
    _ = k * (1+c/L)^7 := volume_ratio_identity hL hb M c hc

theorem le_density_of_cube_count (hX : IsPacking X) (hb : 0 < b)
    (h : ∀ c : Space, M ≤ ((inCube hX c hb.le).card : ℝ)) :
    M * V / b^7 ≤ upperDensity X := by
  let k := M * V / b^7
  let c := -1-3*b
  have ht : Tendsto (fun L : ℝ => k*(1+c/L)^7) atTop (𝓝 k) := by
    simpa using (radius_ratio c).const_mul k
  refine le_density_of_eventual ht ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (-c)] with L hL hc'
  have hc : 0 ≤ L+c := by linarith
  have hcount : M * volume.real (ball (0 : Space) (L+c)) / b^7 ≤
      ((centres hX (L-1)).card : ℝ) := by
    rw [div_le_iff₀ (pow_pos hb 7), show L+c = L-1-3*b by dsimp [c]; ring]
    exact le_count_in_large_ball hX hb.le (L-1) h
  calc
    k * (1+c/L)^7 = _ := (volume_ratio_identity hL hb M c hc).symm
    _ ≤ fraction X L := div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hcount V_pos.le).trans (count_le_observation hX L))
      (real_ball_pos 0 hL).le

theorem density_of_cube_count (hX : IsPacking X) (hb : 0 < b) {m : ℕ}
    (h : ∀ c : Space, (inCube hX c hb.le).card = m) :
    upperDensity X = (m : ℝ) * V / b^7 :=
  le_antisymm (density_le_of_cube_count hX hb fun c => by rw [h c])
    (le_density_of_cube_count hX hb fun c => by rw [h c])

/-- A corridor of fixed width 2 has vanishing relative cost as the cube grows. -/
theorem density_le_of_padded_cubes (hX : IsPacking X) {W : ℝ}
    (h : ∀ (b : ℝ) (hb : 2 < b) (c : Space),
      ((inCube hX c (by linarith : 0 ≤ b)).card : ℝ) * V ≤ W * (b+2)^7) :
    upperDensity X ≤ W := by
  have ht : Tendsto (fun b : ℝ => W*(1+2/b)^7) atTop (𝓝 W) := by
    simpa using (radius_ratio 2).const_mul W
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with b hb
  have hb' : 0 < b := by linarith
  calc
    upperDensity X ≤ W * (b+2)^7 / V * V / b^7 := by
      apply density_le_of_cube_count hX hb'
      intro c
      exact (le_div_iff₀ V_pos).mpr (h b hb c)
    _ = W*(1+2/b)^7 := by
      have hv := V_pos
      field_simp

end SpherePacking7
