module

public import SpherePacking7.Caps
public import SpherePacking7.LocalEnergy

/-! Algebraic assembly rules. Each geometric estimate and the spectral estimate remains a separate subgoal until its own proof is supplied. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

open R140

variable {X : Set Space} {x : Space} {a : ℝ}

theorem ordered_bound {α : Type} (s : Finset α) (hs : s.card ≤ 2000) :
    trips s (fun _ _ _ => epsTail^5/2)/6 ≤ Ltail := by
  have hp : 0 < epsTail := epsTail_interval.1
  have hn : (s.card:ℝ) ≤ 2000 := by exact_mod_cast hs
  have hc : (s.card:ℝ) * (s.card-1:ℝ) * (s.card-2:ℝ) ≤ 2000*1999*1998 := by
    by_cases h : s.card < 2
    · rcases show s.card = 0 ∨ s.card = 1 by omega with h0|h1
      · norm_num [h0]
      · norm_num [h1]
    have ht : (2:ℝ) ≤ s.card := by exact_mod_cast le_of_not_gt h
    exact mul_le_mul (mul_le_mul hn (by linarith) (by linarith) (by norm_num))
      (by linarith) (by linarith) (by norm_num)
  have he := trips_mul s (fun _ _ _ => 1) (epsTail^5/2)
  simp only [mul_one,Bonferroni.triple_count] at he
  rw [he,Ltail,tail_count]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ epsTail^5 by positivity)]

theorem trip_cost_le (hX : IsPacking X) (hx : x ∈ X)
    (inner : ∀ i ∈ nb hX x, ∀ j ∈ nb hX x, ∀ k ∈ nb hX x,
      i ≠ j → i ≠ k → j ≠ k → dist x i < E₃ → dist x j < E₃ → dist x k < E₃ →
        cap₃ x i j k + cost₃ x i j k ≤ 0)
    (outer : ∀ i ∈ nb hX x, ∀ j ∈ nb hX x, ∀ k ∈ nb hX x,
      i ≠ j → i ≠ k → j ≠ k → (E₃ ≤ dist x i ∨ E₃ ≤ dist x j ∨ E₃ ≤ dist x k) →
        cap₃ x i j k ≤ epsTail^5/2) :
    trips (nb hX x) (cap₃ x)/6 + trips (nb hX x) (cost₃ x)/6 ≤ Ltail := by
  rw [← add_div,← trips_add]
  apply le_trans _ (ordered_bound _ (nb_card hX hx))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine trips_le fun i hi j hj k hk hij hik hjk => ?_
  by_cases h : E₃ ≤ dist x i ∨ E₃ ≤ dist x j ∨ E₃ ≤ dist x k
  · rw [cost₃,chargeT_outer h,add_zero]
    exact outer i hi j hj k hk hij hik hjk h
  · push Not at h
    have hp := epsTail_interval.1
    exact le_trans (inner i hi j hj k hk hij hik hjk h.1 h.2.1 h.2.2) (by positivity)

/-- The finite part of the right side of the cell inequality. -/
def localG (hX : IsPacking X) (g : ℝ → ℝ) (x : Space) :=
  ∑ i ∈ nb hX x, g (dist x i)

theorem cap_cost_le (hX : IsPacking X) (hx : x ∈ X) (g : ℝ → ℝ)
    (hD : ∀ i ∈ nb hX x, cap₁ x i + g (dist x i) + cost₁ x i ≤ 0)
    (hP : ∀ i ∈ nb hX x, ∀ j ∈ nb hX x, i ≠ j → cost₂ x i j ≤ cap₂ x i j + triH x i j)
    (hT : trips (nb hX x) (cap₃ x)/6 + trips (nb hX x) (cost₃ x)/6 ≤ Ltail) :
    volume.real (capUnion hX x) + localG hX g x ≤ theta + Ltail + Hcost hX x := by
  have hd := Finset.sum_nonpos hD
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hd
  have hp := pairs_le (s:=nb hX x) (f:=cost₂ x)
    (g:=fun i j => cap₂ x i j + triH x i j) hP
  rw [pairs_add] at hp
  have he := combined_energy hX hx
  unfold energy at he
  rw [Hcost,← pairs_offDiag _ (triH x),localG]
  linarith [cap_bonferroni hX x]

/-- Summation over representatives, with the diagonal explicitly removed
in the premise about the finite radial sum. -/
theorem period_assembly (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X)
    (hs : Saturated X) (g : ℝ → ℝ)
    (hcaps : ∀ x ∈ X, volume.real (capUnion hX x) + localG hX g x ≤ theta + Ltail + Hcost hX x)
    (hext : ∀ x ∈ X, Fext * volume.real (vor X x) ≤ volume.real (vor X x \ ball x R))
    (hspec : ((inCube hX 0 ha.le).card:ℝ)^2 / a^7 * gHatZero -
      (inCube hX 0 ha.le).card * gSelf ≤ ∑ x ∈ inCube hX 0 ha.le, localG hX g x) :
    quad (((inCube hX 0 ha.le).card : ℝ) / a^7) ≤ 1 - Fext := by
  let s := inCube hX 0 ha.le
  have hi : ∀ x ∈ s, V * R^7 - theta - Ltail + localG hX g x - Hcost hX x ≤
      (1-Fext) * volume.real (vor X x) := by
    intro x hx
    have h := ((mem_inCube hX _ _).mp hx).1
    linarith [hcaps x h, exterior_assembly hX h hs (hext x h)]
  have ht := Finset.sum_le_sum hi
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at ht
  unfold s at ht
  rw [sum_vor_volume hX ha hc hs, sum_Hcost hX ha hc] at ht
  have hu : (inCube hX 0 ha.le).card * linCoeff +
      ((inCube hX 0 ha.le).card:ℝ)^2 / a^7 * gHatZero ≤ (1-Fext) * a^7 := by
    unfold linCoeff
    linarith
  apply (mul_le_mul_iff_left₀ (pow_pos ha 7)).mp
  rw [quad]
  convert hu using 1
  field_simp

theorem saturated_density_of_quad (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X)
    (h : quad (((inCube hX 0 ha.le).card : ℝ)/a^7) ≤ 1 - Fext) :
    upperDensity X < U := by
  rw [hc.density hX ha 0,mul_div_right_comm]
  exact density_lt_of_quad h

end SpherePacking7
