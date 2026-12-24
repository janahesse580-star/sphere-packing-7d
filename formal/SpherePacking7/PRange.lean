module

public import SpherePacking7.PTransfer

/-! Closed radial windows and the opposite-edge limits for each of the five buckets. Boundary points retain their original half-open classification. -/

@[expose] public noncomputable section

namespace SpherePacking7.PCheck

open Net Packed Lens
open scoped Classical


open Control Set

theorem edge_0 : edge 0 = 2 := by norm_num [edge,edgeF]
theorem edge_1 : edge 1 = E₁ := by
  have h := Frac.real_div (401:Frac) (200:Frac)
  rw [show Frac.real 401 = 401 from Frac.real_nat 401] at h
  rw [show Frac.real 200 = 200 from Frac.real_nat 200] at h
  exact h
theorem edge_2 : edge 2 = E₂ := by
  have h := Frac.real_div (107:Frac) (50:Frac)
  rw [show Frac.real 107 = 107 from Frac.real_nat 107] at h
  rw [show Frac.real 50 = 50 from Frac.real_nat 50] at h
  exact h
theorem edge_3 : edge 3 = E₃ := by
  have h := Frac.real_div (471:Frac) (200:Frac)
  rw [show Frac.real 471 = 471 from Frac.real_nat 471] at h
  rw [show Frac.real 200 = 200 from Frac.real_nat 200] at h
  exact h
theorem edge_4 : edge 4 = E₄ := by
  have h := Frac.real_div (1273:Frac) (500:Frac)
  rw [show Frac.real 1273 = 1273 from Frac.real_nat 1273] at h
  rw [show Frac.real 500 = 500 from Frac.real_nat 500] at h
  exact h

theorem edge_lower (k : ℕ) (hk : k ≤ 4) : 2 ≤ edge k := by
  interval_cases k <;> norm_num [edge_0,edge_1,edge_2,edge_3,edge_4,E₁,E₂,E₃,E₄]

theorem radial_lo (s : Shell) : edge s.val = R140.lo s := by
  fin_cases s
  · exact edge_0
  · exact edge_1
  · exact edge_2
  · exact edge_3

theorem radial_hi (s : Shell) : edge (s.val+1) = R140.hi s := by
  fin_cases s
  · exact edge_1
  · exact edge_2
  · exact edge_3
  · exact edge_4

theorem radial_limits (s : Shell) :
    2 ≤ R140.lo s ∧ R140.lo s < R140.hi s ∧ R140.hi s ≤ E₄ := by
  rw [← radial_lo,← radial_hi]
  have hs : s.val < 4 := s.isLt
  generalize s.val = u at *
  interval_cases u <;> norm_num [edge_0,edge_1,edge_2,edge_3,edge_4,E₁,E₂,E₃,E₄]

theorem radial_mem {v : ℝ} (h : 2 ≤ v) (ht : v < E₄) :
    v ∈ Icc (R140.lo (shell v)) (R140.hi (shell v)) := by
  generalize he : shell v = s
  fin_cases s
  · exact ⟨h,((shell_zero _).mp he).le⟩
  · exact ⟨((shell_one _).mp he).1,((shell_one _).mp he).2.le⟩
  · exact ⟨((shell_two _).mp he).1,((shell_two _).mp he).2.le⟩
  · exact ⟨(shell_three _).mp he,ht.le⟩

theorem bucket_le (v : ℝ) : bucket v ≤ 4 := by
  unfold bucket
  split
  · exact (shell v).isLt.le
  · exact le_rfl

theorem sides {v : ℝ} (hv : 2 ≤ v) :
    edge (bucket v)^2 ≤ v^2 ∧ (bucket v < 4 → v^2 ≤ edge (bucket v+1)^2) := by
  unfold bucket at *
  split <;> rename_i ht
  · rw [radial_lo,radial_hi]
    have hr := radial_mem hv ht
    exact ⟨pow_le_pow_left₀ (le_trans (by norm_num) (radial_limits _).1) hr.1 _,
      fun _ => pow_le_pow_left₀ (by linarith) hr.2 _⟩
  · rw [edge_4] at *
    exact ⟨pow_le_pow_left₀ (by norm_num [E₄]) (le_of_not_gt ht) _,fun hc => (Nat.lt_irrefl _ hc).elim⟩

structure Config (x i j : Space) : Prop where
  xi : 2 ≤ dist x i
  xj : 2 ≤ dist x j
  ij : 2 ≤ dist i j
  hi : dist x i < E₄
  hj : dist x j < E₄

variable {x i j : Space}

theorem Config.ne₁ (h : Config x i j) : x ≠ i := dist_pos.mp (by linarith [h.xi])
theorem Config.ne₂ (h : Config x i j) : x ≠ j := dist_pos.mp (by linarith [h.xj])
theorem Config.swap (h : Config x i j) : Config x j i :=
  ⟨h.xj,h.xi,by rw [dist_comm];exact h.ij,h.hj,h.hi⟩

end SpherePacking7.PCheck
