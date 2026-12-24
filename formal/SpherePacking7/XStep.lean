module

public import SpherePacking7.XData
public import SpherePacking7.XAdvance

/-! A dimension-indexed sequence of radial functions for the successive faces of a cell. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Exterior

open IntPoly


def radius (n : ℕ) : ℝ := 2*((7-n:ℕ):ℝ)/(((7-n:ℕ):ℝ)+1)

def profile : ℕ → ℝ → ℝ
  | 7 => outside
  | 6 => clipped p1
  | 5 => clipped p2
  | 4 => clipped p3
  | 3 => clipped p4
  | _ => clipped p5

theorem profile_cont (n : ℕ) (hn : n ≠ 7) : Continuous (profile n) := by
  unfold profile
  split
  · contradiction
  all_goals exact cont_clipped _

theorem profile_meas (n : ℕ) : Measurable (profile n) := by
  by_cases h : n = 7
  · subst n
    change Measurable (fun v : ℝ => if Q ≤ v then (1:ℝ) else 0)
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  · exact (profile_cont _ h).measurable

theorem profile_bound (n : ℕ) :
    ∃ C : ℝ, ∀ v, ‖profile n v‖ ≤ C := by
  have h (p : Poly) : ∃ C : ℝ, ∀ v, ‖clipped p v‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s:=Icc (0:ℝ) 483) (f:=p.eval) p.cont.continuousOn
    exact ⟨C,fun v => hC _ (arg_range (le_max_left _ _)
      (max_le (by norm_num [Q,H]) (min_le_left H v)))⟩
  unfold profile
  split
  · refine ⟨1,fun v => ?_⟩
    unfold outside
    split <;> norm_num
  all_goals exact h _

theorem profile_step {m : ℕ} (hm : 2 ≤ m) (hn : m ≤ 6) {b : ℝ} {w : ℝ → ℝ}
    (hw : ∀ t ∈ Icc (0:ℝ) 1, along (radius (m+1)) b t ≤ w t)
    (ht : IntervalIntegrable (fun t => density m t * profile (m+1) (w t)) volume 0 1) :
    profile m b ≤ average m (profile (m+1)) w := by
  interval_cases m
  · exact advance (p:=p5) (k:=42) (by norm_num [radius,Q]) (by norm_num [radius,Q])
      (clipped_dom (Poly.mono sign4) atZero4) atZero5 hw ht
  · exact advance (p:=p4) (k:=252) (by norm_num [radius,Q]) (by norm_num [radius,Q])
      (clipped_dom (Poly.mono sign3) atZero3) atZero4 hw ht
  · exact advance (p:=p3) (k:=602) (by norm_num [radius,Q]) (by norm_num [radius,Q])
      (clipped_dom (Poly.mono sign2) atZero2) atZero3 hw ht
  · exact advance (p:=p2) (k:=1302) (by norm_num [radius,Q]) (by norm_num [radius,Q])
      (clipped_dom (Poly.mono sign1) atZero1) atZero2 hw ht
  · exact advance (p:=p1) (k:=3402) (by norm_num [radius,Q]) (by norm_num [radius,Q])
      (outside_dom (fun _ hz => residual_ok den0 sign0 hz)) atZero1 hw ht

theorem last_step {b : ℝ} {w : ℝ → ℝ} (hb : b₀ ≤ b) (hh : b ≤ H)
    (hw : ∀ t ∈ Icc (0:ℝ) 1, along b₀ b t ≤ w t)
    (ht : IntervalIntegrable (fun t => density 1 t * profile 2 (w t)) volume 0 1) :
    p6.eval (arg b) ≤ average 1 (profile 2) w :=
  advance_all (p:=p6) (k:=-98) (by norm_num [b₀,Q]) (by norm_num [b₀,Q])
    (clipped_dom (Poly.mono sign5) atZero5) hb hh hw ht

end SpherePacking7.Exterior
