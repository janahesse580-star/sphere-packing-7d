module

public import SpherePacking7.FanSides

/-! Real-parameter integration on each half-edge, and the lower estimate from the last cone primitive. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


def g (x : ℝ) := F.flow p s.val (line x)

def sample (b : Bool) (t : ℝ) := s.m+t*(s.tip b-s.m)

theorem g_cont : Continuous s.g := by
  have hc : Continuous F.cost :=
    ((profile_cont 2 (by decide)).comp F.rcont).sub continuous_const
  have ht : Continuous (Function.uncurry
      (fun x t : ℝ => trace F.cost p s.val t (line x))) := by
    have hh := (wall p s.val).continuous.comp (line.continuous.comp
      (continuous_fst (X:=ℝ) (Y:=ℝ)))
    exact (continuous_snd.pow 1).mul (hc.comp
      ((continuous_snd.smul (hh.sub continuous_const)).add continuous_const))
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ht (by fun_prop))

theorem sample_cont (b : Bool) : Continuous (s.sample b) := by unfold sample;fun_prop

theorem sample_ray (b : Bool) (t : ℝ) :
    line (s.sample b t) = ray (line s.m) (line (s.tip b)) t :=
  line_ray _ _ _

theorem sample_mem (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    s.point (s.sample b t) ∈ F.region := by
  change line (s.sample b t) ∈ s.face.region
  rw [s.sample_ray]
  exact ray_mem s.face.convex s.seg.apex.1 (s.seg.tip_mem _) ht

theorem sample_sq (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    along s.cHat (s.qHat b) t ≤ F.radiusSq (s.point (s.sample b t)) := by
  change _ ≤ s.face.radiusSq (line (s.sample b t))
  rw [s.sample_ray]
  exact s.seg.apex.le (s.seg.tip_mem b) (min_le_left _ _) (min_le_left _ _) ht

theorem sample_bound (hp : F.Apex p) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p6.eval (arg (along s.cHat (s.qHat b) t)) - Fext ≤ s.g (s.sample b t) := by
  rw [g,F.flow_eq]
  have hb := along_mem (s.cq_hat b) ht
  have hl := (show b₀ ≤ c₀ by norm_num [b₀,c₀]).trans (s.c_hat.trans hb.1)
  have hu := hb.2.trans (min_le_right _ _)
  have hr : b₀ ≤ F.radiusSq p := by
    rw [show b₀ = radius 2 by norm_num [b₀,radius]]
    exact F.lower _
  apply sub_le_sub _ le_rfl
  exact last_step hl hu (fun _ hu' => hp.le (s.sample_mem b ht) hr (s.sample_sq b ht) hu')
    (F.path_int _ _)

theorem incident (hp : F.Apex p) (b : Bool) :
    J * ell s.cHat (s.qHat b) ≤ ∫ t in (0:ℝ)..1, s.g (s.sample b t) := by
  have hx := terminal s.c_hat (s.cq_hat b) (min_le_right _ _)
  have hc : Continuous (fun t => p6.eval (arg (along s.cHat (s.qHat b) t))) :=
    p6.cont.comp (cont_arg.comp (cont_along s.cHat (s.qHat b)))
  have hh := intervalIntegral.integral_mono_on zero_le_one
    ((hc.sub continuous_const).intervalIntegrable 0 1 (μ:=volume))
    ((s.g_cont.comp (s.sample_cont b)).intervalIntegrable 0 1 (μ:=volume))
    (fun _ ht => s.sample_bound hp b ht)
  apply le_trans _ hh
  change _ ≤ ∫ t in (0:ℝ)..1, p6.eval (arg (along s.cHat (s.qHat b) t)) - Fext
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  linarith only [hx]

end Side
end SpherePacking7.Fan
