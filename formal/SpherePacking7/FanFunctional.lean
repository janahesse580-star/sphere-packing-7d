module

public import SpherePacking7.FanApex

/-! The signed integral on a face, and its exact normalization under coning. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

namespace Face

variable {C : Cell} {n : ℕ} (F : Face C n)


open Exterior

def cost (z : E n) := profile n (F.radiusSq z) - Fext

def Good := 0 ≤ ∫ z in F.region, F.cost z

theorem costBound : BoundedFn F.cost := by
  obtain ⟨M,hM⟩ := profile_bound n
  refine ⟨((profile_meas n).comp F.rcont.measurable).sub measurable_const,M+‖Fext‖,?_⟩
  exact fun x => (norm_sub_le _ _).trans (add_le_add (hM _) le_rfl)

theorem costInt : IntegrableOn F.cost F.region := F.costBound.int F.compact

theorem empty_good (h : ¬ F.region.Nonempty) : F.Good := by
  rw [Good,not_nonempty_iff_eq_empty.mp h]
  simp

section
variable (G : Face C (n+1))

def path (p v : E (n+1)) (t : ℝ) := G.radiusSq (ray p v t)

theorem path_cont (p v : E (n+1)) : Continuous (G.path p v) :=
  G.rcont.comp (show Continuous (ray p v) by unfold ray;fun_prop)

theorem path_int (p v : E (n+1)) :
    IntervalIntegrable (fun t => density n t * profile (n+1) (G.path p v t))
      volume 0 1 := by
  obtain ⟨M,hM⟩ := profile_bound (n+1)
  have h : IntervalIntegrable (fun t => density n t * M) volume 0 1 :=
    ((density_cont n).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h ⊢
  have hm := (density_cont n).measurable.mul
    ((profile_meas (n+1)).comp (G.path_cont p v).measurable)
  apply Integrable.mono' h hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hd : 0 ≤ density n t := density_nonneg ht.1.le
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (hM _) hd

def flow (p a : E (n+1)) (w : E n) := (n+1:ℝ)*flux G.cost p a w

theorem flow_int (p a : E (n+1)) :
    IntegrableOn (G.flow p a) (base G.region p a) :=
  (flux_int G.costBound G.compact p a).const_mul _

theorem flow_eq (p a : E (n+1)) (w : E n) :
    G.flow p a w = average n (profile (n+1)) (G.path p (wall p a w)) - Fext := by
  let v := wall p a w
  let f (t : ℝ) := density n t * profile (n+1) (G.path p v t)
  let g (t : ℝ) := density n t * Fext
  have hg : IntervalIntegrable g volume 0 1 := ((density_cont n).mul continuous_const).intervalIntegrable _ _
  have he : (∫ t in (0:ℝ)..1, g t) = Fext := by
    unfold g
    rw [intervalIntegral.integral_mul_const,density_int,one_mul]
  have hfg : (∫ t in (0:ℝ)..1, f t - g t) = average n (profile (n+1)) (G.path p v) - Fext := by
    rw [intervalIntegral.integral_sub (G.path_int p v) hg,he];rfl
  apply Eq.trans _ hfg
  unfold flow flux
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [trace,cost,f,g,density,path,v]
  ring

theorem integrate (p : E (n+1)) (hp : p ∈ G.region) :
    (n+1:ℝ)*(∫ z in G.region, G.cost z) =
      ∑ a ∈ G.normals p, height a * ∫ w in base G.region p a, G.flow p a w := by
  rw [(G.form hp).integrate G.costBound,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold flow
  rw [integral_const_mul,mul_left_comm]

end
end Face
end SpherePacking7.Fan
