module

public import SpherePacking7.FanFoot

/-! An interior projection gives a relative neighborhood. Coordinates on each one-dimensional face are real lengths, with Lebesgue measure preserved. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {C : Cell} {n : ℕ} {F : Face C n} {p : E n}

theorem Face.Interior.nhds (h : F.Interior p) : F.region ∈ 𝓝 p := by
  have hf : ∀ᶠ z in 𝓝 p, ∀ a ∈ F.normals p, score p a z ≤ 1 := by
    rw [eventually_all_finset]
    intro a _
    have hs : score p a p < 1 := by simp [score]
    exact ((cont_score p a).continuousAt.eventually (gt_mem_nhds hs)).mono
      (fun _ ht => le_of_lt ht)
  filter_upwards [hf] with z hz
  exact (F.interior_iff h z).mpr hz

theorem Face.Interior.ball (h : F.Interior p) : ∃ r > 0, Metric.ball p r ⊆ F.region :=
  Metric.mem_nhds_iff.mp h.nhds

def line : ℝ ≃ₗᵢ[ℝ] E 1 where
  toFun t := EuclideanSpace.single 0 t
  invFun v := v 0
  left_inv := by intro t; simp
  right_inv := by
    intro v
    ext i
    fin_cases i
    simp
  map_add' := by
    intro a b
    ext i
    fin_cases i
    simp
  map_smul' := by
    intro r a
    ext i
    fin_cases i
    simp
  norm_map' := by intro t; simp [EuclideanSpace.single,PiLp.norm_single]

theorem norm_line (t : ℝ) : ‖line t‖ = |t| := by rw [line.norm_map,Real.norm_eq_abs]

theorem line_dist (a b : ℝ) : dist (line a) (line b) = |a-b| := by
  rw [line.dist_map,Real.dist_eq]

theorem line_ray (x y t : ℝ) :
    line (x+t*(y-x)) = ray (line x) (line y) t := by
  rw [add_comm,← smul_eq_mul,map_add,map_smul,map_sub,ray]

theorem line_meas : MeasurableEmbedding line :=
  line.toHomeomorph.measurableEmbedding

theorem line_integral (s : Set (E 1)) (g : E 1 → ℝ) :
    (∫ z in s, g z) = ∫ t in line ⁻¹' s, g (line t) :=
  (line.measurePreserving.setIntegral_preimage_emb line_meas g s).symm

end SpherePacking7.Fan
