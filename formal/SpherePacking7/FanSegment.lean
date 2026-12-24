module

public import SpherePacking7.FanLine

/-! The two endpoint incidences of a closed interval, including a singleton. Both satisfy the endpoint bound even without simplicity. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


variable {C : Cell}

structure Segment (G : Face C 1) where
  l : ℝ
  m : ℝ
  r : ℝ
  interval : line ⁻¹' G.region = Icc l r
  apex : G.Apex (line m)

namespace Segment

variable {G : Face C 1}

theorem exists_of (h : G.region.Nonempty) : Nonempty (Segment G) := by
  let s := line ⁻¹' G.region
  have hc : IsCompact s := line.isometry.isClosedEmbedding.isCompact_preimage G.compact
  obtain ⟨p,hp⟩ := G.apex_exists h
  obtain ⟨m,rfl⟩ := line.surjective p
  have hm : m ∈ s := hp.1
  obtain ⟨l,hl⟩ := hc.exists_isLeast ⟨_,hm⟩
  obtain ⟨r,hr⟩ := hc.exists_isGreatest ⟨_,hm⟩
  have hv : Convex ℝ s := G.convex.linear_preimage line.toLinearEquiv.toLinearMap
  have he : s = Icc l r := Set.Subset.antisymm (fun _ hz => ⟨hl.2 hz,hr.2 hz⟩)
    (hv.ordConnected.out hl.1 hr.1)
  exact ⟨⟨l,m,r,he,hp⟩⟩

variable (s : Segment G)

def tip (b : Bool) := if b then s.r else s.l
def length (b : Bool) := |s.tip b-s.m|
def c := G.radiusSq (line s.m)
def q (b : Bool) := G.radiusSq (line (s.tip b))

theorem mem (u : ℝ) : line u ∈ G.region ↔ u ∈ Icc s.l s.r := by
  rw [← s.interval]
  rfl

theorem mid : s.m ∈ Icc s.l s.r := (s.mem _).mp s.apex.1

theorem tip_mem (b : Bool) : line (s.tip b) ∈ G.region := by
  rw [s.mem]
  have h := s.mid.1.trans s.mid.2
  cases b
  · exact left_mem_Icc.mpr h
  · exact right_mem_Icc.mpr h

theorem tip_boundary (b : Bool) : ¬ G.Interior (line (s.tip b)) := by
  intro h
  obtain ⟨ε,hε,he⟩ := h.ball
  cases b
  · have hu : line (s.l-ε/2) ∈ ball (line s.l) ε := by
      rw [mem_ball,line_dist,abs_lt]
      constructor <;> linarith
    linarith [((s.mem _).mp (he hu)).1]
  · have hu : line (s.r+ε/2) ∈ ball (line s.r) ε := by
      rw [mem_ball,line_dist,abs_lt]
      constructor <;> linarith
    linarith [((s.mem _).mp (he hu)).2]

theorem extra (b : Bool) :
    ∃ y ∈ C.X, y ∉ G.A ∧ dist (G.e (line (s.tip b))) C.x = dist (G.e (line (s.tip b))) y := by
  by_contra! h
  apply s.tip_boundary b
  refine ⟨s.tip_mem b,fun y hy hn => ?_⟩
  exact lt_of_le_of_ne (G.margin_nonneg (s.tip_mem b) hy)
    (Ne.symm (mt (G.margin_zero _ _).mp (h y hy hn)))

theorem c_lower : 12/7 ≤ s.c := by
  rw [show (12:ℝ)/7 = Exterior.radius 1 by norm_num [Exterior.radius]]
  exact G.lower (line s.m)

theorem monotone (b : Bool) : s.c ≤ s.q b := s.apex.minimal (s.tip_mem b)

theorem adjacent (b : Bool) (h : s.q b < 2) : 4 ≤ (4-s.c) * s.q b := by
  obtain ⟨y,hy,hn,he⟩ := s.extra b
  exact (s.apex.foot h).adjacent hy hn he

theorem q_lower (b : Bool) : 7/4 ≤ s.q b := by
  by_cases h : s.q b < 2
  · nlinarith [s.monotone b,s.c_lower,s.adjacent b h]
  · linarith

end Segment
end SpherePacking7.Fan
