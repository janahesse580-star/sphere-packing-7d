module

public import SpherePacking7.FanSegment
public import SpherePacking7.FanInduction
public import SpherePacking7.XTerminal

/-! A finite type indexing the nonempty one-dimensional faces at the chosen apex, with two incidences per face. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Exterior

variable {C : Cell} (F : Face C 2) (p : E 2)

def sides := (F.normals p).filter fun a => (base F.region p a).Nonempty
abbrev Side := ↥(sides F p)

variable {F p}

namespace Side

variable (s : Side F p)

theorem mem : s.val ∈ F.normals p := (Finset.mem_filter.mp s.property).1
theorem ne : s.val ≠ 0 := (F.normals_iff.mp s.mem).1

def face := F.cut s.mem

theorem reg : s.face.region = base F.region p s.val := rfl

theorem nonempty : s.face.region.Nonempty := (Finset.mem_filter.mp s.property).2

def seg := Classical.choice (Segment.exists_of s.nonempty)

def h := height s.val
def l := s.seg.l
def r := s.seg.r
def m := s.seg.m
def tip (b : Bool) := s.seg.tip b
def len (b : Bool) := s.seg.length b
def c := s.seg.c
def q (b : Bool) := s.seg.q b
def cHat := min s.c H
def qHat (b : Bool) := min (s.q b) H
def w (b : Bool) := s.h*s.len b
def term (b : Bool) := s.w b * ell s.cHat (s.qHat b)
def point (t : ℝ) := wall p s.val (line t)
def Short (b : Bool) := s.q b < H
def Low (b : Bool) := s.q b < q₀

theorem h_pos : 0 < s.h := height_pos s.ne
theorem mr : s.m ≤ s.r := s.seg.mid.2
theorem lm : s.l ≤ s.m := s.seg.mid.1
theorem lr : s.l ≤ s.r := s.lm.trans s.mr
theorem w_nonneg (b : Bool) : 0 ≤ s.w b := mul_nonneg s.h_pos.le (abs_nonneg _)
theorem c_low : c₀ ≤ s.c := s.seg.c_lower
theorem c_hat : c₀ ≤ s.cHat := le_min s.c_low (by norm_num [H,c₀])
theorem q_low (b : Bool) : 7/4 ≤ s.q b := s.seg.q_lower b
theorem cq (b : Bool) : s.c ≤ s.q b := s.seg.monotone b
theorem cq_hat (b : Bool) : s.cHat ≤ s.qHat b := min_le_min (s.cq b) le_rfl
theorem point_mem {t : ℝ} (ht : t ∈ Icc s.l s.r) : s.point t ∈ F.region :=
  (s.seg.mem t).mpr ht
theorem sq_point (t : ℝ) : dist (s.point t) p ^ 2 = s.h^2 + t^2 := by
  rw [point,dist_wall,norm_line,sq_abs];rfl

theorem line_base : line ⁻¹' (base F.region p s.val) = Icc s.l s.r := s.seg.interval

theorem line_int (g : E 1 → ℝ) :
    (∫ w in base F.region p s.val, g w) = ∫ t in s.l..s.r, g (line t) := by
  rw [line_integral,s.line_base,intervalIntegral.integral_of_le s.lr,
    integral_Icc_eq_integral_Ioc]

end Side

theorem side_sum (F : Face C 2) (p : E 2) (g : E 2 → E 1 → ℝ) :
    (∑ a ∈ F.normals p, height a * ∫ w in base F.region p a, g a w) =
    ∑ s : Side F p, s.h * ∫ t in s.l..s.r, g s.val (line t) := by
  let f (a : E 2) := height a * ∫ w in base F.region p a, g a w
  have he : ∑ a ∈ sides F p, f a = ∑ a ∈ F.normals p, f a := by
    apply Finset.sum_filter_of_ne
    intro a _ hn
    by_contra h
    simp [f,not_nonempty_iff_eq_empty.mp h] at hn
  rw [← he,Finset.sum_subtype (sides F p) (p:=fun a => a ∈ sides F p) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro s _
  unfold f
  rw [Side.line_int s];rfl

end SpherePacking7.Fan
