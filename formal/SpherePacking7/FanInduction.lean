module

public import SpherePacking7.FanFunctional

/-! Reduction of the exterior-volume inequality to the two-dimensional faces. The top profile is exactly the complement of the open ball, including its boundary. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice


open Exterior

variable {C : Cell} {n : ℕ}

namespace Face

theorem flow_bound (G : Face C (n+1)) (hn : 2 ≤ n) (hm : n ≤ 6)
    {p a : E (n+1)} (hp : G.Apex p) (ha : a ∈ G.normals p)
    {w : E n} (hw : w ∈ (G.cut ha).region) :
    (G.cut ha).cost w ≤ G.flow p a w := by
  rw [G.flow_eq,cost,G.cut_radius]
  apply sub_le_sub _ le_rfl
  exact profile_step hn hm (fun _ ht => hp.le (z:=wall p a w) hw (G.lower p) le_rfl ht)
    (G.path_int p (wall p a w))

theorem coning (G : Face C (n+1)) (hn : 2 ≤ n) (hm : n ≤ 6)
    (ih : ∀ F : Face C n, F.Good) : G.Good := by
  by_cases h : G.region.Nonempty
  swap
  · exact G.empty_good h
  obtain ⟨p,hp⟩ := G.apex_exists h
  unfold Good
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < n+1 by positivity)
  rw [G.integrate p hp.1]
  refine Finset.sum_nonneg fun a ha => mul_nonneg (height_pos ((G.normals_iff.mp ha).1)).le ?_
  have ht := ih (G.cut ha)
  unfold Good at ht
  refine ht.trans (setIntegral_mono_on (G.cut ha).costInt (G.flow_int p a)
    (G.cut ha).compact.measurableSet ?_)
  exact fun w hw => G.flow_bound hn hm hp ha hw

end Face

def Planar (C : Cell) := ∀ F : Face C 2, F.Good

theorem Planar.top (h : Planar C) : C.top.Good := by
  have h₃ : ∀ F : Face C 3, F.Good := fun F => F.coning (by decide) (by decide) h
  have h₄ : ∀ F : Face C 4, F.Good := fun F => F.coning (by decide) (by decide) h₃
  have h₅ : ∀ F : Face C 5, F.Good := fun F => F.coning (by decide) (by decide) h₄
  have h₆ : ∀ F : Face C 6, F.Good := fun F => F.coning (by decide) (by decide) h₅
  exact C.top.coning (by decide) (by decide) h₆

theorem top_cost (C : Cell) :
    C.top.cost = fun v => (ball C.x R)ᶜ.indicator (fun _ => (1:ℝ)) v - Fext := by
  funext v
  change outside (dist v C.x ^ 2) - Fext = _
  have hh : Q ≤ dist v C.x ^ 2 ↔ v ∈ (ball C.x R)ᶜ := by
    rw [← R_sq,sq_le_sq₀ R_pos.le dist_nonneg,mem_compl_iff,mem_ball,not_lt]
  simp only [outside,hh,Set.indicator]

theorem Planar.exterior (h : Planar C) :
    Fext * volume.real (vor C.X C.x) ≤ volume.real (vor C.X C.x \ ball C.x R) := by
  have ht := h.top
  have h₁ : IntegrableOn (fun _ : Space => (1:ℝ)) (vor C.X C.x) :=
    integrableOn_const (C.sat.vor_finite C.x)
  have h₂ : IntegrableOn (fun _ : Space => Fext) (vor C.X C.x) :=
    integrableOn_const (C.sat.vor_finite C.x)
  have hm := (measurableSet_ball (x:=C.x) (ε:=R)).compl
  have he : C.top.region = vor C.X C.x := rfl
  rw [Face.Good,he,top_cost,integral_sub (h₁.indicator hm) h₂,
    setIntegral_indicator hm,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,
    ← Set.sdiff_eq,sub_nonneg,mul_comm] at ht
  exact ht

end SpherePacking7.Fan
