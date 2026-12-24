module

public import SpherePacking7.LineCenter

/-! The integral over an equilateral simplex is maximal at its centroid. Two finite contractions suffice, so no limiting argument is required. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

def profile (F : ℝ → ℝ) (a b c x y z : ℝ) := F ((x-a)^2 + (y-b)^2 + (z-c)^2)
def atPoint (F : ℝ → ℝ) (T a b c : ℝ) := tri T (profile F a b c)

variable {T a b c u v : ℝ} {F : ℝ → ℝ}

theorem atPoint_swap₁ (hT : 0 ≤ T) (hc : Continuous F) (a b c : ℝ) :
    atPoint F T a b c = atPoint F T b a c := by
  rw [atPoint,atPoint,tri_swap₁ hT _ (by unfold profile;fun_prop)]
  apply congrArg (tri T)
  funext x y z
  unfold profile
  exact congrArg F (by ring)

theorem atPoint_swap₂ (T a b c : ℝ) (F : ℝ → ℝ) :
    atPoint F T a b c = atPoint F T a c b := by
  rw [atPoint,atPoint,tri_swap₂]
  apply congrArg (tri T)
  funext x y z
  unfold profile
  exact congrArg F (by ring)

theorem atPoint_shrink (hT : 0 ≤ T) (hc : Continuous F) (hm : Antitone F)
    (a : ℝ) (he : u+v = b+c) (hs : (u-v)^2 ≤ (b-c)^2) :
    atPoint F T a b c ≤ atPoint F T a u v := by
  have hi (i j : ℝ) : Continuous (fun x : ℝ =>
      ∫ y in (0:ℝ)..T-x, profile F a i j x y (T-x-y)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun x y => profile F a i j x y (T-x-y)) ?_ (by fun_prop)
    unfold Function.uncurry profile
    fun_prop
  refine intervalIntegral.integral_mono_on hT ((hi b c).intervalIntegrable _ _)
    ((hi u v).intervalIntegrable _ _) ?_
  intro x hx
  unfold profile
  rw [row_line,row_line,he]
  apply line_mono (sub_nonneg.mpr hx.2)
  · rw [← sq_le_sq]
    nlinarith
  · fun_prop
  · intro i j hij
    apply hm
    linarith

theorem atPoint_straddle (hT : 0 ≤ T) (hc : Continuous F) (hm : Antitone F)
    (he : a+b+c = T) (h : (b-T/3)*(c-T/3) ≤ 0) :
    atPoint F T a b c ≤ atPoint F T (T/3) (T/3) (T/3) := by
  refine le_trans (atPoint_shrink hT hc hm a (u:=T/3) (v:=b+c-T/3)
    (by ring) (by nlinarith)) ?_
  rw [atPoint_swap₁ hT hc]
  exact atPoint_shrink hT hc hm _ (by linarith) (by rw [sub_self]; simp [sq_nonneg])

theorem straddles (he : a+b+c = T) : (b-T/3)*(c-T/3) ≤ 0 ∨
    (a-T/3)*(c-T/3) ≤ 0 ∨ (a-T/3)*(b-T/3) ≤ 0 := by
  have h : (a-T/3)*(b-T/3) + (a-T/3)*(c-T/3) + (b-T/3)*(c-T/3) =
      -((a-T/3)^2+(b-T/3)^2+(c-T/3)^2)/2 := by
    rw [← he]
    ring
  by_contra! hn
  linarith [hn.1,hn.2.1,hn.2.2,sq_nonneg (a-T/3),sq_nonneg (b-T/3),sq_nonneg (c-T/3)]

theorem centering (hT : 0 ≤ T) (hc : Continuous F) (hm : Antitone F)
    (he : a+b+c = T) :
    atPoint F T a b c ≤ atPoint F T (T/3) (T/3) (T/3) := by
  rcases straddles he with h|h|h
  · exact atPoint_straddle hT hc hm he h
  · rw [atPoint_swap₁ hT hc]
    exact atPoint_straddle hT hc hm (by linarith) h
  · rw [atPoint_swap₂,atPoint_swap₁ hT hc]
    exact atPoint_straddle hT hc hm (by linarith) h

end SpherePacking7.Triple
