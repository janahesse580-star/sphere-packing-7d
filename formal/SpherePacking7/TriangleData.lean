module

public import SpherePacking7.Neighbors
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! The R140 H table. Every integer is exact, and all cyclic identities are checked by reduction. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7

abbrev Shell := Fin 4

def shell (d : ℝ) : Shell := if d < E₁ then 0 else if d < E₂ then 1 else if d < E₃ then 2 else 3

theorem shell_zero (d : ℝ) : shell d = 0 ↔ d < E₁ := by
  unfold shell
  split_ifs <;> simp_all

theorem shell_one (d : ℝ) : shell d = 1 ↔ E₁ ≤ d ∧ d < E₂ := by
  unfold shell
  split_ifs <;> simp_all

theorem shell_two (d : ℝ) : shell d = 2 ↔ E₂ ≤ d ∧ d < E₃ := by
  have h := cut_order.2.1
  by_cases hd : d < E₁
  · simp [shell,hd,not_le.mpr (hd.trans h)]
  simp only [shell,hd,↓reduceIte]
  split_ifs <;> simp_all

theorem shell_three (d : ℝ) : shell d = 3 ↔ E₃ ≤ d := by
  obtain ⟨_,h,k,_,_⟩ := cut_order
  unfold shell
  split_ifs <;> simp_all <;> linarith

namespace Redistribution

def coeff : Shell → Shell → Shell → ℤ × ℤ :=
  ![
    ![![(0, 103766107728), (-2508535004, 41135813299), (-69898142012, -16997630199), (-18509738498, -3513483746)],
      ![(1254267502, 41135813299), (-1812802168, 45861311429), (-67961642555, -15550870927), (-13538462567, -2388641820)],
      ![(34949071006, -16997630199), (31593765573, -15550870927), (-10420925937, 5875613453), (-8870481925, 3149246605)],
      ![(9254869249, -3513483746), (6458932624, -2388641820), (5260932976, 3149246605), (-688033301, 7331285)]],
    ![![(1254267502, 41135813299), (-1812802168, 45861311429), (-67961642555, -15550870927), (-13538462567, -2388641820)],
      ![(3625604336, 45861311429), (0, 39308614444), (-65879713946, -14668307824), (-9841514248, -1651382737)],
      ![(36367876982, -15550870927), (32939856973, -14668307824), (-9288745785, 5460392743), (-4620854265, 3937315880)],
      ![(7079529943, -2388641820), (4920757124, -1651382737), (3835338945, 3937315880), (-281799631, 149261448)]],
    ![![(34949071006, -16997630199), (31593765573, -15550870927), (-10420925937, 5875613453), (-8870481925, 3149246605)],
      ![(36367876982, -15550870927), (32939856973, -14668307824), (-9288745785, 5460392743), (-4620854265, 3937315880)],
      ![(20841851874, 5875613453), (18577491570, 5460392743), (0, 341071617), (-250096572, 83027451)],
      ![(3609548949, 3149246605), (785515320, 3937315880), (125048286, 83027451), (97715586, 173679560)]],
    ![![(9254869249, -3513483746), (6458932624, -2388641820), (5260932976, 3149246605), (-688033301, 7331285)],
      ![(7079529943, -2388641820), (4920757124, -1651382737), (3835338945, 3937315880), (-281799631, 149261448)],
      ![(3609548949, 3149246605), (785515320, 3937315880), (125048286, 83027451), (97715586, 173679560)],
      ![(1376066602, 7331285), (563599262, 149261448), (-195431172, 173679560), (0, 161499037)]]]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem coeff_checks : ∀ i j k : Shell,
    coeff i j k = coeff j i k ∧
    (coeff i j k).1 + (coeff j k i).1 + (coeff k i j).1 = 0 ∧
    (coeff i j k).2 = (coeff j k i).2 ∧ (coeff i j k).2 = (coeff k i j).2 := by decide

def raw (d e t : ℝ) : ℝ :=
  let p := coeff (shell d) (shell e) (shell t)
  ((p.1:ℝ) + p.2 * (d^2+e^2-2*t^2))/10^14

theorem raw_swap (d e t : ℝ) : raw d e t = raw e d t := by
  unfold raw
  rw [(coeff_checks (shell d) (shell e) (shell t)).1, add_comm (d^2)]

theorem raw_cancel (d e t : ℝ) : raw d e t + raw e t d + raw t d e = 0 := by
  obtain ⟨_,h,b,c⟩ := coeff_checks (shell d) (shell e) (shell t)
  have he : ((coeff (shell d) (shell e) (shell t)).1:ℝ) +
      (coeff (shell e) (shell t) (shell d)).1 +
      (coeff (shell t) (shell d) (shell e)).1 = 0 := by exact_mod_cast h
  unfold raw
  dsimp only
  rw [← b, ← c]
  linarith

def H (d e t : ℝ) : ℝ :=
  if d < E₄ ∧ e < E₄ ∧ t < E₄ then raw d e t else 0

theorem H_swap (d e t : ℝ) : H d e t = H e d t := by
  unfold H
  rw [raw_swap d e t]
  by_cases hd : d < E₄ <;> simp [hd]

theorem H_cancel (d e t : ℝ) : H d e t + H e t d + H t d e = 0 := by
  by_cases hd : d < E₄
  · by_cases he : e < E₄
    · by_cases ht : t < E₄
      · simpa [H,hd,he,ht] using raw_cancel d e t
      · simp [H,ht]
    · simp [H,he]
  · simp [H,hd]

end Redistribution

def triH (x y z : Space) := Redistribution.H (dist x y) (dist x z) (dist y z)

theorem triH_swap (x y z : Space) : triH x y z = triH x z y := by
  unfold triH
  rw [Redistribution.H_swap,dist_comm z y]

theorem triH_cancel (x y z : Space) : triH x y z + triH z x y + triH y z x = 0 := by
  unfold triH
  rw [dist_comm z x,dist_comm z y,dist_comm y x]
  exact Redistribution.H_cancel _ _ _

theorem triH_translate (p x y z : Space) :
    triH (p + x) (p + y) (p + z) = triH x y z := by simp [triH,dist_add_left]

theorem triH_far {x y z : Space} (h : E₄ ≤ dist y z) : triH x y z = 0 := by
  simp [triH,Redistribution.H, not_lt.mpr h]

end SpherePacking7
