module

public import SpherePacking7.CubicIntegral

/-! Exact simplex moments through order three. The displayed antiderivatives
are checked by differentiation, including all normalizations. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Real

set_option maxHeartbeats 2400000

def deviationSq (x y z : ℝ) := (x-1/3)^2 + (y-1/3)^2 + (z-1/3)^2

theorem tri_const (a : ℝ) : tri 1 (fun _ _ _ => a) = a/2 := by
  simp only [tri,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const,integral_id]
  simp
  ring

private def row1 (x y : ℝ) :=
    ((2/3) + (-2)*x^1 + (2)*x^2)*y^1 +
    ((-1) + (1)*x^1)*y^2 +
    ((2/3))*y^3

private def total1 (x : ℝ) :=
    (1/3)*x^1 +
    (-5/6)*x^2 +
    (1)*x^3 +
    (-5/12)*x^4

private theorem row1_deriv (x y : ℝ) :
    HasDerivAt (row1 x) ((deviationSq x y (1-x-y))^1) y := by
  have h := hasDerivAt_id' y
  unfold row1 deviationSq
  convert ((((h.pow 1).const_mul ((2/3) + (-2)*x^1 + (2)*x^2)).add
      ((h.pow 2).const_mul ((-1) + (1)*x^1))).add
      ((h.pow 3).const_mul ((2/3)))) using 1
  norm_num
  ring

private theorem total1_deriv (x : ℝ) :
    HasDerivAt total1 (row1 x (1-x) - row1 x 0) x := by
  have h := hasDerivAt_id' x
  unfold row1 total1
  convert (((((h.pow 1).const_mul (1/3)).add
      ((h.pow 2).const_mul (-5/6))).add
      ((h.pow 3).const_mul (1))).add
      ((h.pow 4).const_mul (-5/12))) using 1
  norm_num
  ring

theorem moment1 : 2 * tri 1 (fun x y z => (deviationSq x y z)^1) = 1/6 := by
  have hi (x : ℝ) : (∫ y in (0:ℝ)..1-x, deviationSq x y (1-x-y)^1) =
      row1 x (1-x) - row1 x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => row1_deriv x y)
      ((by unfold deviationSq;fun_prop : Continuous (fun y : ℝ => deviationSq x y (1-x-y)^1)).intervalIntegrable _ _)
  unfold tri
  simp_rw [hi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => total1_deriv x)
    ((by unfold row1;fun_prop : Continuous (fun x : ℝ => row1 x (1-x) - row1 x 0)).intervalIntegrable _ _)]
  norm_num [total1]

private def row2 (x y : ℝ) :=
    ((4/9) + (-8/3)*x^1 + (20/3)*x^2 + (-8)*x^3 + (4)*x^4)*y^1 +
    ((-4/3) + (16/3)*x^1 + (-8)*x^2 + (4)*x^3)*y^2 +
    ((20/9) + (-16/3)*x^1 + (4)*x^2)*y^3 +
    ((-2) + (2)*x^1)*y^4 +
    ((4/5))*y^5

private def total2 (x : ℝ) :=
    (2/15)*x^1 +
    (-5/9)*x^2 +
    (4/3)*x^3 +
    (-17/9)*x^4 +
    (22/15)*x^5 +
    (-7/15)*x^6

private theorem row2_deriv (x y : ℝ) :
    HasDerivAt (row2 x) ((deviationSq x y (1-x-y))^2) y := by
  have h := hasDerivAt_id' y
  unfold row2 deviationSq
  convert ((((((h.pow 1).const_mul ((4/9) + (-8/3)*x^1 + (20/3)*x^2 + (-8)*x^3 + (4)*x^4)).add
      ((h.pow 2).const_mul ((-4/3) + (16/3)*x^1 + (-8)*x^2 + (4)*x^3))).add
      ((h.pow 3).const_mul ((20/9) + (-16/3)*x^1 + (4)*x^2))).add
      ((h.pow 4).const_mul ((-2) + (2)*x^1))).add
      ((h.pow 5).const_mul ((4/5)))) using 1
  norm_num
  ring

private theorem total2_deriv (x : ℝ) :
    HasDerivAt total2 (row2 x (1-x) - row2 x 0) x := by
  have h := hasDerivAt_id' x
  unfold row2 total2
  convert (((((((h.pow 1).const_mul (2/15)).add
      ((h.pow 2).const_mul (-5/9))).add
      ((h.pow 3).const_mul (4/3))).add
      ((h.pow 4).const_mul (-17/9))).add
      ((h.pow 5).const_mul (22/15))).add
      ((h.pow 6).const_mul (-7/15))) using 1
  norm_num
  ring

theorem moment2 : 2 * tri 1 (fun x y z => (deviationSq x y z)^2) = 2/45 := by
  have hi (x : ℝ) : (∫ y in (0:ℝ)..1-x, deviationSq x y (1-x-y)^2) =
      row2 x (1-x) - row2 x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => row2_deriv x y)
      ((by unfold deviationSq;fun_prop : Continuous (fun y : ℝ => deviationSq x y (1-x-y)^2)).intervalIntegrable _ _)
  unfold tri
  simp_rw [hi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => total2_deriv x)
    ((by unfold row2;fun_prop : Continuous (fun x : ℝ => row2 x (1-x) - row2 x 0)).intervalIntegrable _ _)]
  norm_num [total2]

private def row3 (x y : ℝ) :=
    ((8/27) + (-8/3)*x^1 + (32/3)*x^2 + (-24)*x^3 + (32)*x^4 + (-24)*x^5 + (8)*x^6)*y^1 +
    ((-4/3) + (28/3)*x^1 + (-28)*x^2 + (44)*x^3 + (-36)*x^4 + (12)*x^5)*y^2 +
    ((32/9) + (-56/3)*x^1 + (40)*x^2 + (-40)*x^3 + (16)*x^4)*y^3 +
    ((-6) + (22)*x^1 + (-30)*x^2 + (14)*x^3)*y^4 +
    ((32/5) + (-72/5)*x^1 + (48/5)*x^2)*y^5 +
    ((-4) + (4)*x^1)*y^6 +
    ((8/7))*y^7

private def total3 (x : ℝ) :=
    (58/945)*x^1 +
    (-47/135)*x^2 +
    (6/5)*x^3 +
    (-49/18)*x^4 +
    (62/15)*x^5 +
    (-61/15)*x^6 +
    (82/35)*x^7 +
    (-83/140)*x^8

private theorem row3_deriv (x y : ℝ) :
    HasDerivAt (row3 x) ((deviationSq x y (1-x-y))^3) y := by
  have h := hasDerivAt_id' y
  unfold row3 deviationSq
  convert ((((((((h.pow 1).const_mul ((8/27) + (-8/3)*x^1 + (32/3)*x^2 + (-24)*x^3 + (32)*x^4 + (-24)*x^5 + (8)*x^6)).add
      ((h.pow 2).const_mul ((-4/3) + (28/3)*x^1 + (-28)*x^2 + (44)*x^3 + (-36)*x^4 + (12)*x^5))).add
      ((h.pow 3).const_mul ((32/9) + (-56/3)*x^1 + (40)*x^2 + (-40)*x^3 + (16)*x^4))).add
      ((h.pow 4).const_mul ((-6) + (22)*x^1 + (-30)*x^2 + (14)*x^3))).add
      ((h.pow 5).const_mul ((32/5) + (-72/5)*x^1 + (48/5)*x^2))).add
      ((h.pow 6).const_mul ((-4) + (4)*x^1))).add
      ((h.pow 7).const_mul ((8/7)))) using 1
  norm_num
  ring

private theorem total3_deriv (x : ℝ) :
    HasDerivAt total3 (row3 x (1-x) - row3 x 0) x := by
  have h := hasDerivAt_id' x
  unfold row3 total3
  convert (((((((((h.pow 1).const_mul (58/945)).add
      ((h.pow 2).const_mul (-47/135))).add
      ((h.pow 3).const_mul (6/5))).add
      ((h.pow 4).const_mul (-49/18))).add
      ((h.pow 5).const_mul (62/15))).add
      ((h.pow 6).const_mul (-61/15))).add
      ((h.pow 7).const_mul (82/35))).add
      ((h.pow 8).const_mul (-83/140))) using 1
  norm_num
  ring

theorem moment3 : 2 * tri 1 (fun x y z => (deviationSq x y z)^3) = 29/1890 := by
  have hi (x : ℝ) : (∫ y in (0:ℝ)..1-x, deviationSq x y (1-x-y)^3) =
      row3 x (1-x) - row3 x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => row3_deriv x y)
      ((by unfold deviationSq;fun_prop : Continuous (fun y : ℝ => deviationSq x y (1-x-y)^3)).intervalIntegrable _ _)
  unfold tri
  simp_rw [hi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => total3_deriv x)
    ((by unfold row3;fun_prop : Continuous (fun x : ℝ => row3 x (1-x) - row3 x 0)).intervalIntegrable _ _)]
  norm_num [total3]

end SpherePacking7.Triple
