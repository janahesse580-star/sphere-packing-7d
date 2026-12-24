module

public import SpherePacking7.TriMoments

/-! Linearity and monotonicity of the triangle integral, and exact averaging of the cubic upper polynomial. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Triple

open Slice Real

abbrev Field3 := ℝ → ℝ → ℝ → ℝ

def Nice (T : ℝ) (f : Field3) := Continuous (fun p : ℝ × ℝ => f p.1 p.2 (T-p.1-p.2))

variable {f g : Field3} {T : ℝ}

theorem Nice.row (h : Nice T f) (x : ℝ) : Continuous (fun y : ℝ => f x y (T-x-y)) :=
  h.comp (continuous_const.prodMk continuous_id)

theorem Nice.rows (h : Nice T f) :
    Continuous (fun x : ℝ => ∫ y in (0:ℝ)..T-x, f x y (T-x-y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x y => f x y (T-x-y)) h (by fun_prop)

theorem tri_add (hf : Nice T f) (hg : Nice T g) :
    tri T (fun x y z => f x y z + g x y z) = tri T f + tri T g := by
  unfold tri
  have hi (x : ℝ) := intervalIntegral.integral_add
    ((hf.row x).intervalIntegrable 0 (T-x) (μ:=volume)) ((hg.row x).intervalIntegrable _ _)
  simp_rw [hi]
  exact intervalIntegral.integral_add (hf.rows.intervalIntegrable _ _)
    (hg.rows.intervalIntegrable _ _)

theorem tri_const_mul (T c : ℝ) (f : Field3) :
    tri T (fun x y z => c * f x y z) = c * tri T f := by
  unfold tri
  simp_rw [intervalIntegral.integral_const_mul]

theorem tri_mono (hT : 0 ≤ T) (hf : Nice T f) (hg : Nice T g)
    (h : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z=T → f x y z ≤ g x y z) :
    tri T f ≤ tri T g := by
  refine intervalIntegral.integral_mono_on hT (hf.rows.intervalIntegrable _ _)
    (hg.rows.intervalIntegrable _ _) ?_
  intro x hx
  refine intervalIntegral.integral_mono_on (sub_nonneg.mpr hx.2)
    ((hf.row x).intervalIntegrable _ _) ((hg.row x).intervalIntegrable _ _) ?_
  intro y hy
  exact h x y _ hx.1 hy.1 (sub_nonneg.mpr hy.2) (by ring)

theorem tri_cubic (a b c d : ℝ) :
    2 * tri 1 (fun x y z => a + b*(deviationSq x y z)^1 + c*(deviationSq x y z)^2 +
      d*(deviationSq x y z)^3) = a + b*(1/6) + c*(2/45) + d*(29/1890) := by
  have h0 : Nice 1 (fun _ _ _ => a) := continuous_const
  have hn (B : ℝ) (n : ℕ) : Nice 1 (fun x y z => B*(deviationSq x y z)^n) := by
    unfold Nice deviationSq
    fun_prop
  have ha {k l : Field3} (h : Nice 1 k) (h' : Nice 1 l) :
      Nice 1 (fun x y z => k x y z + l x y z) := Continuous.add h h'
  rw [tri_add (ha (ha h0 (hn b 1)) (hn c 2)) (hn d 3),
    tri_add (ha h0 (hn b 1)) (hn c 2),tri_add h0 (hn b 1),tri_const,
    tri_const_mul,tri_const_mul,tri_const_mul]
  linear_combination b*moment1 + c*moment2 + d*moment3

def mean1 (r l : ℝ) := r + l/6
def mean2 (r l : ℝ) := mean1 r l ^ 2 + l^2/60
def mean3 (r l : ℝ) := r^3 + r^2*l/2 + 2*r*l^2/15 + 29*l^3/1890

def correction (C z r l : ℝ) :=
  1 - 2*z*mean1 r l + 30/7*z^2*mean2 r l - C*z^3*mean3 r l

def kappa (r l x y z : ℝ) := r + l * deviationSq x y z

theorem cubic_mean (C z r l : ℝ) :
    2 * tri 1 (fun x y t => cubic C (z * kappa r l x y t)) = correction C z r l := by
  let a := cubic C (z*r)
  let b := -2*z*l + 60/7*z^2*r*l - 3*C*z^3*r^2*l
  let c := 30/7*z^2*l^2 - 3*C*z^3*r*l^2
  let d := -C*z^3*l^3
  have he : (fun x y t => cubic C (z * kappa r l x y t)) =
      (fun x y t => a + b*(deviationSq x y t)^1 + c*(deviationSq x y t)^2 +
        d*(deviationSq x y t)^3) := by
    funext x y t
    unfold kappa a b c d cubic
    ring
  rw [he,tri_cubic]
  unfold a b c d cubic correction mean3 mean2 mean1
  ring

theorem kappa_bounds {x y t r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : x+y+t=1) :
    0 ≤ kappa r l x y t ∧ kappa r l x y t ≤ r + l * (2/3) := by
  unfold kappa deviationSq
  refine ⟨by positivity,add_le_add_right (mul_le_mul_of_nonneg_left ?_ hl) _⟩
  nlinarith [mul_nonneg hx hy,mul_nonneg hx ht,mul_nonneg hy ht,
    congrArg (fun q : ℝ => q^2) hs]

end SpherePacking7.Triple
