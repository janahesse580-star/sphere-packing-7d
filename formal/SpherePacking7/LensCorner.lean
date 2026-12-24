module

public import SpherePacking7.LensPlane
public import SpherePacking7.GridLine

/-! Extension of a comparison at eight vertices to the full box. A free pair of dual variables makes the residual condition affine. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace ENNReal

namespace SpherePacking7.Lens

open Slice Real

open Net

def Window (B : Box) : Prop :=
  2 ≤ B.x.left ∧ 2 ≤ B.y.left ∧ 0 < chord (B.x.right/2) ∧ 0 < chord (B.y.right/2) ∧
  -1 < B.z.left ∧ B.z.right < 1 ∧ B.z.right * B.x.right ≤ 2 ∧ B.z.right * B.y.right ≤ 2

def Pass (M : Model) (l : Net.Line) (d : Dim) (B : Box) (bias factor : ℕ)
    (p : Point) (w : ℝ) :=
  0 < w ∧ l.atPoint d p ≤ bias + (factor:ℝ)*M.support (B.atVal p) w

variable {B : Box} {p : Point} {m : Model} {l : Net.Line} {d : Dim} {b k : ℕ}

theorem ht_range {x a y : ℝ} (hx : 2 ≤ a) (hy : 0 < chord (y/2))
    (h : x ∈ Icc a y) : InRange (x/2) := by
  have hw := hx.trans h.1
  refine ⟨by linarith,?_⟩
  unfold chord at *
  nlinarith [h.2]

theorem below_edge {x y u v : ℝ} (hx : 2 ≤ x) (hh : x ≤ y) (hu : u ≤ v) (h : v*y ≤ 2) :
    u * (x/2) ≤ 1 := by
  rcases le_total v 0 with h₁|h₁
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (hu.trans h₁) (by linarith)) zero_le_one
  nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ x),mul_le_mul_of_nonneg_left hh h₁]

theorem Window.geometry (hw : Window B) (hb : B.Contains p) (hc : 0 < commonAt p) : geometric p := by
  obtain ⟨hx,hy,hx',hy',hz,hz',h₁,h₂⟩ := hw
  have ha := hx.trans hb.1.1
  have he := hy.trans hb.2.1.1
  exact ⟨ht_range hx hx' hb.1,ht_range hy hy' hb.2.1,
    abs_lt.mpr ⟨hz.trans_le hb.2.2.1,hb.2.2.2.trans_lt hz'⟩,
    (below_edge ha hb.1.2 hb.2.2.2 h₁).trans (by linarith),
    (below_edge he hb.2.1.2 hb.2.2.2 h₂).trans (by linarith),hc⟩

theorem mix_lift (p q : Point) (t a b : ℝ) :
    liftPlane (mixPoint p q t) a b = (1-t)*liftPlane p a b + t*liftPlane q a b := by
  simp only [liftPlane,upper,mixPoint]
  ring

theorem mix_support (m : Model) (p q : Point) (t a b : ℝ) :
    m.support (mixPoint p q t) ((1-t)*a+t*b) = (1-t)*m.support p a + t*m.support q b := by
  simp only [Model.support,approximation,mixPoint]
  ring

theorem pass_affine (m : Model) (l : Net.Line) (d : Dim) (B : Box) (b k : ℕ) (u v : ℝ) :
    Vex (fun p => Pass m l d B b k p (liftPlane (B.atVal p) u v)) := by
  intro p q hp hq t ht
  rcases hp with ⟨hp,hp'⟩
  rcases hq with ⟨hq,hq'⟩
  unfold Pass
  rw [Box.mix,mix_lift,mix_support,Net.Line.mix]
  have hx := sub_nonneg.mpr ht.2
  constructor
  · rcases lt_or_eq_of_le ht.1 with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx hp.le) (mul_pos h hq)
    · rw [← h];simpa using hp
  linarith only [mul_le_mul_of_nonneg_left hp' hx,mul_le_mul_of_nonneg_left hq' ht.1]

theorem extend (hv : B.Valid) (hw : Window B) (hm : m.Valid)
    (h : ∀ a x y, Pass m l d B b k (vertex a x y) (commonAt (B.atVal (vertex a x y))))
    (hp : Inside p) : Pass m l d B b k p (commonAt (B.atVal p)) := by
  have hu (q : Point) (hq : Inside q) : |(B.atVal q).z| < 1 := by
    have he := (hv.contains hq).2.2
    exact abs_lt.mpr ⟨lt_of_lt_of_le hw.2.2.2.2.1 he.1,
      lt_of_le_of_lt he.2 hw.2.2.2.2.2.1⟩
  obtain ⟨u,v,he⟩ := attains ((B.atVal p).x/2) ((B.atVal p).y/2) (hu p hp)
  change liftPlane (B.atVal p) u v = commonAt (B.atVal p) at he
  rw [← he]
  refine vertices (pass_affine m l d B b k u v) ?_ hp
  intro a x y
  have hs : commonAt (B.atVal (vertex a x y)) ≤ liftPlane (B.atVal (vertex a x y)) u v :=
    common_le _ _ _ _ (hu _ (vertex_inside a x y))
  exact ⟨(h a x y).1.trans_le hs,(h a x y).2.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm.mono _ hs) (Nat.cast_nonneg _)))⟩

end SpherePacking7.Lens
