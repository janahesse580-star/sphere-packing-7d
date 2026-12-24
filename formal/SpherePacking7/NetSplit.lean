module

public import SpherePacking7.Tensor

/-! Certified dyadic subdivision of a tensor along any coordinate. Both half boxes contain their common face. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

def stride (d : Dim) : Axis → ℕ
  | .first => (d.y+1)*(d.z+1)
  | .second => d.z+1
  | .third => 1

def degree (d : Dim) : Axis → ℕ
  | .first => d.x
  | .second => d.y
  | .third => d.z

def blocks (d : Dim) : Axis → ℕ
  | .first => 1
  | .second => d.x+1
  | .third => (d.x+1)*(d.y+1)

def halves (d : Dim) (b : ℕ) (a : Axis) (m : ℕ) :=
  Packed.split b (stride d a) (degree d a) (blocks d a) m

def side (pair : ℕ × ℕ) (q : Bool) := if q then pair.2 else pair.1

noncomputable def sub (q : Bool) (t : ℝ) := if q then (1+t)/2 else t/2

noncomputable def pull (q : Bool) (p : Point) : Axis → Point
  | .first => ⟨sub q p.x,p.y,p.z⟩
  | .second => ⟨p.x,sub q p.y,p.z⟩
  | .third => ⟨p.x,p.y,sub q p.z⟩

variable {b m : ℕ} {p : Point}

theorem side_tame (hm : Tame b m) (d : Dim) (a : Axis) (q : Bool) :
    Tame b (side (halves d b a m) q) := by
  have h := chop_tame hm (stride d a) (degree d a) (blocks d a) (degree d a)
  cases q
  · exact h.1
  · exact h.2

theorem line_bound (hm : Tame b m) {s j i r : ℕ} (hj : j < s) (hi : i < r)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (q : Bool) :
    eval n (sub q t) (Packed.line b s n i j m) ≤
      eval n t (Packed.line b s n i j (side (Packed.split b s n r m) q)) := by
  cases q
  · exact split_left hm hj hi ht n
  · exact split_right hm hj hi ht n

theorem subdivision (hm : Tame b m) (hp : Inside p) (d : Dim) (a : Axis) (q : Bool) :
    val d b m (pull q p a) ≤ val d b (side (halves d b a m) q) p := by
  cases a with
  | first =>
    rw [val_first,val_first]
    refine eval_mono hp.2.1 fun j hj => eval_mono hp.2.2 fun k hk => ?_
    have h : (d.z+1)*j+k < (d.y+1)*(d.z+1) := by
      nlinarith [Nat.mul_le_mul_left (d.z+1) hj]
    exact line_bound hm h (by decide : 0 < 1) hp.1 _ q
  | second =>
    rw [val_second,val_second]
    refine eval_mono hp.1 fun i hi => eval_mono hp.2.2 fun k hk => ?_
    exact line_bound hm (Nat.lt_succ_of_le hk) (Nat.lt_succ_of_le hi) hp.2.1 _ q
  | third =>
    rw [val_third,val_third]
    refine eval_mono hp.1 fun i hi => eval_mono hp.2.1 fun j hj => ?_
    have h : (d.y+1)*i+j < (d.x+1)*(d.y+1) := by
      nlinarith [Nat.mul_le_mul_left (d.y+1) hi]
    exact line_bound hm (by decide : 0 < 1) h hp.2.2 _ q

theorem cover_unit {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q y, y ∈ Set.Icc (0:ℝ) 1 ∧ t = sub q y := by
  by_cases ht : t ≤ 1/2
  · exact ⟨false,2*t,⟨by linarith [h.1],by linarith⟩,by simp [sub]⟩
  exact ⟨true,2*t-1,⟨by linarith,by linarith [h.2]⟩,by simp [sub]⟩

theorem cover_cube (hp : Inside p) (a : Axis) : ∃ q y, Inside y ∧ p = pull q y a := by
  cases a with
  | first =>
    obtain ⟨q,t,ht,he⟩ := cover_unit hp.1
    exact ⟨q,⟨t,p.y,p.z⟩,⟨ht,hp.2⟩,by simp [pull,← he]⟩
  | second =>
    obtain ⟨q,t,ht,he⟩ := cover_unit hp.2.1
    exact ⟨q,⟨p.x,t,p.z⟩,⟨hp.1,ht,hp.2.2⟩,by simp [pull,← he]⟩
  | third =>
    obtain ⟨q,t,ht,he⟩ := cover_unit hp.2.2
    exact ⟨q,⟨p.x,p.y,t⟩,⟨hp.1,hp.2.1,ht⟩,by simp [pull,← he]⟩

end SpherePacking7.Net
