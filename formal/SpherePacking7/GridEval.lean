module

public import SpherePacking7.GridLine

/-! Affine precision of the tensor Bernstein basis, including reversed distance indices. -/

@[expose] public noncomputable section

open scoped Classical

namespace SpherePacking7.Net

open Bernstein Packed

theorem eval_affine (n : ℕ) (t a b : ℝ) :
    eval n t (fun i => a+b*i) = a+b*n*t := by
  unfold eval
  induction n generalizing a with
  | zero => rw [cone];simp
  | succ n ih =>
    rw [cone,ih]
    have he : (fun i : ℕ => a + b*(↑(i+1:ℕ):ℝ)) = fun i : ℕ => (a+b)+b*i := by
      funext i;push_cast;ring
    rw [he,ih]
    push_cast
    ring

theorem eval_rev (n : ℕ) (t a b e : ℝ) :
    eval n t (fun i => a+b*(↑(n-i:ℕ):ℝ)+e) = a+b*n*(1-t)+e := by
  have he : eval n t (fun i => a+b*(↑(n-i:ℕ):ℝ)+e) =
      eval n t (fun i => (a+b*n+e)+(-b)*i) := by
    exact cone_congr _ _ fun i hi => by rw [Nat.cast_sub hi];ring
  rw [he,eval_affine];ring

theorem eval_line (l : Line) (d : Dim) (p : Point) :
    tensor d p (fun i j k => (l.atIdx d i j k:ℝ)) = l.atPoint d p := by
  unfold tensor Line.atIdx Line.atPoint
  simp only [Nat.cast_add,Nat.cast_mul]
  have h (a : ℝ) : eval d.x p.x (fun i => a+l.x*(↑(d.x-i:ℕ):ℝ)) =
      a+l.x*d.x*(1-p.x) := by simpa only [add_zero] using eval_rev d.x p.x a l.x 0
  simp_rw [eval_affine,eval_rev]
  have he : ∀ i : ℕ, (l.r:ℝ)+l.x*(↑(d.x-i:ℕ):ℝ)+l.y*d.y*(1-p.y)+l.z*d.z*p.z =
      ((l.r:ℝ)+l.y*d.y*(1-p.y)+l.z*d.z*p.z)+l.x*(↑(d.x-i:ℕ):ℝ) := by intro i;ring
  simp_rw [he,h]
  ring

end SpherePacking7.Net
