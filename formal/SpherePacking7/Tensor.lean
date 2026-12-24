module

public import SpherePacking7.SplitBound

/-! Tensor Bernstein nets use the last coordinate as fastest index. Layout identities let any of the three coordinates be evaluated first. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

structure Dim where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

inductive Axis
  | first | second | third
  deriving DecidableEq

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Inside (p : Point) :=
  p.x ∈ Set.Icc (0:ℝ) 1 ∧ p.y ∈ Set.Icc (0:ℝ) 1 ∧ p.z ∈ Set.Icc (0:ℝ) 1

def size (d : Dim) := (d.x+1)*(d.y+1)*(d.z+1)
def loc (d : Dim) (i j k : ℕ) := (d.z+1)*((d.y+1)*i+j)+k

theorem loc_lt {d : Dim} {i j k : ℕ} (hi : i ≤ d.x) (hj : j ≤ d.y) (hk : k ≤ d.z) :
    loc d i j k < size d := by
  have he : (d.y+1)*i+j < (d.x+1)*(d.y+1) := by
    nlinarith [Nat.mul_le_mul_left (d.y+1) hi]
  unfold loc size
  exact lt_of_lt_of_le (by omega : (d.z+1)*((d.y+1)*i+j)+k < (d.z+1)*((d.y+1)*i+j)+(d.z+1))
    (by rw [← Nat.mul_succ,mul_comm ((d.x+1)*(d.y+1))];exact Nat.mul_le_mul_left _ he)

abbrev Grid3 := ℕ → ℕ → ℕ → ℝ

noncomputable def tensor (d : Dim) (p : Point) (f : Grid3) :=
  eval d.x p.x fun i => eval d.y p.y fun j => eval d.z p.z (f i j)

noncomputable def val (d : Dim) (b m : ℕ) (p : Point) :=
  tensor d p (fun i j k => entry b m (loc d i j k))

theorem tensor_const (d : Dim) (p : Point) (c : ℝ) :
    tensor d p (fun _ _ _ => c) = c := by simp only [tensor,eval_const]

theorem tensor_lin (d : Dim) (p : Point) (a b : ℝ) (f g : Grid3) :
    tensor d p (fun i j k => a * f i j k + b * g i j k) =
      a*tensor d p f + b*tensor d p g := by simp only [tensor,eval,cone_lin]

theorem tensor_mono {d : Dim} {p : Point} (h : Inside p) {f g : Grid3}
    (hf : ∀ i ≤ d.x, ∀ j ≤ d.y, ∀ k ≤ d.z, f i j k ≤ g i j k) :
    tensor d p f ≤ tensor d p g :=
  eval_mono h.1 fun i hi => eval_mono h.2.1 fun j hj => eval_mono h.2.2 (hf i hi j hj)

theorem eval_swap (n m : ℕ) (a b : ℝ) (f : ℕ → Row) :
    eval n a (fun i => eval m b (f i)) = eval m b (fun j => eval n a (fun i => f i j)) :=
  cone_swap _ _ _ _ _ _ _

theorem val_first (d : Dim) (b m : ℕ) (p : Point) :
    val d b m p = eval d.y p.y (fun j => eval d.z p.z
      (fun k => eval d.x p.x (Packed.line b ((d.y+1)*(d.z+1)) d.x 0 ((d.z+1)*j+k) m))) := by
  unfold val tensor
  rw [eval_swap d.x d.y p.x p.y (fun i j =>
    eval d.z p.z (fun k => entry b m (loc d i j k)))]
  apply congrArg (eval d.y p.y)
  funext j
  rw [eval_swap d.x d.z p.x p.z (fun i k => entry b m (loc d i j k))]
  apply congrArg (eval d.z p.z)
  funext k
  apply congrArg (eval d.x p.x)
  funext i
  unfold Packed.line loc index
  congr 1
  ring

theorem val_second (d : Dim) (b m : ℕ) (p : Point) :
    val d b m p = eval d.x p.x (fun i => eval d.z p.z
      (fun k => eval d.y p.y (Packed.line b (d.z+1) d.y i k m))) := by
  unfold val tensor
  apply congrArg (eval d.x p.x)
  funext i
  rw [eval_swap d.y d.z p.y p.z (fun j k => entry b m (loc d i j k))]
  apply congrArg (eval d.z p.z)
  funext k
  apply congrArg (eval d.y p.y)
  funext j
  unfold Packed.line loc index
  congr 1
  ring

theorem val_third (d : Dim) (b m : ℕ) (p : Point) :
    val d b m p = eval d.x p.x (fun i => eval d.y p.y
      (fun j => eval d.z p.z (Packed.line b 1 d.z ((d.y+1)*i+j) 0 m))) := by
  unfold val tensor
  apply congrArg (eval d.x p.x)
  funext i
  apply congrArg (eval d.y p.y)
  funext j
  apply congrArg (eval d.z p.z)
  funext k
  simp [Packed.line,loc,index]

end SpherePacking7.Net
