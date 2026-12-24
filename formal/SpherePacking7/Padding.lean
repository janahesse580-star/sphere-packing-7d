module

public import SpherePacking7.ControlWord

/-! Homogenization to a common degree in each of the three variables, including boxes with a zero endpoint. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

def times (n : ℕ) (d : Dim) : Dim := ⟨n*d.x,n*d.y,n*d.z⟩
def join (d e : Dim) : Dim := ⟨max d.x e.x,max d.y e.y,max d.z e.z⟩
def diff (d e : Dim) : Dim := ⟨d.x-e.x,d.y-e.y,d.z-e.z⟩

variable {l : Layout} {p : Point} {d e : Dim} {v : ℤ} {m : ℕ} {x : ℝ}

instance instDecFits (i d : Dim) : Decidable (fitsDim i d) := by
  unfold fitsDim
  infer_instance

theorem Terms.pow (h : Terms l p d v m x) (n : ℕ) :
    Terms l p (times n d) (v^n) (m^n) (x^n) := by
  induction n with
  | zero =>
    simpa [times,null] using Terms.const l p 1
  | succ n ih =>
    have he : times (n+1) d = total (times n d) d := by simp [times,total,add_mul]
    rw [he,pow_succ,pow_succ,pow_succ]
    exact ih.mul h

theorem add_diff (h : fitsDim d e) : total d (diff e d) = e := by
  simp [total,diff,Nat.add_sub_of_le h.1,Nat.add_sub_of_le h.2.1,Nat.add_sub_of_le h.2.2]

theorem join_left (d e : Dim) : fitsDim d (join d e) :=
  ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _⟩
theorem join_right (d e : Dim) : fitsDim e (join d e) :=
  ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _⟩

def radix (l : Layout) (e : Dim) : ℤ := ((1:ℕ) <<< ((l.bits+1)*addr l e))

theorem radix_eq (l : Layout) (e : Dim) : radix l e = power l e := by
  rw [radix,power,Nat.one_shiftLeft]
  push_cast
  rfl

theorem power_null (l : Layout) : power l null = 1 := by simp [power,addr,loc,null]

def dx : Dim := ⟨1,0,0⟩

theorem lerp_x (l : Layout) (p : Point) (a b : ℤ) :
    Terms l p dx (a+b*radix l dx) (a.natAbs + b.natAbs)
      (a*(1-p.x)+b*p.x) := by
  have ha := atom l p (i:=null) (d:=dx) (by decide) a
  have hb := atom l p (i:=dx) (d:=dx) (by decide) b
  rw [radix_eq]
  have h := ha.add hb
  rw [power_null,mul_one] at h
  simpa [basis,basis1,dx,null] using h

theorem one_x (l : Layout) (p : Point) : Terms l p dx (1+radix l dx) 2 1 := by
  simpa using lerp_x l p 1 1

def dy : Dim := ⟨0,1,0⟩

theorem lerp_y (l : Layout) (p : Point) (a b : ℤ) :
    Terms l p dy (a+b*radix l dy) (a.natAbs + b.natAbs)
      (a*(1-p.y)+b*p.y) := by
  have ha := atom l p (i:=null) (d:=dy) (by decide) a
  have hb := atom l p (i:=dy) (d:=dy) (by decide) b
  rw [radix_eq]
  have h := ha.add hb
  rw [power_null,mul_one] at h
  simpa [basis,basis1,dy,null] using h

theorem one_y (l : Layout) (p : Point) : Terms l p dy (1+radix l dy) 2 1 := by
  simpa using lerp_y l p 1 1

def dz : Dim := ⟨0,0,1⟩

theorem lerp_z (l : Layout) (p : Point) (a b : ℤ) :
    Terms l p dz (a+b*radix l dz) (a.natAbs + b.natAbs)
      (a*(1-p.z)+b*p.z) := by
  have ha := atom l p (i:=null) (d:=dz) (by decide) a
  have hb := atom l p (i:=dz) (d:=dz) (by decide) b
  rw [radix_eq]
  have h := ha.add hb
  rw [power_null,mul_one] at h
  simpa [basis,basis1,dz,null] using h

theorem one_z (l : Layout) (p : Point) : Terms l p dz (1+radix l dz) 2 1 := by
  simpa using lerp_z l p 1 1

def pad (l : Layout) (d : Dim) : ℤ :=
  (1+radix l dx)^d.x * (1+radix l dy)^d.y * (1+radix l dz)^d.z

theorem pad_one (l : Layout) (p : Point) (d : Dim) :
    Terms l p d (pad l d) (2^(d.x+d.y+d.z)) 1 := by
  have h := (((one_x l p).pow d.x).mul ((one_y l p).pow d.y)).mul ((one_z l p).pow d.z)
  have he : total (total (times d.x dx) (times d.y dy)) (times d.z dz) = d := by
    simp [total,times,dx,dy,dz]
  rw [he,one_pow,one_pow,one_pow,one_mul,one_mul] at h
  rw [pow_add,pow_add]
  exact h

theorem Terms.lift (h : Terms l p d v m x) (he : fitsDim d e) :
    Terms l p e (v*pad l (diff e d))
      (m*2^((diff e d).x+(diff e d).y+(diff e d).z)) x := by
  have hh := h.mul (pad_one l p (diff e d))
  rwa [add_diff he,mul_one] at hh

end SpherePacking7.Control
