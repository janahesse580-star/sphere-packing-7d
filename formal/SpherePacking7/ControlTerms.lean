module

public import SpherePacking7.PackedOrder
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

/-! Homogeneous control polynomials in three coordinates. A finite expansion may have repeated exponents. At the same time it represents a real value, a radix evaluation and an upper bound for the sum of the absolute integer coefficients. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

structure Layout where
  d : Dim
  bits : ℕ

def addr (l : Layout) (i : Dim) := loc l.d i.x i.y i.z

def power (l : Layout) (i : Dim) : ℤ := (2:ℤ)^((l.bits+1)*addr l i)

def fitsDim (i d : Dim) := i.x ≤ d.x ∧ i.y ≤ d.y ∧ i.z ≤ d.z

def total (d e : Dim) : Dim := ⟨d.x+e.x,d.y+e.y,d.z+e.z⟩

def null : Dim := ⟨0,0,0⟩

noncomputable def basis1 (n i : ℕ) (t : ℝ) := (1-t)^(n-i) * t^i

noncomputable def basis (d i : Dim) (p : Point) :=
  basis1 d.x i.x p.x * basis1 d.y i.y p.y * basis1 d.z i.z p.z

theorem basis_nonneg {p : Point} (hp : Inside p) (d i : Dim) : 0 ≤ basis d i p := by
  obtain ⟨⟨x,x'⟩,⟨y,y'⟩,z,z'⟩ := hp
  have := sub_nonneg.mpr x'
  have := sub_nonneg.mpr y'
  have := sub_nonneg.mpr z'
  unfold basis basis1
  positivity

theorem basis1_add {i j d e : ℕ} (hi : i ≤ d) (hj : j ≤ e) (x : ℝ) :
    basis1 (d+e) (i+j) x = basis1 d i x * basis1 e j x := by
  unfold basis1
  rw [show d+e-(i+j) = d-i+(e-j) by omega,pow_add,pow_add]
  ring

theorem basis_add {i j d e : Dim} (hi : fitsDim i d) (hj : fitsDim j e) (p : Point) :
    basis (total d e) (total i j) p = basis d i p * basis e j p := by
  unfold basis total
  dsimp only
  rw [basis1_add hi.1 hj.1,basis1_add hi.2.1 hj.2.1,basis1_add hi.2.2 hj.2.2]
  ring

theorem power_add (l : Layout) (i j : Dim) :
    power l (total i j) = power l i * power l j := by
  have h : addr l (total i j) = addr l i + addr l j := by
    simp only [addr,total,loc]
    ring
  rw [power,power,power,h,mul_add,pow_add]

def Terms (l : Layout) (p : Point) (d : Dim) (v : ℤ) (m : ℕ) (y : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (e : ι → Dim) (a : ι → ℤ),
    (∀ i, fitsDim (e i) d) ∧
    (∑ i, (a i).natAbs) ≤ m ∧
    (∑ i, a i * power l (e i)) = v ∧
    (∑ i, (a i:ℝ) * basis d (e i) p) = y

variable {l : Layout} {p : Point} {d e : Dim} {v u : ℤ} {m n : ℕ} {x y : ℝ}

theorem atom (l : Layout) (p : Point) {i d : Dim} (hi : fitsDim i d) (c : ℤ) :
    Terms l p d (c * power l i) c.natAbs (c * basis d i p) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => c,fun _ => hi,?_⟩
  simp

theorem Terms.const (l : Layout) (p : Point) (c : ℤ) :
    Terms l p null c c.natAbs c := by
  simpa [null,power,addr,loc,basis,basis1] using
    atom l p (i:=null) (d:=null) ⟨le_rfl,le_rfl,le_rfl⟩ c

theorem Terms.add (h : Terms l p d v m x) (g : Terms l p d u n y) :
    Terms l p d (v+u) (m+n) (x+y) := by
  obtain ⟨α,_,I,A,hi,hm,hv,hx⟩ := h
  obtain ⟨β,_,J,B,hj,hn,hu,hy⟩ := g
  refine ⟨α ⊕ β,inferInstance,Sum.elim I J,Sum.elim A B,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact hi i
    · exact hj j
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact Nat.add_le_add hm hn
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hv,hu]
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hx,hy]

theorem Terms.smul (h : Terms l p d v m x) (c : ℤ) :
    Terms l p d (c*v) (c.natAbs*m) (c*x) := by
  obtain ⟨α,_,I,A,hi,hm,hv,hx⟩ := h
  refine ⟨α,inferInstance,I,fun i => c*A i,hi,?_,?_,?_⟩
  · simp only [Int.natAbs_mul,← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hm
  · simp only [mul_assoc,← Finset.mul_sum,hv]
  · simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum,hx]

theorem Terms.mul (h : Terms l p d v m x) (g : Terms l p e u n y) :
    Terms l p (total d e) (v*u) (m*n) (x*y) := by
  obtain ⟨α,_,I,A,hi,hm,hv,hx⟩ := h
  obtain ⟨β,_,J,B,hj,hn,hu,hy⟩ := g
  refine ⟨α × β,inferInstance,fun t => total (I t.1) (J t.2),fun t => A t.1 * B t.2,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    exact ⟨Nat.add_le_add (hi i).1 (hj j).1,Nat.add_le_add (hi i).2.1 (hj j).2.1,
      Nat.add_le_add (hi i).2.2 (hj j).2.2⟩
  · simp only [Fintype.sum_prod_type,Int.natAbs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact Nat.mul_le_mul hm hn
  · rw [← hv,← hu,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [power_add];ring
  · rw [← hx,← hy,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul,basis_add (hi i) (hj j)];ring

end SpherePacking7.Control
