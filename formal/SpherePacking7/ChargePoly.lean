module

public import SpherePacking7.RadialBasis

/-! Exact contraction of the singleton charge. The input is the same family of integer matrices used by the positive definiteness proof. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.R140

open Harmonic Schur

open IntPoly

def diagA (i k : Fin 14) : ℤ := scalarSum 15 fun j => A j i k

def linZ (s : Shell) : Coeff := IntPoly.sum 14 fun i =>
  IntPoly.scale (A0 0 i.succ) (phiZ s i)

def quadZ (s : Shell) : Coeff := IntPoly.sum 14 fun i =>
  IntPoly.sum 14 fun k => IntPoly.scale (diagA i k) (mul (phiZ s i) (phiZ s k))

def layerZ (l : Family) : ℤ :=
  let m := width l
  let b := Bplus l
  scalarSum m (fun i => scalarSum m (fun j => b i.succ j.succ)) +
    2 * scalarSum m (fun i => b 0 i.succ) + b 0 0

def offsetZ (s : Shell) : ℤ :=
  (if s = 0 then M0 0 0 else 0) +
    scalarSum 3 (fun l => if s.val ≤ l.val then layerZ l else 0)

def chargeDen : ℤ := 6 * 10^17 * phiDen^2

def chargeZ (s : Shell) : Coeff :=
  IntPoly.add (IntPoly.scale (6*phiDen) (linZ s))
    (IntPoly.add (IntPoly.scale 3 (quadZ s)) [offsetZ s * phiDen^2])

theorem layerZ_value (l : Family) :
    (layerZ l:ℝ) = 6 * R140.scale * layerD l := by
  simp only [layerZ, Int.cast_add,Int.cast_mul,scalarSum_cast,layerD,mean3,anchor_vertex,
    anchorLin,anchorC,L_one,bil,linear,corner,form,tail,row,one_mul,R140.scale]
  push_cast
  ring_nf

theorem offsetZ_value (x : ℝ) :
    (offsetZ (shell x):ℝ) = 6 * R140.scale * (star₁ x + ∑ l, pay₁ l x) := by
  rw [offsetZ,Int.cast_add,Int.cast_ite,scalarSum_cast,mul_add,Finset.mul_sum]
  congr 1
  · unfold star₁ starD localC corner R140.scale
    split <;> push_cast <;> ring
  · apply Finset.sum_congr rfl
    intro l _
    unfold pay₁
    rw [Int.cast_ite]
    split
    · exact layerZ_value l
    · simp

theorem value_linZ (x : ℝ) :
    value (linZ (shell x)) x = (phiDen:ℝ) * R140.scale * radialLin x := by
  simp only [linZ,value_sum,value_scale,value_phiZ,radialLin,linear,phi,row]
  rw [mul_assoc, mul_div_cancel₀ _ scale_pos.ne',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diagA_form (v : Vec 14) :
    (∑ i, ∑ k, (diagA i k:ℝ) * (v i * v k)) = ∑ j, form (A j) v v := by
  simp only [diagA,scalarSum_cast,form,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ j, ∑ k, (A j i k:ℝ) * (v i * v k) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [mul_comm (↑(A _ _ _) : ℝ)]

theorem value_quadZ (x : ℝ) :
    value (quadZ (shell x)) x = (phiDen:ℝ)^2 * R140.scale * K₂ x x 1 := by
  have hone : ∀ j : ℕ, P 7 j 1 = 1 := P_one (by norm_num)
  simp only [quadZ,value_sum,value_scale,value_mul,value_phiZ,K₂,hone,one_mul,bil,← Finset.sum_div]
  rw [mul_assoc,mul_div_cancel₀ _ scale_pos.ne',← diagA_form]
  simp only [Finset.mul_sum,phi]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem chargeDen_pos : 0 < chargeDen := by decide +kernel

theorem value_chargeZ (x : ℝ) : value (chargeZ (shell x)) x = (chargeDen:ℝ) * chargeD x := by
  simp only [chargeZ,value_add,value_scale,value_linZ,value_quadZ,value,Int.cast_mul,
    Int.cast_pow,offsetZ_value,chargeD,baseD,chargeDen,R140.scale]
  push_cast
  ring

end SpherePacking7.R140
