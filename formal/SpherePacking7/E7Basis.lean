module

public import SpherePacking7.E7Rows

/-! The seven simple roots are a real basis. Their integral span coincides with the binary Construction A model. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

namespace SpherePacking7.E7


def realVec (g : Grid) : Space := WithLp.toLp 2 fun j => (g j : ℝ)
def root (i : Axis) := realVec (rows i)

theorem pairing (g h : Grid) : ⟪realVec g, realVec h⟫ = ((∑ k, g k*h k : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change ⟪(g i : ℝ), (h i : ℝ)⟫ = _
  simp [RCLike.inner_apply,mul_comm]

theorem gram (i j : Axis) : ⟪root i, root j⟫ = 2 * (cartan i j : ℝ) := by
  rw [root,root,pairing,gram_z]
  push_cast
  rfl

theorem duality (i j : Axis) :
    ⟪root i, realVec (fun k => twiceInv k j)⟫ = if i = j then 2 else 0 := by
  rw [root,pairing,rows_inv]
  split <;> norm_num

theorem independent : LinearIndependent ℝ root := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  have he := congrArg (fun z : Space => ⟪z,realVec (fun k => twiceInv k j)⟫) h
  simp only [sum_inner,real_inner_smul_left,duality,inner_zero_left,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  linarith

def basis : Module.Basis Axis ℝ Space :=
  basisOfLinearIndependentOfCardEqFinrank independent (by simp [Space,Axis])

theorem basis_eq : ⇑basis = root :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

theorem root_in (i : Axis) : root i ∈ lattice := by
  rw [mem_lattice]
  have he : root i = mark (parity i) + step 2 (fun j => rows i j / 2) := by
    ext j
    have hh := rows_mod_two i j
    have hw : rows i j = (symbol (parity i) j : ℤ) + rows i j / 2 * 2 := by omega
    change (rows i j : ℝ) = _
    rw [PiLp.add_apply,mark_apply,step_apply]
    exact_mod_cast hw
  rw [he]
  apply generated

theorem span_mem (c : Grid) : (∑ i, c i • root i) ∈ points := by
  rw [← mem_lattice]
  exact lattice.sum_mem fun i _ => lattice.zsmul_mem (root_in i) (c i)

theorem span_at (c : Grid) (k : Axis) :
    (∑ i, c i • root i : Space) k = ((∑ i, c i * rows i k : ℤ) : ℝ) := by
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.smul_apply,zsmul_eq_mul]
  rfl

def coordinates (u : Word) (k : Grid) : Grid :=
  fun j => markIndex u j + ∑ i : Axis, k i * twiceInv i j

theorem coordinates_spec (u : Word) (k : Grid) (l : Axis) :
    ∑ j, coordinates u k j * rows j l = (symbol u l : ℤ)+k l*2 := by
  simp only [coordinates,add_mul,Finset.sum_add_distrib,mark_index]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,inv_rows,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem integral_span : points = Set.range (fun c : Grid => ∑ i, c i • root i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,k,rfl⟩ := unpack hx
    refine ⟨coordinates u k,?_⟩
    ext l
    rw [span_at,coordinates_spec,PiLp.add_apply,mark_apply,step_apply]
    push_cast
    rfl
  rintro ⟨c,rfl⟩
  exact span_mem c

end SpherePacking7.E7
