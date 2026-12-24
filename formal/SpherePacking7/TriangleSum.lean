module

public import SpherePacking7.TriangleData

/-! Cross-boundary cancellation by rotating a marked triangle, then reducing its new anchor modulo the period lattice. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal Pointwise

namespace SpherePacking7

variable {X : Set Space} {a : ℝ} {x y z : Space}

theorem nb_reverse (hX : IsPacking X) (hx : x ∈ X) (hy : y ∈ nb hX x) :
    x ∈ nb hX y := by
  obtain ⟨_,hne,hlt⟩ := (mem_nb hX).mp hy
  exact (mem_nb hX).mpr ⟨hx,hne.symm,by rwa [dist_comm]⟩

/-- Unordered neighbour pairs are represented by the two orders with weight one half. -/
def Hcost (hX : IsPacking X) (x : Space) : ℝ :=
  (∑ p ∈ (nb hX x).offDiag, triH x p.1 p.2) / 2

namespace Marked

abbrev Triangle := Σ _ : Space, Space × Space

def linked (hX : IsPacking X) (x : Space) :=
  (nb hX x).offDiag.filter fun p => p.2 ∈ nb hX p.1

def triangles (hX : IsPacking X) (ha : 0 < a) : Finset Triangle :=
  (inCube hX 0 ha.le).sigma (linked hX)

theorem linked_sum (hX : IsPacking X) (x : Space) :
    ∑ p ∈ linked hX x, triH x p.1 p.2 = ∑ p ∈ (nb hX x).offDiag, triH x p.1 p.2 := by
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro p hp hn
  obtain ⟨_,hz,hne⟩ := Finset.mem_offDiag.mp hp
  refine triH_far (le_of_not_gt fun ht => hn ?_)
  exact Finset.mem_filter.mpr ⟨hp,(mem_nb hX).mpr ⟨((mem_nb hX).mp hz).1,hne,ht⟩⟩

theorem mem_triangles (hX : IsPacking X) (ha : 0 < a) :
    (⟨x,y,z⟩ : Triangle) ∈ triangles hX ha ↔
      x ∈ inCube hX 0 ha.le ∧ y ∈ nb hX x ∧ z ∈ nb hX x ∧ z ∈ nb hX y := by
  simp only [triangles,linked,Finset.mem_sigma,Finset.mem_filter,Finset.mem_offDiag]
  exact ⟨fun ⟨h,⟨a',b',_⟩,c⟩ => ⟨h,a',b',c⟩,
    fun ⟨h,a',b',c⟩ => ⟨h,⟨a',b',((mem_nb hX).mp c).2.1⟩,c⟩⟩

def shift (a : ℝ) (y : Space) : periods a :=
  (periods.translate (same_wrap 0 a y)).choose

theorem shift_eq (a : ℝ) (y : Space) : shift a y +ᵥ y = wrap 0 a y :=
  (periods.translate (same_wrap 0 a y)).choose_spec

def turn (a : ℝ) (p : Triangle) : Triangle :=
  let g := shift a p.2.1
  ⟨g +ᵥ p.2.1,g +ᵥ p.2.2,g +ᵥ p.1⟩

theorem turn_closed (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) :
    MapsTo (turn a) ↑(triangles hX ha) ↑(triangles hX ha) := by
  rintro ⟨x,y,z⟩ hp
  obtain ⟨hx,hy,hz,hyz⟩ := (mem_triangles hX ha).mp hp
  have hx' := ((mem_inCube hX _ _).mp hx).1
  have hy' := ((mem_nb hX).mp hy).1
  refine (mem_triangles hX ha).mpr ⟨?_,near_translate hX hc hyz _,
    near_translate hX hc (nb_reverse hX hx' hy) _,near_translate hX hc (nb_reverse hX hx' hz) _⟩
  change shift a y +ᵥ y ∈ inCube hX 0 ha.le
  rw [shift_eq,mem_inCube]
  exact ⟨hc.wrap_in hy' _,wrap_mem _ ha y⟩

theorem turn_inj (hX : IsPacking X) (ha : 0 < a) :
    InjOn (turn a) ↑(triangles hX ha) := by
  rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' he
  have hx := ((mem_inCube hX _ _).mp ((mem_triangles hX ha).mp h).1).2
  have hu := ((mem_inCube hX _ _).mp ((mem_triangles hX ha).mp h').1).2
  have h1 : shift a y +ᵥ y = shift a v +ᵥ v := congrArg Sigma.fst he
  have h2 : shift a y +ᵥ z = shift a v +ᵥ w := congrArg (fun p : Triangle => p.2.1) he
  have h3 : shift a y +ᵥ x = shift a v +ᵥ u := congrArg (fun p : Triangle => p.2.2) he
  have hg := periods.eq_of_reps ha (shift a y) (shift a v) hx hu h3
  rw [hg] at h1 h2 h3
  have ex : x = u := add_left_cancel h3
  have ey : y = v := add_left_cancel h1
  have ez : z = w := add_left_cancel h2
  rw [ex,ey,ez]

theorem turn_sum (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) (f : Triangle → ℝ) :
    ∑ p ∈ triangles hX ha, f (turn a p) = ∑ p ∈ triangles hX ha, f p := by
  have hm := turn_closed hX ha hc
  have hi := turn_inj hX ha
  have hs := Finset.surjOn_of_injOn_of_card_le (turn a) hm hi le_rfl
  refine Finset.sum_bij (fun p _ => turn a p) (fun _ hp => hm hp)
    (fun _ hp _ hq he => hi hp hq he) ?_ (fun _ _ => rfl)
  intro q hq
  obtain ⟨p,hp,he⟩ := hs hq
  exact ⟨p,hp,he⟩

def H₀ (p : Triangle) := triH p.1 p.2.1 p.2.2
def H₁ (p : Triangle) := triH p.2.1 p.2.2 p.1
def H₂ (p : Triangle) := triH p.2.2 p.1 p.2.1

theorem H_turn (a : ℝ) (p : Triangle) : H₀ (turn a p) = H₁ p ∧ H₁ (turn a p) = H₂ p :=
  ⟨triH_translate (shift a p.2.1).val _ _ _,triH_translate (shift a p.2.1).val _ _ _⟩

theorem cancellation (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) :
    ∑ p ∈ triangles hX ha, H₀ p = 0 := by
  have e1 := turn_sum hX ha hc H₀
  have e2 := turn_sum hX ha hc H₁
  simp only [fun p => (H_turn a p).1] at e1
  simp only [fun p => (H_turn a p).2] at e2
  have he : ∑ p ∈ triangles hX ha, (H₀ p + H₂ p + H₁ p) = 0 :=
    Finset.sum_eq_zero fun _ _ => triH_cancel _ _ _
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at he
  linarith

end Marked

theorem sum_Hcost (hX : IsPacking X) (ha : 0 < a) (hc : Cubic a X) :
    ∑ x ∈ inCube hX 0 ha.le, Hcost hX x = 0 := by
  have he := Marked.cancellation hX ha hc
  rw [Marked.triangles, Finset.sum_sigma] at he
  simp only [Marked.H₀,Marked.linked_sum] at he
  simp only [Hcost,← Finset.sum_div,he,zero_div]

end SpherePacking7
