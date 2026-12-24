module

public import SpherePacking7.Period

/-! Saturation on a fixed torus and passage from that case to arbitrary packings. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Classical

namespace SpherePacking7

/-- No unit ball can be added, including by tangency alone. -/
def Saturated (X : Set Space) : Prop := ∀ z : Space, ∃ x ∈ X, dist z x < 2

variable {X Y : Set Space} {a b : ℝ} {z : Space}

theorem IsPacking.union (hX : IsPacking X) (hY : IsPacking Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, 2 ≤ dist x y) : IsPacking (X ∪ Y) := by
  rintro x (hx | hx) y (hy | hy) hne
  · exact hX hx hy hne
  · exact h _ hx _ hy
  · rw [dist_comm]
    exact h _ hy _ hx
  · exact hY hx hy hne

theorem Cubic.union (hX : Cubic a X) (hY : Cubic a Y) : Cubic a (X ∪ Y) := by
  rintro x (hx|hx) k
  · exact Or.inl (hX hx k)
  · exact Or.inr (hY hx k)

theorem singleton_copies_packing (ha : 2 ≤ a) (z : Space) :
    IsPacking (copies a {z}) := by
  rintro x ⟨u,hu,k,rfl⟩ y ⟨v,hv,l,rfl⟩ hne
  rw [mem_singleton_iff] at hu hv
  subst u v
  rw [dist_add_left]
  exact ha.trans (step_separated (by linarith : 0 ≤ a) (by
    intro he
    exact hne (by rw [he])))

theorem Cubic.add_orbit (h : Cubic a X) (hX : IsPacking X) (ha : 2 ≤ a)
    (hz : ∀ x ∈ X, 2 ≤ dist z x) : IsPacking (X ∪ copies a {z}) := by
  refine hX.union (singleton_copies_packing ha z) ?_
  rintro x hx y ⟨u,hu,k,rfl⟩
  rw [mem_singleton_iff] at hu
  subst u
  have ht := hz _ (h hx (-k))
  rw [step_neg, ← sub_eq_add_neg] at ht
  rw [dist_comm, ← dist_sub_right _ _ (step a k), add_sub_cancel_right]
  exact ht

theorem inCube_mono (hX : IsPacking X) (hY : IsPacking Y) (h : X ⊆ Y)
    (c : Space) (ha : 0 ≤ a) : inCube hX c ha ⊆ inCube hY c ha := by
  intro x hx
  obtain ⟨hx',hxc⟩ := (mem_inCube _ _ _).mp hx
  exact (mem_inCube _ _ _).mpr ⟨h hx',hxc⟩

/-- The centre density bound used to obtain a maximum is just the trivial
covered-volume bound of one. -/
theorem Cubic.card_bounded (h : Cubic a X) (hX : IsPacking X) (ha : 0 < a) :
    ((inCube hX 0 ha.le).card : ℝ) ≤ a^7 / V := by
  have hle := upperDensity_le_one X
  rw [h.density hX ha 0, div_le_iff₀ (pow_pos ha 7), one_mul] at hle
  exact (le_div_iff₀ V_pos).mpr hle

theorem exists_saturated_extension (ha : 2 ≤ a) (h : Cubic a X) (hX : IsPacking X) :
    ∃ Y : Set Space, X ⊆ Y ∧ Cubic a Y ∧ IsPacking Y ∧ Saturated Y := by
  have ha' : 0 < a := by linarith
  let A : Set ℕ := {n | ∃ Y : Set Space, X ⊆ Y ∧ Cubic a Y ∧
    ∃ hY : IsPacking Y, (inCube hY 0 ha'.le).card = n}
  have hne : A.Nonempty := ⟨_,X,Subset.rfl,h,hX,rfl⟩
  have hb : BddAbove A := by
    obtain ⟨m,hm⟩ := exists_nat_gt (a^7 / V)
    refine ⟨m,?_⟩
    rintro n ⟨Y,_,hp,hY,rfl⟩
    exact (Nat.cast_le (α := ℝ)).mp ((hp.card_bounded hY ha').trans hm.le)
  obtain ⟨Y,hXY,hp,hY,hc⟩ := Nat.sSup_mem hne hb
  refine ⟨Y,hXY,hp,hY,?_⟩
  intro w
  by_contra! hw
  have hw' : w ∉ Y := by
    intro hy
    have t := hw w hy
    norm_num at t
  let Z := Y ∪ copies a {w}
  have hpZ : Cubic a Z := hp.union (copies_cubic _ _)
  have hZ : IsPacking Z := hp.add_orbit hY ha hw
  have hyz : Y ⊆ Z := subset_union_left
  have hzc : (inCube hZ 0 ha'.le).card ∈ A :=
    ⟨Z,hXY.trans hyz,hpZ,hZ,rfl⟩
  have hlt : inCube hY 0 ha'.le ⊂ inCube hZ 0 ha'.le := by
    refine ⟨inCube_mono hY hZ hyz _ _,?_⟩
    intro hg
    have hzw : w ∈ Z := Or.inr (subset_copies _ _ (mem_singleton w))
    have hwZ : wrap 0 a w ∈ inCube hZ 0 ha'.le :=
      (mem_inCube _ _ _).mpr ⟨hpZ.wrap_in hzw _,wrap_mem _ ha' _⟩
    exact hw' (hp.of_same (same_wrap 0 a w).symm ((mem_inCube _ _ _).mp (hg hwZ)).1)
  have himp := Finset.card_lt_card hlt
  rw [hc] at himp
  exact (le_csSup hb hzc).not_gt himp

/-- Different copies of the cutout differ in some coordinate by more than 2. -/
theorem padded_copies_packing (hX : IsPacking X) (c : Space) (hb : 0 < b) :
    IsPacking (copies (b+2) (X ∩ cube c b)) := by
  rintro x ⟨u,⟨hu,huc⟩,k,rfl⟩ y ⟨v,⟨hv,hvc⟩,l,rfl⟩ hne
  by_cases hkl : k = l
  · subst l
    rw [dist_add_right]
    exact hX hu hv (by intro he; exact hne (by rw [he]))
  obtain ⟨i,hi⟩ := grid_ne (sub_ne_zero.mpr hkl)
  have hlen := step_size (by linarith : 0 ≤ b+2) (k-l) hi
  rw [step_sub,PiLp.sub_apply] at hlen
  have hd := diff_lt_of_mem_cube huc hvc i
  refine le_trans ?_ (coord_dist_le _ _ i)
  simp only [PiLp.add_apply]
  by_contra! hbad
  have h1 := abs_lt.mp hbad
  have h2 := abs_lt.mp hd
  exact hlen.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Cut, repeat and saturate. The only hypothesis used about the periodic
bound concerns saturated packings with periods strictly greater than four. -/
theorem arbitrary_of_saturated_cubic {W : ℝ}
    (hp : ∀ (a : ℝ), 4 < a → ∀ Y : Set Space, IsPacking Y → Cubic a Y →
      Saturated Y → upperDensity Y ≤ W)
    (hX : IsPacking X) : upperDensity X ≤ W := by
  apply density_le_of_padded_cubes hX
  intro b hb c
  have hb' : 0 < b := by linarith
  have ha : 0 < b+2 := by linarith
  obtain ⟨Y,hsub,hper,hY,hsat⟩ :=
    exists_saturated_extension (by linarith : 2 ≤ b+2)
      (copies_cubic _ _) (padded_copies_packing hX c hb')
  have hW := hp (b+2) (by linarith) Y hY hper hsat
  rw [hper.density hY ha c, div_le_iff₀ (pow_pos ha 7)] at hW
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
    V_pos.le) hW
  intro x hx
  obtain ⟨hxX,hxc⟩ := (mem_inCube _ _ _).mp hx
  refine (mem_inCube _ _ _).mpr ⟨hsub (subset_copies _ _ ⟨hxX,hxc⟩),?_⟩
  intro i
  obtain ⟨hl,hr⟩ := mem_cube.mp hxc i
  exact ⟨hl,by linarith⟩

end SpherePacking7
