module

public import SpherePacking7.FanBeta

/-! Two distinct exit sides meeting below the cutoff share a short endpoint. A whole side is short if both endpoints are short. -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Classical ENNReal RealInnerProductSpace

namespace SpherePacking7.Fan

open Slice

open Exterior

variable {C : Cell} {F : Face C 2} {p : E 2}

namespace Side

variable (s : Side F p)


theorem on_wall (y : E 2) (hy : y ∈ F.region) (he : score p s.val y = 1) :
    ∃ x ∈ Icc s.l s.r, s.point x = y := by
  obtain ⟨w,rfl⟩ := (wall_iff s.ne).mpr he
  obtain ⟨x,rfl⟩ := line.surjective w
  exact ⟨x,(s.seg.mem _).mp hy,rfl⟩

theorem all_below (hp : F.Foot p) (hs : ∀ i, s.Short i) (y : E 2)
    (hy : y ∈ F.region) (he : score p s.val y = 1) : F.radiusSq y < H := by
  obtain ⟨x,⟨hl,hr⟩,rfl⟩ := s.on_wall y hy he
  have ha : s.q false < H := hs false
  have hb : s.q true < H := hs true
  rw [s.vertex hp,show s.tip false = s.l from rfl] at ha
  rw [s.vertex hp,show s.tip true = s.r from rfl] at hb
  rw [hp.sq,s.sq_point]
  rcases le_total x 0 with h|h
  · nlinarith
  · nlinarith

theorem open_strict {x : ℝ} (hx : x ∈ Ioo s.l s.r) (hq : s.face.radiusSq (line x) < 2) :
    s.face.Interior (line x) := by
  have hi : s.face.Interior (line s.m) := (s.seg.apex.foot hq).inside
  have he : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), s.m + t*(x-s.m) ∈ Ioo s.l s.r := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have ht : Continuous (fun t : ℝ => s.m+t*(x-s.m)) := by fun_prop
    exact ht.continuousAt (isOpen_Ioo.mem_nhds (by simpa using hx))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t,hu,hv⟩ := (ht.and he).exists
  have hr : ray (line s.m) (line x) t ∈ s.face.region := by
    rw [← line_ray]
    exact (s.seg.mem _).mpr (Ioo_subset_Icc_self hv)
  refine ⟨(s.seg.mem _).mpr (Ioo_subset_Icc_self hx),fun z hz hn => ?_⟩
  have hm := hi.2 z hz hn
  have hh := s.face.margin_nonneg hr hz
  rw [s.face.margin_affine z (line s.m),score_ray] at hh
  rw [s.face.margin_affine z (line s.m)]
  nlinarith only [hu,hm,hh]

theorem short_of_meet (t : Side F p) (hne : t ≠ s) {y : E 2} (hy : y ∈ F.region)
    (hs : score p s.val y = 1) (ht : score p t.val y = 1)
    (hq : F.radiusSq y < H) : ∃ i, s.Short i := by
  obtain ⟨x,⟨hl,hr⟩,rfl⟩ := s.on_wall y hy hs
  rcases hl.eq_or_lt with rfl|hl
  · exact ⟨false,hq⟩
  rcases hr.eq_or_lt with hx|hr
  · subst x
    exact ⟨true,hq⟩
  have hi := s.open_strict (x:=x) ⟨hl,hr⟩ (lt_trans hq (show H < 2 by norm_num [H]))
  have ha : F.site t.mem ∉ s.face.A := by
    change F.site t.mem ∉ insert (F.site s.mem) F.A
    rw [Finset.mem_insert]
    rintro (he|he)
    · apply hne
      exact Subtype.ext (by rw [← (F.site_prop t.mem).2.2,he,(F.site_prop s.mem).2.2])
    exact F.site_fresh t.mem he
  have hh := hi.2 _ (F.site_mem t.mem) ha
  exact (hh.ne' ((s.face.margin_zero _ _).mpr ((F.site_equal t.mem _).mpr ht))).elim

end Side
end SpherePacking7.Fan
