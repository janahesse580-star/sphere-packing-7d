module

public import SpherePacking7.CodeBound

/-! Four exact polynomial certificates. Generated coefficients are untrusted
inputs. Expansion, positivity, signs and integer cutoffs are all proved here. -/

@[expose] public noncomputable section

open Set
open scoped Classical
namespace SpherePacking7
open Harmonic

namespace Code

def poly₁ (u : ℝ) := (u - (1 - 2/E₁^2)) * (1+u) * (u - (-54523:ℝ)/100000)^2 * (u - (-2916:ℝ)/100000)^2

set_option maxHeartbeats 3500000 in
theorem pos₁ : Positive (fun u => poly₁ u - (2019600650322260286951589/116078221875000000000000000:ℝ)) := by
  have he : (fun u => poly₁ u - (2019600650322260286951589/116078221875000000000000000:ℝ)) =
      (fun u => (189113904512390167433/1658260312500000000000:ℝ) * P 7 1 u +
      (162638780336755116754769781/503005628125000000000000000:ℝ) * P 7 2 u +
      (231865857678025354969/391952437500000000000:ℝ) * P 7 3 u +
      (2300676087822457/3316520625000000:ℝ) * P 7 4 u +
      (39708745917/71857946875:ℝ) * P 7 5 u +
      (32/143:ℝ) * P 7 6 u) := by
    funext u
    norm_num [poly₁, E₁, P, gegen, c, d]
    ring
  rw [he]
  exact ((((((positive_P 1).scale (show (0:ℝ) ≤ 189113904512390167433/1658260312500000000000 by norm_num)).add
    ((positive_P 2).scale (show (0:ℝ) ≤ 162638780336755116754769781/503005628125000000000000000 by norm_num))).add
    ((positive_P 3).scale (show (0:ℝ) ≤ 231865857678025354969/391952437500000000000 by norm_num))).add
    ((positive_P 4).scale (show (0:ℝ) ≤ 2300676087822457/3316520625000000 by norm_num))).add
    ((positive_P 5).scale (show (0:ℝ) ≤ 39708745917/71857946875 by norm_num))).add
    ((positive_P 6).scale (show (0:ℝ) ≤ 32/143 by norm_num))

theorem sign₁ (u : ℝ) (lo : -1 ≤ u) (hi : u ≤ 1 - 2/E₁^2) : poly₁ u ≤ 0 :=
  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by linarith : 0 ≤ 1+u))
      (sq_nonneg _))
      (sq_nonneg _))

theorem count₁ {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (near hX x E₁).card ≤ 144 :=
  count (c:=2019600650322260286951589/116078221875000000000000000) (f:=poly₁) (by norm_num [E₁, E₄]) (by norm_num)
    pos₁ sign₁ (by norm_num [poly₁, E₁]) hX hx

def poly₂ (u : ℝ) := (u - (1 - 2/E₂^2)) * (u - (-77269:ℝ)/100000)^2 * (u - (-39350:ℝ)/100000)^2 * (u - (8536:ℝ)/100000)^2

set_option maxHeartbeats 3500000 in
theorem pos₂ : Positive (fun u => poly₂ u - (167349004494733591707981255481/16529493750000000000000000000000:ℝ)) := by
  have he : (fun u => poly₂ u - (167349004494733591707981255481/16529493750000000000000000000000:ℝ)) =
      (fun u => (1986230646567932322911981478821/30697631250000000000000000000000:ℝ) * P 7 1 u +
      (7018882600498635428124344307/35813903125000000000000000000:ℝ) * P 7 2 u +
      (2161905210936007445863093/5581387500000000000000000:ℝ) * P 7 3 u +
      (3148864460271452561/5903390625000000000:ℝ) * P 7 4 u +
      (9312496898616279/17395324375000000:ℝ) * P 7 5 u +
      (1829984534/5116271875:ℝ) * P 7 6 u +
      (32/221:ℝ) * P 7 7 u) := by
    funext u
    norm_num [poly₂, E₂, P, gegen, c, d]
    ring
  rw [he]
  exact (((((((positive_P 1).scale (show (0:ℝ) ≤ 1986230646567932322911981478821/30697631250000000000000000000000 by norm_num)).add
    ((positive_P 2).scale (show (0:ℝ) ≤ 7018882600498635428124344307/35813903125000000000000000000 by norm_num))).add
    ((positive_P 3).scale (show (0:ℝ) ≤ 2161905210936007445863093/5581387500000000000000000 by norm_num))).add
    ((positive_P 4).scale (show (0:ℝ) ≤ 3148864460271452561/5903390625000000000 by norm_num))).add
    ((positive_P 5).scale (show (0:ℝ) ≤ 9312496898616279/17395324375000000 by norm_num))).add
    ((positive_P 6).scale (show (0:ℝ) ≤ 1829984534/5116271875 by norm_num))).add
    ((positive_P 7).scale (show (0:ℝ) ≤ 32/221 by norm_num))

theorem sign₂ (u : ℝ) (_lo : -1 ≤ u) (hi : u ≤ 1 - 2/E₂^2) : poly₂ u ≤ 0 :=
  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi)
      (sq_nonneg _))
      (sq_nonneg _))
      (sq_nonneg _))

theorem count₂ {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (near hX x E₂).card ≤ 220 :=
  count (c:=167349004494733591707981255481/16529493750000000000000000000000) (f:=poly₂) (by norm_num [E₂, E₄]) (by norm_num)
    pos₂ sign₂ (by norm_num [poly₂, E₂]) hX hx

def poly₃ (u : ℝ) := (u - (1 - 2/E₃^2)) * (1+u) * (u - (-64192:ℝ)/100000)^2 * (u - (-22814:ℝ)/100000)^2 * (u - (22405:ℝ)/100000)^2

set_option maxHeartbeats 3500000 in
theorem pos₃ : Positive (fun u => poly₃ u - (13851603513523255642228801411357/3252873647460937500000000000000000:ℝ)) := by
  have he : (fun u => poly₃ u - (13851603513523255642228801411357/3252873647460937500000000000000000:ℝ)) =
      (fun u => (5515546257716296080348771983/185878494140625000000000000000:ℝ) * P 7 1 u +
      (882212401804131699660158811093/9267446289062500000000000000000:ℝ) * P 7 2 u +
      (3552832834855052508802564643/16898044921875000000000000000:ℝ) * P 7 3 u +
      (64045996539786678009498137/194457501562500000000000000:ℝ) * P 7 4 u +
      (377963543132721413391/936276859375000000000:ℝ) * P 7 5 u +
      (5254391655507211/14488990312500000:ℝ) * P 7 6 u +
      (36662300882/153208940625:ℝ) * P 7 7 u +
      (384/4199:ℝ) * P 7 8 u) := by
    funext u
    norm_num [poly₃, E₃, P, gegen, c, d]
    ring
  rw [he]
  exact ((((((((positive_P 1).scale (show (0:ℝ) ≤ 5515546257716296080348771983/185878494140625000000000000000 by norm_num)).add
    ((positive_P 2).scale (show (0:ℝ) ≤ 882212401804131699660158811093/9267446289062500000000000000000 by norm_num))).add
    ((positive_P 3).scale (show (0:ℝ) ≤ 3552832834855052508802564643/16898044921875000000000000000 by norm_num))).add
    ((positive_P 4).scale (show (0:ℝ) ≤ 64045996539786678009498137/194457501562500000000000000 by norm_num))).add
    ((positive_P 5).scale (show (0:ℝ) ≤ 377963543132721413391/936276859375000000000 by norm_num))).add
    ((positive_P 6).scale (show (0:ℝ) ≤ 5254391655507211/14488990312500000 by norm_num))).add
    ((positive_P 7).scale (show (0:ℝ) ≤ 36662300882/153208940625 by norm_num))).add
    ((positive_P 8).scale (show (0:ℝ) ≤ 384/4199 by norm_num))

theorem sign₃ (u : ℝ) (lo : -1 ≤ u) (hi : u ≤ 1 - 2/E₃^2) : poly₃ u ≤ 0 :=
  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by linarith : 0 ≤ 1+u))
      (sq_nonneg _))
      (sq_nonneg _))
      (sq_nonneg _))

theorem count₃ {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (near hX x E₃).card ≤ 414 :=
  count (c:=13851603513523255642228801411357/3252873647460937500000000000000000) (f:=poly₃) (by norm_num [E₃, E₄]) (by norm_num)
    pos₃ sign₃ (by norm_num [poly₃, E₃]) hX hx

def poly₄ (u : ℝ) := (u - (1 - 2/E₄^2)) * (1+u) * (u - (-64192:ℝ)/100000)^2 * (u - (-22814:ℝ)/100000)^2 * (u - (22405:ℝ)/100000)^2

set_option maxHeartbeats 3500000 in
theorem pos₄ : Positive (fun u => poly₄ u - (590501972785491602055790495669/416876420898437500000000000000000:ℝ)) := by
  have he : (fun u => poly₄ u - (590501972785491602055790495669/416876420898437500000000000000000:ℝ)) =
      (fun u => (104043900463052213135196963/6755353515625000000000000000:ℝ) * P 7 1 u +
      (36537206354300581010989789208253/609280922851562500000000000000000:ℝ) * P 7 2 u +
      (6350498583874828709923115289/41146244140625000000000000000:ℝ) * P 7 3 u +
      (126251068742100455261813651/473498317187500000000000000:ℝ) * P 7 4 u +
      (21784797769701534862311/61554781234375000000000:ℝ) * P 7 5 u +
      (1871358413737161/5570568437500000:ℝ) * P 7 6 u +
      (259375587858/1119177840625:ℝ) * P 7 7 u +
      (384/4199:ℝ) * P 7 8 u) := by
    funext u
    norm_num [poly₄, E₄, P, gegen, c, d]
    ring
  rw [he]
  exact ((((((((positive_P 1).scale (show (0:ℝ) ≤ 104043900463052213135196963/6755353515625000000000000000 by norm_num)).add
    ((positive_P 2).scale (show (0:ℝ) ≤ 36537206354300581010989789208253/609280922851562500000000000000000 by norm_num))).add
    ((positive_P 3).scale (show (0:ℝ) ≤ 6350498583874828709923115289/41146244140625000000000000000 by norm_num))).add
    ((positive_P 4).scale (show (0:ℝ) ≤ 126251068742100455261813651/473498317187500000000000000 by norm_num))).add
    ((positive_P 5).scale (show (0:ℝ) ≤ 21784797769701534862311/61554781234375000000000 by norm_num))).add
    ((positive_P 6).scale (show (0:ℝ) ≤ 1871358413737161/5570568437500000 by norm_num))).add
    ((positive_P 7).scale (show (0:ℝ) ≤ 259375587858/1119177840625 by norm_num))).add
    ((positive_P 8).scale (show (0:ℝ) ≤ 384/4199 by norm_num))

theorem sign₄ (u : ℝ) (lo : -1 ≤ u) (hi : u ≤ 1 - 2/E₄^2) : poly₄ u ≤ 0 :=
  (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (by linarith : 0 ≤ 1+u))
      (sq_nonneg _))
      (sq_nonneg _))
      (sq_nonneg _))

theorem count₄ {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (near hX x E₄).card ≤ 1066 :=
  count (c:=590501972785491602055790495669/416876420898437500000000000000000) (f:=poly₄) (by exact le_rfl) (by norm_num)
    pos₄ sign₄ (by norm_num [poly₄, E₄]) hX hx

end Code

theorem nb_card {X : Set Space} (hX : IsPacking X) {x : Space} (hx : x ∈ X) :
    (nb hX x).card ≤ 2000 :=
  (Code.count₄ hX hx).trans (by decide)

end SpherePacking7
