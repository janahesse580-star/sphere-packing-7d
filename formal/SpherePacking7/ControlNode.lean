module

public import SpherePacking7.Padding

/-! A rational polynomial evaluator for the root boxes. Degree elevation, denominator alignment, signed integer arithmetic and the coefficient mass are tracked together. -/

@[expose] public section

namespace SpherePacking7.Control

open Bernstein Packed Net
open scoped Classical

structure Node where
  deg : Dim
  num : ℤ
  den : ℕ
  mass : ℕ

def rat (z : ℤ) (d : ℕ) : Node := ⟨null,z,d,z.natAbs⟩
def whole (z : ℤ) := rat z 1
def lerp (l : Layout) (i : Dim) (a b : ℤ) (d : ℕ) : Node :=
  ⟨i,a+b*radix l i,d,a.natAbs+b.natAbs⟩

def Node.mul (s t : Node) : Node :=
  ⟨total s.deg t.deg,s.num*t.num,s.den*t.den,s.mass*t.mass⟩

def Node.pow (s : Node) (k : ℕ) : Node :=
  ⟨times k s.deg,s.num^k,s.den^k,s.mass^k⟩

def Node.smul (s : Node) (z : ℤ) : Node :=
  ⟨s.deg,z*s.num,s.den,z.natAbs*s.mass⟩

def Node.divide (s : Node) (d : ℕ) : Node := ⟨s.deg,s.num,s.den*d,s.mass⟩

def Node.promote (l : Layout) (s : Node) (d : Dim) : Node :=
  let h := diff d s.deg
  ⟨d,s.num*pad l h,s.den,s.mass*2^(h.x+h.y+h.z)⟩

def Node.add (l : Layout) (s t : Node) : Node :=
  let d := join s.deg t.deg
  let v := Nat.lcm s.den t.den
  let i := (s.promote l d).smul (v/s.den : ℕ)
  let j := (t.promote l d).smul (v/t.den : ℕ)
  ⟨d,i.num+j.num,v,i.mass+j.mass⟩

def Node.sub (l : Layout) (s t : Node) := Node.add l s (t.smul (-1))

def Agree (l : Layout) (p : Point) (s : Node) (x : ℝ) :=
  0 < s.den ∧ Terms l p s.deg s.num s.mass (s.den*x)

variable {l : Layout} {p : Point} {s t : Node} {x y : ℝ}

theorem rat_ok (l : Layout) (p : Point) (z : ℤ) {d : ℕ} (hd : 0 < d) :
    Agree l p (rat z d) (z/d) := by
  refine ⟨hd,?_⟩
  dsimp only [rat]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact Terms.const l p z

theorem whole_ok (l : Layout) (p : Point) (z : ℤ) : Agree l p (whole z) z := by
  simpa only [Nat.cast_one,div_one,whole] using rat_ok l p z (d:=1) (by decide)

theorem input_x (l : Layout) (p : Point) (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Agree l p (lerp l dx a b d) ((a*(1-p.x)+b*p.x)/d) := by
  refine ⟨hd,?_⟩
  dsimp only [lerp]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact lerp_x l p a b

theorem input_y (l : Layout) (p : Point) (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Agree l p (lerp l dy a b d) ((a*(1-p.y)+b*p.y)/d) := by
  refine ⟨hd,?_⟩
  dsimp only [lerp]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact lerp_y l p a b

theorem input_z (l : Layout) (p : Point) (a b : ℤ) {d : ℕ} (hd : 0 < d) :
    Agree l p (lerp l dz a b d) ((a*(1-p.z)+b*p.z)/d) := by
  refine ⟨hd,?_⟩
  dsimp only [lerp]
  rw [mul_div_cancel₀ _ (by positivity)]
  exact lerp_z l p a b

theorem Agree.mul (h : Agree l p s x) (g : Agree l p t y) : Agree l p (s.mul t) (x*y) := by
  refine ⟨Nat.mul_pos h.1 g.1,?_⟩
  dsimp only [Node.mul]
  rw [Nat.cast_mul,show (s.den:ℝ)*t.den*(x*y) = s.den*x*(t.den*y) by ring]
  exact h.2.mul g.2

theorem Agree.pow (h : Agree l p s x) (k : ℕ) : Agree l p (s.pow k) (x^k) := by
  refine ⟨pow_pos h.1 k,?_⟩
  dsimp only [Node.pow]
  rw [Nat.cast_pow,← mul_pow]
  exact h.2.pow k

theorem Agree.smul (h : Agree l p s x) (z : ℤ) : Agree l p (s.smul z) (z*x) := by
  refine ⟨h.1,?_⟩
  dsimp only [Node.smul]
  rw [mul_left_comm]
  exact h.2.smul z

theorem Agree.divide (h : Agree l p s x) {d : ℕ} (hd : 0 < d) :
    Agree l p (s.divide d) (x/d) := by
  refine ⟨Nat.mul_pos h.1 hd,?_⟩
  dsimp only [Node.divide]
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact h.2

theorem Agree.promote (h : Agree l p s x) {d : Dim} (hd : fitsDim s.deg d) :
    Agree l p (s.promote l d) x := ⟨h.1,h.2.lift hd⟩

theorem Agree.align (h : Agree l p s x) {d : Dim} (hd : fitsDim s.deg d)
    {k : ℕ} (hk : s.den ∣ k) :
    let v := (s.promote l d).smul (k/s.den : ℕ)
    Terms l p d v.num v.mass (k*x) := by
  have he := (h.2.lift hd).smul ((k/s.den:ℕ):ℤ)
  rw [Int.cast_natCast,← mul_assoc (↑(k/s.den:ℕ):ℝ),← Nat.cast_mul,Nat.div_mul_cancel hk] at he
  exact he

theorem Agree.add (h : Agree l p s x) (g : Agree l p t y) :
    Agree l p (Node.add l s t) (x+y) := by
  refine ⟨Nat.lcm_pos h.1 g.1,?_⟩
  rw [mul_add]
  exact (h.align (join_left _ _) (Nat.dvd_lcm_left _ _)).add
    (g.align (join_right _ _) (Nat.dvd_lcm_right _ _))

theorem Agree.sub (h : Agree l p s x) (g : Agree l p t y) :
    Agree l p (Node.sub l s t) (x-y) := by
  rw [Node.sub]
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using
    h.add (g.smul (-1))

end SpherePacking7.Control
