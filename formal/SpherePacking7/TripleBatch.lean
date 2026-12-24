module

public import SpherePacking7.TripleCheck

/-! Batching: independently replayable subtrees can be combined along any axis without recomputing unrelated branches. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Control Net Packed
open scoped Classical

def Checked (s : ℕ) (z : Job) :=
  ∀ P : Target, (∀ j c, test s j c → Proved (dim s) bits j P) → Proved (dim s) bits z P

variable {s : ℕ} {j : Job}

theorem Checked.tree (t : Net.Tree Mark) (h : inspectTree s j t) : Checked s j := by
  intro P hP
  exact verify_sound hP t h

theorem Checked.split (a : Net.Axis) (h₀ : Checked s (step s a false j))
    (h₁ : Checked s (step s a true j)) : Checked s j := by
  intro P hP
  exact fork a (h₀ P hP) (h₁ P hP)

end SpherePacking7.TCheck
