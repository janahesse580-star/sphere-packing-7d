module

public import SpherePacking7.Box

/-! Simultaneous interval coverage for an upper polynomial and a legality polynomial. Leaf predicates are independent of the subdivision order. -/

@[expose] public section

namespace SpherePacking7.Net

open Bernstein Packed

open Control

structure Job where
  box : Box
  m : ℕ
  g : ℕ

def Job.ready (j : Job) (b : ℕ) := j.box.Valid ∧ Tame b j.m ∧ Tame b j.g

def child (d : Dim) (b : ℕ) (j : Job) (a : Axis) (q : Bool) : Job :=
  ⟨j.box.cut q a,side (halves d b a j.m) q,side (halves d b a j.g) q⟩

abbrev Target := Point → ℝ → ℝ → Prop

def Proved (d : Dim) (b : ℕ) (j : Job) (P : Target) :=
  j.ready b → ∀ p, Inside p → ∀ x y, x ≤ val d b j.m p → y ≤ val d b j.g p →
    P (j.box.atVal p) x y

variable {d : Dim} {b : ℕ} {j : Job} {P : Target}

theorem Job.ready.child_ready (h : j.ready b) (d : Dim) (a : Axis) (q : Bool) :
    (child d b j a q).ready b :=
  ⟨h.1.cut q a, side_tame h.2.1 _ _ _, side_tame h.2.2 _ _ _⟩

theorem fork (a : Axis) (h₁ : Proved d b (child d b j a false) P)
    (h₂ : Proved d b (child d b j a true) P) : Proved d b j P := by
  intro hr p hp x y hx hy
  obtain ⟨q,t,ht,rfl⟩ := cover_cube hp a
  have h : Proved d b (child d b j a q) P := by cases q; exact h₁; exact h₂
  rw [Box.sub_at]
  exact h (hr.child_ready d a q) t ht x y (hx.trans (subdivision hr.2.1 ht _ _ _))
    (hy.trans (subdivision hr.2.2 ht _ _ _))

inductive Tree (α : Type) where
  | leaf (c : α)
  | split (a : Axis) (left right : Tree α)

variable {α : Type}

def verify (d : Dim) (b : ℕ) (test : Job → α → Bool) : Job → Tree α → Bool
  | z, .leaf c => test z c
  | z, .split a l r =>
    verify d b test (child d b z a false) l && verify d b test (child d b z a true) r

theorem verify_sound {test : Job → α → Bool}
    (hl : ∀ z c, test z c → Proved d b z P) (t : Tree α)
    (h : verify d b test j t) : Proved d b j P := by
  induction t generalizing j with
  | leaf c => exact hl j c h
  | split a _ _ ih ig =>
    rw [verify,Bool.and_eq_true] at h
    exact fork a (ih h.1) (ig h.2)

theorem root {l : Layout} {bias factor : ℕ} {F G : Point → ℝ} {f g : Node}
    (hv : j.box.Valid)
    (hm : check l b j.m bias factor f) (hg : check l b j.g bias factor g)
    (hf : ∀ p, Inside p → Agree l p f (F (j.box.atVal p)))
    (hh : ∀ p, Inside p → Agree l p g (G (j.box.atVal p)))
    (h : Proved l.d b j P) {x : Point} (hx : j.box.Contains x) :
    P x (bias+factor*F x) (bias+factor*G x) := by
  obtain ⟨p,hp,rfl⟩ := hx.preimage
  obtain ⟨h₁,u⟩ := check_sound hm hp (hf p hp)
  obtain ⟨h₂,v⟩ := check_sound hg hp (hh p hp)
  exact h ⟨hv,h₁,h₂⟩ p hp _ _ u v

end SpherePacking7.Net
