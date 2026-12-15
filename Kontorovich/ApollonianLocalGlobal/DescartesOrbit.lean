module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-! Integral Descartes configurations. Labels are retained even for equal bends. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

abbrev Quad := Fin 4 → ℤ

def total (v : Quad) := v 0 + v 1 + v 2 + v 3

def descartes (v : Quad) : ℤ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - total v ^ 2

structure Seed where
  bend : Quad
  cone : descartes bend = 0
  oriented : 0 < total bend
  primitive : ∀ d : ℕ, (∀ i, (d : ℤ) ∣ bend i) → d = 1

def reflect (i : Fin 4) (v : Quad) : Quad :=
  fun j => if j = i then 2 * total v - 3 * v i else v j

theorem reflect_cone (i : Fin 4) (v : Quad) :
    descartes (reflect i v) = descartes v := by
  fin_cases i <;> norm_num [reflect, descartes, total] <;> ring

theorem reflect_twice (i : Fin 4) (v : Quad) : reflect i (reflect i v) = v := by
  funext j
  by_cases h : j = i
  · subst j
    fin_cases i <;> norm_num [reflect, total] <;> ring
  · simp [reflect, h]

def orbit (v : Quad) (w : List (Fin 4)) : Quad := w.foldl (fun u i => reflect i u) v

theorem orbit_cone (v : Quad) (w : List (Fin 4)) :
    descartes (orbit v w) = descartes v := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih => exact (ih (reflect i v)).trans (reflect_cone i v)

theorem orbit_parity (v : Quad) (w : List (Fin 4)) (j : Fin 4) :
    orbit v w j % 2 = v j % 2 := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    refine (ih (reflect i v)).trans ?_
    unfold reflect
    split
    · subst j
      omega
    · rfl

def bends (s : Seed) : Set ℤ := {n | ∃ w j, orbit s.bend w j = n}

/-- Passing every local obstruction. The witness may depend on the modulus. -/
def admissible (B : Set ℤ) : Set ℕ :=
  {n | ∀ q : ℕ, 0 < q → ∃ b ∈ B, b ≡ (n : ℤ) [ZMOD (q : ℤ)]}

open scoped Classical

noncomputable def candidates (B : Set ℤ) (N : ℕ) :=
  (Finset.Icc 1 N).filter (· ∈ admissible B)

noncomputable def exceptions (B : Set ℤ) (N : ℕ) :=
  (candidates B N).filter (fun n : ℕ => (n : ℤ) ∉ B)

end Kontorovich.ApollonianLocalGlobal
