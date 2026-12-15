module

public import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem doubledChamber_reflect_zero {x : RealQuad} (hx : doubledChamber x) :
    doubledChamber (realReflect 0 x) := by
  intro i hi
  rw [realReflect_face_of_ne x hi, realReflect_face_self]
  obtain ⟨h₁, h₂⟩ := hx i hi
  exact ⟨h₂, by linarith⟩

/- A reduced word that has crossed a nonzero face stays outside the doubled
chamber. The final condition detects the other half when the last face is zero. -/
def crossedFace (x : RealQuad) (i : Fin 4) : Prop :=
  realFace x i < 0 ∧ (∀ j, j ≠ i → -realFace x i < realFace x j) ∧
    (i = 0 → ∃ j : Fin 4, j ≠ 0 ∧ realFace (realReflect 0 x) j < 0)

private theorem crossedFace_enter {x : RealQuad} {i : Fin 4}
    (hx : doubledChamber x) (hi : i ≠ 0) : crossedFace (realReflect i x) i := by
  have hp := (hx i hi).1
  refine ⟨?_, ?_, fun h => (hi h).elim⟩
  · rw [realReflect_face_self]
    linarith
  · intro j hj
    rw [realReflect_face_self, realReflect_face_of_ne x hj]
    by_cases hz : j = 0
    · subst j
      have hh := (hx i hi).2
      linarith
    · have hh := (hx j hz).1
      linarith

private theorem crossedFace_step {x : RealQuad} {i j : Fin 4}
    (hx : crossedFace x i) (hij : i ≠ j) : crossedFace (realReflect j x) j := by
  obtain ⟨hn, hb, _⟩ := hx
  have hp := hb j (Ne.symm hij)
  refine ⟨?_, ?_, ?_⟩
  · rw [realReflect_face_self]
    linarith
  · intro k hk
    rw [realReflect_face_self, realReflect_face_of_ne x hk]
    by_cases he : k = i
    · subst k
      linarith
    · have hh := hb k he
      linarith
  · intro he
    subst j
    rw [realReflect_twice]
    exact ⟨i, hij, hn⟩

private theorem crossedFace_excludes {x : RealQuad} {i : Fin 4}
    (hx : crossedFace x i) : ¬ doubledChamber x := by
  intro h
  by_cases hi : i = 0
  · obtain ⟨j, hj, hneg⟩ := hx.2.2 hi
    rw [realReflect_face_of_ne x hj] at hneg
    exact (not_lt_of_ge hneg.le) (h j hj).2
  · exact (not_lt_of_ge hx.1.le) (h i hi).1

private theorem crossedFace_follow (w : List (Fin 4)) {x : RealQuad} {i : Fin 4}
    (hr : (i :: w).IsChain (· ≠ ·)) (hx : crossedFace x i) :
    ¬ doubledChamber (realOrbit x w) := by
  induction w generalizing x i with
  | nil => exact crossedFace_excludes hx
  | cons j w ih =>
    exact ih hr.tail (crossedFace_step hx hr.rel)

theorem realOrbit_doubledChamber_disjoint (x : RealQuad) (w : List (Fin 4))
    (hw : Even w.length) (hx : doubledChamber x) (hy : doubledChamber (realOrbit x w))
    (v : Quad) : orbit v w = v := by
  obtain ⟨r, hr, hp, he, hv⟩ := realOrbit_reduce w
  rw [← he x] at hy
  rw [← hv v]
  have hw' : w.length % 2 = 0 := by
    obtain ⟨k, hk⟩ := hw
    omega
  have hp' := hp.trans hw'
  cases r with
  | nil => rfl
  | cons i r =>
    exfalso
    by_cases h : i = 0
    · subst i
      cases r with
      | nil => simp at hp'
      | cons j r =>
        have hj : j ≠ 0 := Ne.symm hr.rel
        exact crossedFace_follow r hr.tail
          (crossedFace_enter (doubledChamber_reflect_zero hx) hj) hy
    · exact crossedFace_follow r hr (crossedFace_enter hx h) hy

end Kontorovich.ApollonianLocalGlobal
