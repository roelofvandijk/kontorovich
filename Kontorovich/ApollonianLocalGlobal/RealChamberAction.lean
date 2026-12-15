module

public import Kontorovich.ApollonianLocalGlobal.RealChamber
public import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem realReflect_face_self (x : RealQuad) (i : Fin 4) :
    realFace (realReflect i x) i = -realFace x i := by
  fin_cases i <;> norm_num [realFace, realReflect, realHeight] <;> ring

theorem realReflect_face_of_ne (x : RealQuad) {i j : Fin 4} (h : j ≠ i) :
    realFace (realReflect i x) j = realFace x j + 2 * realFace x i := by
  have hh : realHeight (realReflect i x) = realHeight x + 2 * realFace x i := by
    fin_cases i <;> norm_num [realFace, realReflect, realHeight] <;> ring
  rw [realFace, hh, realReflect, ite_eq_right h]
  unfold realFace
  ring

theorem realReflect_twice (i : Fin 4) (x : RealQuad) : realReflect i (realReflect i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    fin_cases i <;> norm_num [realReflect, realHeight] <;> ring
  · simp [realReflect, h]

theorem realOrbit_reduce (w : List (Fin 4)) :
    ∃ r : List (Fin 4), r.IsChain (· ≠ ·) ∧ r.length % 2 = w.length % 2 ∧
      (∀ x : RealQuad, realOrbit x r = realOrbit x w) ∧ (∀ v : Quad, orbit v r = orbit v w) := by
  induction w with
  | nil => exact ⟨[], .nil, rfl, fun _ => rfl, fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨r, hr, hp, hx, hv⟩ := ih
    cases r with
    | nil =>
      refine ⟨[i], .singleton _, ?_, fun x => hx (realReflect i x),
        fun v => hv (reflect i v)⟩
      simp only [List.length_cons, List.length_nil] at hp ⊢
      omega
    | cons j r =>
      by_cases h : i = j
      · subst j
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · simp only [List.length_cons] at hp ⊢
          omega
        · intro x
          change realOrbit x r = realOrbit (realReflect i x) w
          rw [← hx (realReflect i x)]
          change realOrbit x r = realOrbit (realReflect i (realReflect i x)) r
          rw [realReflect_twice]
        · intro v
          change orbit v r = orbit (reflect i v) w
          rw [← hv (reflect i v)]
          change orbit v r = orbit (reflect i (reflect i v)) r
          rw [reflect_twice]
      · refine ⟨i :: j :: r, hr.cons_cons h, ?_,
          fun x => hx (realReflect i x), fun v => hv (reflect i v)⟩
        simp only [List.length_cons] at hp ⊢
        omega

end Kontorovich.ApollonianLocalGlobal
