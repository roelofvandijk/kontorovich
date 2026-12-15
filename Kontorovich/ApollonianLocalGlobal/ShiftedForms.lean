module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Group.Int.Units
public import Kontorovich.ApollonianLocalGlobal.DescartesOrbit
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- BK §2. TauCeti stores the whole middle coefficient, hence no division by two. -/
def form (v : Quad) : TauCeti.BinaryQuadraticForm ℤ :=
  ⟨v 0 + v 1, v 0 + v 1 - v 2 + v 3, v 0 + v 3⟩

theorem form_discrim (v : Quad) :
    (form v).discrim = descartes v - 4 * v 0 ^ 2 := by
  simp only [TauCeti.BinaryQuadraticForm.discrim_def, discrim, form, descartes, total]
  ring

private theorem orbit_discrim (s : Seed) (w : List (Fin 4)) :
    (form (orbit s.bend w)).discrim = -4 * (orbit s.bend w 0) ^ 2 := by
  rw [form_discrim, orbit_cone, s.cone]
  ring

def shifted (v : Quad) (x y : ℤ) := (form v).eval (2*x) y - v 0

/-- An ordered relabelling allows any output coordinate. -/
def frame (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) : Quad :=
  orbit s.bend w ∘ σ

private theorem frame_step (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (i : Fin 4) : frame s (w ++ [σ i]) σ = reflect i (frame s w σ) := by
  have ht : total (frame s w σ) = total (orbit s.bend w) := by
    simpa only [Fin.sum_univ_four, total, frame, Function.comp_apply] using
      (Equiv.sum_comp σ (orbit s.bend w))
  funext j
  have hw : orbit s.bend (w ++ [σ i]) = reflect (σ i) (orbit s.bend w) := by
    simp [orbit, List.foldl_append]
  change orbit s.bend (w ++ [σ i]) (σ j) = _
  rw [hw]
  simp only [reflect, ht, σ.injective.eq_iff]
  rfl

private def evaluate (v : Quad) (u y : ℤ) := (form v).eval u y - v 0

private theorem up (v : Quad) (u y : ℤ) :
    evaluate (reflect 2 (reflect 3 v)) (u + 2*y) y = evaluate v u y := by
  norm_num [evaluate, form, TauCeti.BinaryQuadraticForm.eval_def, reflect, total]
  ring

private theorem um (v : Quad) (u y : ℤ) :
    evaluate (reflect 3 (reflect 2 v)) (u + -2*y) y = evaluate v u y := by
  norm_num [evaluate, form, TauCeti.BinaryQuadraticForm.eval_def, reflect, total]
  ring

private theorem yp (v : Quad) (u y : ℤ) :
    evaluate (reflect 2 (reflect 1 v)) u (y + 2*u) = evaluate v u y := by
  norm_num [evaluate, form, TauCeti.BinaryQuadraticForm.eval_def, reflect, total]
  ring

private theorem ym (v : Quad) (u y : ℤ) :
    evaluate (reflect 1 (reflect 2 v)) u (y + -2*u) = evaluate v u y := by
  norm_num [evaluate, form, TauCeti.BinaryQuadraticForm.eval_def, reflect, total]
  ring

/-- Even Euclidean descent. The two even shears in each variable are pairs of
Descartes reflections. Opposite parities exclude ties in absolute value. -/
private theorem descend (s : Seed) (σ : Equiv.Perm (Fin 4)) (w : List (Fin 4))
    (u y : ℤ) (h : IsCoprime u y) (hu : u % 2 = 0) :
    evaluate (frame s w σ) u y ∈ bends s := by
  have hy : y % 2 = 1 := by
    by_contra hn
    have hu' : (2 : ℤ) ∣ u := by omega
    have hy' : (2 : ℤ) ∣ y := by omega
    have := Int.isUnit_iff.mp (h.isUnit_of_dvd' hu' hy')
    omega
  by_cases hz : u = 0
  · subst u
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp h) with rfl | rfl
    all_goals
      refine ⟨w, σ 3, ?_⟩
      norm_num [evaluate, form, TauCeti.BinaryQuadraticForm.eval_def, frame]
  by_cases hup : (u + 2*y).natAbs + y.natAbs < u.natAbs + y.natAbs
  · have hs := descend s σ ((w ++ [σ 3]) ++ [σ 2]) (u + 2*y) y (h.add_mul_right_left 2) (by omega)
    rw [frame_step, frame_step, up] at hs
    exact hs
  by_cases hum : (u + -2*y).natAbs + y.natAbs < u.natAbs + y.natAbs
  · have hs := descend s σ ((w ++ [σ 2]) ++ [σ 3]) (u + -2*y) y (h.add_mul_right_left (-2)) (by omega)
    rw [frame_step, frame_step, um] at hs
    exact hs
  by_cases hyp : u.natAbs + (y + 2*u).natAbs < u.natAbs + y.natAbs
  · have hs := descend s σ ((w ++ [σ 1]) ++ [σ 2]) u (y + 2*u) (h.add_mul_right_right 2) (by omega)
    rw [frame_step, frame_step, yp] at hs
    exact hs
  by_cases hym : u.natAbs + (y + -2*u).natAbs < u.natAbs + y.natAbs
  · have hs := descend s σ ((w ++ [σ 2]) ++ [σ 1]) u (y + -2*u) (h.add_mul_right_right (-2)) (by omega)
    rw [frame_step, frame_step, ym] at hs
    exact hs
  omega
termination_by u.natAbs + y.natAbs
decreasing_by all_goals assumption

theorem shifted_mem (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (x y : ℤ) (h : IsCoprime (2*x) y) :
    shifted (frame s w σ) x y ∈ bends s :=
  descend s σ w (2*x) y h (by omega)

end Kontorovich.ApollonianLocalGlobal
