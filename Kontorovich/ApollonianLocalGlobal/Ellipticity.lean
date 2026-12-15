module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-! The orientation is preserved by the orbit and gives uniform quadratic
bounds in terms of the shift and trace of a frame's form. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem four_bend_lt_three_total (v : Quad) (hc : descartes v = 0)
    (ht : 0 < total v) (i : Fin 4) : 4 * v i < 3 * total v := by
  have hb : 2 * v i ^ 2 ≤ total v ^ 2 := by
    unfold descartes at hc
    fin_cases i
    · change 2 * v 0 ^ 2 ≤ total v ^ 2
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    · change 2 * v 1 ^ 2 ≤ total v ^ 2
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 2), sq_nonneg (v 3)]
    · change 2 * v 2 ^ 2 ≤ total v ^ 2
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3)]
    · change 2 * v 3 ^ 2 ≤ total v ^ 2
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  by_contra! h
  have hsum : 0 ≤ 4 * v i + 3 * total v := by omega
  have hprod := mul_nonneg (sub_nonneg.mpr h) hsum
  nlinarith only [hb, hprod, mul_pos ht ht]

private theorem reflect_total_pos (i : Fin 4) (v : Quad) (hc : descartes v = 0)
    (ht : 0 < total v) : 0 < total (reflect i v) := by
  have he : total (reflect i v) = 3 * total v - 4 * v i := by
    fin_cases i <;> norm_num [total, reflect] <;> ring
  rw [he]
  exact sub_pos.mpr (four_bend_lt_three_total v hc ht i)

theorem orbit_total_pos (v : Quad) (w : List (Fin 4))
    (hc : descartes v = 0) (ht : 0 < total v) : 0 < total (orbit v w) := by
  induction w generalizing v with
  | nil => exact ht
  | cons i w ih =>
    exact ih (reflect i v) ((reflect_cone i v).trans hc) (reflect_total_pos i v hc ht)

private theorem total_comp_perm (v : Quad) (σ : Equiv.Perm (Fin 4)) :
    total (v ∘ σ) = total v := by
  simpa only [Fin.sum_univ_four, total, Function.comp_apply] using Equiv.sum_comp σ v

theorem frame_total_pos (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    0 < total (frame s w σ) := by
  rw [frame, total_comp_perm]
  exact orbit_total_pos s.bend w s.cone s.oriented

theorem frame_cone (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    descartes (frame s w σ) = 0 := by
  let v := orbit s.bend w
  have hs : (v ∘ σ) 0 ^ 2 + (v ∘ σ) 1 ^ 2 + (v ∘ σ) 2 ^ 2 + (v ∘ σ) 3 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    simpa only [Fin.sum_univ_four, Function.comp_apply] using
      Equiv.sum_comp σ (fun i => (v i) ^ 2)
  change descartes (v ∘ σ) = 0
  calc
    _ = descartes v := by simp only [descartes, total_comp_perm, hs]
    _ = 0 := (orbit_cone s.bend w).trans s.cone

/-- At positive total bend and positive first bend, the form has determinant
equal to the square of the first bend. Its trace bounds the form from above
and converts the determinant to a lower bound. -/
private theorem form_ellipticity (v : Quad) (hc : descartes v = 0)
    (ht : 0 < total v) (ha : 0 < v 0) :
    let A : ℝ := (form v).a
    let B : ℝ := ((form v).b : ℝ) / 2
    let C : ℝ := (form v).c
    let F (u y : ℝ) := A * u ^ 2 + 2 * B * u * y + C * y ^ 2
    0 < A + C ∧ A * C - B ^ 2 = (v 0 : ℝ) ^ 2 ∧
      ∀ u y, (v 0 : ℝ) ^ 2 * (u ^ 2 + y ^ 2) ≤ (A + C) * F u y ∧
        (A + C) * F u y ≤ (A + C) ^ 2 * (u ^ 2 + y ^ 2) := by
  let A : ℝ := (form v).a
  let B : ℝ := ((form v).b : ℝ) / 2
  let C : ℝ := (form v).c
  let F (u y : ℝ) := A * u ^ 2 + 2 * B * u * y + C * y ^ 2
  have htrInt : 0 < (form v).a + (form v).c := by
    have h2 := four_bend_lt_three_total v hc ht 2
    change 0 < (v 0 + v 1) + (v 0 + v 3)
    unfold total at ht h2
    omega
  have htr : 0 < A + C := by
    dsimp only [A, C]
    exact_mod_cast htrInt
  have hd := form_discrim v
  rw [hc, TauCeti.BinaryQuadraticForm.discrim_def] at hd
  unfold discrim at hd
  have hdR : ((form v).b : ℝ) ^ 2 - 4 * A * C = 0 - 4 * (v 0 : ℝ) ^ 2 := by
    dsimp only [A, C]
    exact_mod_cast hd
  have hdet : A * C - B ^ 2 = (v 0 : ℝ) ^ 2 := by
    dsimp only [B]
    nlinarith only [hdR]
  have hlower (u y : ℝ) : (v 0 : ℝ) ^ 2 * (u ^ 2 + y ^ 2) ≤ (A + C) * F u y := by
    rw [← hdet, ← sub_nonneg]
    calc
      _ = (A * u + B * y) ^ 2 + (B * u + C * y) ^ 2 := by dsimp only [F]; ring
      _ ≥ 0 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨htr, hdet, fun u y => ⟨hlower u y, ?_⟩⟩
  have hrot : 0 ≤ (A + C) * F (-y) u :=
    (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hlower (-y) u)
  calc
    _ ≤ (A + C) * F u y + (A + C) * F (-y) u := le_add_of_nonneg_right hrot
    _ = _ := by dsimp only [F]; ring

/-- Ellipticity for every positively shifted frame, with orientation supplied
by the seed. -/
theorem frame_ellipticity (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (ha : 0 < frame s w σ 0) :
    let v := frame s w σ
    let A : ℝ := (form v).a
    let B : ℝ := ((form v).b : ℝ) / 2
    let C : ℝ := (form v).c
    let F (u y : ℝ) := A * u ^ 2 + 2 * B * u * y + C * y ^ 2
    0 < A + C ∧ A * C - B ^ 2 = (v 0 : ℝ) ^ 2 ∧
      ∀ u y, (v 0 : ℝ) ^ 2 * (u ^ 2 + y ^ 2) ≤ (A + C) * F u y ∧
        (A + C) * F u y ≤ (A + C) ^ 2 * (u ^ 2 + y ^ 2) :=
  form_ellipticity _ (frame_cone s w σ) (frame_total_pos s w σ) ha

end Kontorovich.ApollonianLocalGlobal
