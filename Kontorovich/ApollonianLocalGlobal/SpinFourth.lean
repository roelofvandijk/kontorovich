module
public import Kontorovich.ApollonianLocalGlobal.SpinZoom
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A fourth power leaves the square of the cutoff after two
derivatives. This lets the normalization integral bound the squared cost. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff

private theorem spinKD_path (i : Fin 3) {F : SpinEntries → ℂ} (hf : ContDiff ℝ ∞ F) (x : SpinEntries) :
    HasDerivAt (fun t => F (spinKPath i x t)) (spinKD i F x) 0 := by
  have hc : ContDiff ℝ ∞ (spinKPath i x) :=
    (spinKPath_smooth i).comp (contDiff_const.prodMk contDiff_id)
  exact ((hf.comp hc).differentiable (by simp) 0).hasDerivAt

theorem spinKD_four (i : Fin 3) {F : SpinEntries → ℂ} (hf : ContDiff ℝ ∞ F) :
    spinKD i (fun x => F x ^ 4) = fun x => 4 * F x ^ 3 * spinKD i F x := by
  funext x
  have h := ((spinKD_path i hf x).pow 4).deriv
  rw [spinKPath_zero] at h
  norm_num at h
  exact h

theorem spinKD_four_two (i j : Fin 3) {F : SpinEntries → ℂ} (hf : ContDiff ℝ ∞ F) (x : SpinEntries) :
    spinKD i (spinKD j (fun z => F z ^ 4)) x =
      12 * F x ^ 2 * spinKD i F x * spinKD j F x + 4 * F x ^ 3 * spinKD i (spinKD j F) x := by
  rw [spinKD_four j hf]
  have h := ((((spinKD_path i hf x).pow 3).const_mul (4:ℂ)).mul
    (spinKD_path i (spinKD_smooth j hf) x)).deriv
  rw [spinKPath_zero] at h
  refine h.trans ?_
  norm_num [spinKPath_zero]
  ring
  simp [*]

theorem spin_four_bound (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F)
    (x : SpinEntries) (hx : ‖F x‖ ≤ 1) (A : ℝ) (ha : 1 ≤ A)
    (h₁ : ∀ i, ‖spinKD i F x‖ ≤ A)
    (h₂ : ∀ i j, ‖spinKD i (spinKD j F) x‖ ≤ A^2) :
    let G := fun z => F z ^ 4
    let B := 16 * A^2 * ‖F x‖^2
    ‖G x‖ ≤ B ∧ (∀ i, ‖spinKD i G x‖ ≤ B) ∧
      ∀ i j, ‖spinKD i (spinKD j G) x‖ ≤ B := by
  intro G B
  have ha' : 0 ≤ A := by linarith
  have hp := norm_nonneg (F x)
  have hc : ‖F x‖^3 ≤ ‖F x‖^2 := pow_le_pow_of_le_one hp hx (by decide)
  refine ⟨?_,?_,?_⟩
  · unfold G B
    rw [norm_pow]
    refine (pow_le_pow_of_le_one hp hx (by decide : 2 ≤ 4)).trans ?_
    exact le_mul_of_one_le_left (by positivity) (by nlinarith)
  · intro i
    unfold G B
    rw [spinKD_four i hf,norm_mul,norm_mul,norm_pow]
    norm_num
    calc
      _ ≤ 4 * ‖F x‖^2 * A := by gcongr; exact h₁ i
      _ = (4*A)*‖F x‖^2 := by ring
      _ ≤ _ := by gcongr <;> nlinarith
  intro i j
  unfold G B
  rw [spinKD_four_two i j hf]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow]
  norm_num
  calc
    _ ≤ 12 * ‖F x‖^2 * A * A + 4 * ‖F x‖^2 * A^2 := by
      gcongr
      all_goals first | apply h₁ | apply h₂
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
