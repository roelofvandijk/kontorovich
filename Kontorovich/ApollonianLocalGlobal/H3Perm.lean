module

public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Even permutations of the tetrahedral coordinates in the Hermitian model. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

private def tetraCycle : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def tetraDoubleSwap : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private def tetraCycleLift : BisectorSL2 :=
  .mk !![(1 : ℂ), -2; 1 / 2, 0] (by norm_num [Matrix.det_fin_two])

private def tetraDoubleSwapLift : BisectorSL2 :=
  .mk !![Complex.I, 0; (1 + Complex.I) / 2, -Complex.I] (by
    simp [Matrix.det_fin_two, mul_neg])

private def tetrahedralLift (g : BisectorSL2) (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ)

private theorem tetraCycleLift_spec : tetrahedralLift tetraCycleLift tetraCycle := by
  intro x
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [bisectorHyperbolicAction, tetraCycleLift, encodeSpin, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, tetraCycle, Function.comp_apply,
      Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

private theorem tetraDoubleSwapLift_spec : tetrahedralLift tetraDoubleSwapLift tetraDoubleSwap := by
  intro x
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [bisectorHyperbolicAction, tetraDoubleSwapLift, encodeSpin, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, tetraDoubleSwap, Function.comp_apply,
      Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring

private theorem tetrahedralLift_mul {g h : BisectorSL2} {σ τ : Equiv.Perm (Fin 4)}
    (hg : tetrahedralLift g σ) (hh : tetrahedralLift h τ) :
    tetrahedralLift (g * h) (σ.trans τ) := by
  intro x
  have he : bisectorHyperbolicAction (g * h) (encodeSpin x) =
      bisectorHyperbolicAction g (bisectorHyperbolicAction h (encodeSpin x)) := by
    simp [bisectorHyperbolicAction, Matrix.mul_assoc]
  rw [he, hh, hg]
  rfl

theorem h3_permute_pair_even (i j : Fin 4) (hij : i ≠ j) :
    ∃ (g : BisectorSL2) (σ : Equiv.Perm (Fin 4)), Equiv.Perm.sign σ = 1 ∧
      ((σ 2 = i ∧ σ 3 = j) ∨ (σ 2 = j ∧ σ 3 = i)) ∧
      ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ) := by
  have hc : Equiv.Perm.sign tetraCycle = 1 := by
    simp [tetraCycle, Equiv.Perm.sign_trans,
      show (0 : Fin 4) ≠ 1 by decide, show (1 : Fin 4) ≠ 2 by decide]
  have hd : Equiv.Perm.sign tetraDoubleSwap = 1 := by
    simp [tetraDoubleSwap, Equiv.Perm.sign_trans,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide]
  have h1 : tetrahedralLift 1 1 := by
    intro x
    simp [bisectorHyperbolicAction]
  have hcc := tetrahedralLift_mul tetraCycleLift_spec tetraCycleLift_spec
  have hdc := tetrahedralLift_mul tetraDoubleSwapLift_spec tetraCycleLift_spec
  have hdcc := tetrahedralLift_mul tetraDoubleSwapLift_spec hcc
  have hsc : Equiv.Perm.sign (tetraCycle.trans tetraCycle) = 1 := by
    simp [Equiv.Perm.sign_trans, hc]
  have hsd : Equiv.Perm.sign (tetraDoubleSwap.trans tetraCycle) = 1 := by
    simp [Equiv.Perm.sign_trans, hc, hd]
  have hsdc : Equiv.Perm.sign (tetraDoubleSwap.trans (tetraCycle.trans tetraCycle)) = 1 := by
    simp [Equiv.Perm.sign_trans, hc, hd]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact ⟨1, 1, Equiv.Perm.sign_one, by decide, h1⟩
    | exact ⟨_, tetraCycle, hc, by decide, tetraCycleLift_spec⟩
    | exact ⟨_, tetraCycle.trans tetraCycle, hsc, by decide, hcc⟩
    | exact ⟨_, tetraDoubleSwap, hd, by decide, tetraDoubleSwapLift_spec⟩
    | exact ⟨_, tetraDoubleSwap.trans tetraCycle, hsd, by decide, hdc⟩
    | exact ⟨_, tetraDoubleSwap.trans (tetraCycle.trans tetraCycle), hsdc, by decide, hdcc⟩

theorem h3_permute_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ (g : BisectorSL2) (σ : Equiv.Perm (Fin 4)),
      ((σ 2 = i ∧ σ 3 = j) ∨ (σ 2 = j ∧ σ 3 = i)) ∧
      ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ) := by
  obtain ⟨g, σ, -, h⟩ := h3_permute_pair_even i j hij
  exact ⟨g, σ, h⟩

end Kontorovich.ApollonianLocalGlobal
