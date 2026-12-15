module

public import Kontorovich.ApollonianLocalGlobal.SpinComplement
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Smoothness and second-order norms for invariant Hilbert subspaces. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff

local instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem bkSmoothVector_restrict (ρ : BKUnitaryAction V) (W : Submodule ℂ V) [CompleteSpace W]
    (τ : BKUnitaryAction W)
    (hτ : ∀ g v, W.subtypeₗᵢ (τ.operator g v) = ρ.operator g (W.subtypeₗᵢ v))
    {v : W} (hv : bkSmoothVector ρ (v : V)) : bkSmoothVector τ v := by
  intro g
  obtain ⟨U, F, hU, hg, hF, he⟩ := hv g
  let P := W.orthogonalProjectionOnto.restrictScalars ℝ
  refine ⟨U, P ∘ F, hU, hg, P.contDiff.comp_contDiffOn hF, ?_⟩
  intro k hk
  change P (F (bkSpinEntries k)) = τ.operator k v
  rw [he k hk]
  have h : ((τ.operator k v : W) : V) = ρ.operator k (v : V) := hτ k v
  rw [← h]
  exact W.orthogonalProjectionOnto_mem_subspace_eq_self _

private theorem bkKDerivative_restrict (ρ : BKUnitaryAction V) (W : Submodule ℂ V) [CompleteSpace W]
    (τ : BKUnitaryAction W)
    (hτ : ∀ g v, W.subtypeₗᵢ (τ.operator g v) = ρ.operator g (W.subtypeₗᵢ v))
    (i : Fin 3) (v : W) : ((bkKDerivative τ i v : W) : V) = bkKDerivative ρ i (v : V) := by
  let I := W.subtypeₗᵢ.toContinuousLinearMap.restrictScalars ℝ
  let P := W.orthogonalProjectionOnto.restrictScalars ℝ
  let f (t : ℝ) := τ.operator (bkKCurve i t) v
  let F (t : ℝ) := ρ.operator (bkKCurve i t) (v : V)
  have he : I ∘ f = F := funext fun t => hτ (bkKCurve i t) v
  have hp : P ∘ F = f := by
    funext t
    change P (ρ.operator (bkKCurve i t) (v : V)) = τ.operator (bkKCurve i t) v
    have h : ((τ.operator (bkKCurve i t) v : W) : V) =
        ρ.operator (bkKCurve i t) (v : V) := hτ (bkKCurve i t) v
    rw [← h]
    exact W.orthogonalProjectionOnto_mem_subspace_eq_self _
  change I (deriv f 0) = deriv F 0
  by_cases hd : DifferentiableAt ℝ f 0
  · have hh := (I.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
    rw [he] at hh
    exact hh.symm
  · have hD : ¬ DifferentiableAt ℝ F 0 := by
      intro hD
      apply hd
      rw [← hp]
      exact P.differentiableAt.comp _ hD
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hD, map_zero]

theorem bkSobolevTwo_restrict (ρ : BKUnitaryAction V) (W : Submodule ℂ V) [CompleteSpace W]
    (τ : BKUnitaryAction W)
    (hτ : ∀ g v, W.subtypeₗᵢ (τ.operator g v) = ρ.operator g (W.subtypeₗᵢ v))
    (v : W) : bkSobolevTwo τ v = bkSobolevTwo ρ (v : V) := by
  have hd := bkKDerivative_restrict ρ W τ hτ
  simp only [bkSobolevTwo, ← hd, ← Submodule.norm_coe]

end Kontorovich.ApollonianLocalGlobal
