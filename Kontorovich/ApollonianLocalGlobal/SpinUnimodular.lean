module

public import Kontorovich.ApollonianLocalGlobal.SpinHaar
import Kontorovich.ApollonianLocalGlobal.TrivialSpinHom
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Left Haar measure on the ambient spin group is also right invariant. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped NNReal

theorem spin_right_invariant (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs
    (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace BisectorMatrix := inferInstanceAs
    (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  have hemp := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)
  let _ : LocallyCompactSpace BKSpinGroup := hemp.locallyCompactSpace
  let _ : SecondCountableTopology BKSpinGroup := hemp.isEmbedding.secondCountableTopology
  let _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace BKSpinGroup := hemp.IsCompletelyPseudoMetrizableSpace
  refine ⟨fun g => ?_⟩
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul]
  let Δ := (Measure.modularCharacter : BKSpinGroup →* ℝ≥0)
  have hc : Δ g = 1 := spin_hom_trivial Δ g
  change Δ g • μ = μ
  rw [hc, one_smul]

end Kontorovich.ApollonianLocalGlobal
