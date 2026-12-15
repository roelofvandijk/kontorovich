module
public import Kontorovich.ApollonianLocalGlobal.SpinBallCover
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! BK (5.5)–(5.10). Fix the ambient Haar measure before the quotient
and smoothing scales. No dependence on the congruence level is allowed. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory

theorem spin_haar_exists : ∃ μ : Measure BKSpinGroup, μ.IsHaarMeasure := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  exact ⟨Measure.haar, inferInstance⟩

end Kontorovich.ApollonianLocalGlobal
