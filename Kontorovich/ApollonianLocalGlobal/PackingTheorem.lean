module

public import Kontorovich.ApollonianLocalGlobal.Gasket
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kontorovich.ApollonianLocalGlobal.PackingEffective

/-! BK Theorem 1.2. Only the packing definitions enter the statement. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
open scoped Classical

/-- BK Theorem 1.2. The proof takes the rational exponent `explicitEta` from
`theorem_1_2_effective` for every packing. The implied constant may depend on the packing. -/
theorem theorem_1_2 :
    ∃ η : ℚ, 0 < η ∧ η < 1 ∧ ∀ P : PrimitiveIntegralPacking,
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ((P.missing N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - (η : ℝ)) := by
  refine ⟨explicitEta, explicitEta_pos, explicitEta_lt_one, fun P => ?_⟩
  obtain ⟨C, _, _, hp, h⟩ := theorem_1_2_effective P
  exact ⟨C, hp, h⟩

end Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
