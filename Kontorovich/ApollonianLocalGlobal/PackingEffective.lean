module

public import Kontorovich.ApollonianLocalGlobal.Gasket
public import Kontorovich.ApollonianLocalGlobal.Main
public import Kontorovich.ApollonianLocalGlobal.EffectiveBisector

/-! BK Theorem 1.2 with explicit exponent `explicitEta`. The implied constant
may depend on the packing. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
open scoped Classical

/-- The arithmetic in the exponent is executable given the common rational
margin from the counting and decay estimates. -/
theorem effective_bound {g : ℚ} (rates : BKRateData g) (P : PrimitiveIntegralPacking) :
    let η := (effectiveSaving g : ℝ)
    ∃ C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((P.missing N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  simp only [missing_eq]
  exact exception_count_effective rates P.seed

/-- BK Theorem 1.2 with an exponent determined by the counting estimates.
A common cap saving suffices for both boundary classes in (4.10). -/
theorem effective_from_counting {b : BKCountingInputs} (e : BKApprox b)
    (P : PrimitiveIntegralPacking) :
    let η := (e.exponent : ℝ)
    ∃ C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((P.missing N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  rw [e.exponent_eq]
  obtain ⟨rates⟩ := e.rates
  exact effective_bound rates P

/-- Unconditional effective Bourgain–Kontorovich Theorem 1.2 with concrete
positive rational saving `explicitEta : ℚ`. -/
theorem theorem_1_2_effective (P : PrimitiveIntegralPacking) :
    let η := (explicitEta : ℝ)
    ∃ C : ℝ, 0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((P.missing N).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  obtain ⟨_, e, he⟩ := exists_explicit_counting_approx
  simpa only [he] using effective_from_counting e P

end Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
