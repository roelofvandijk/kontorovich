module

public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Kontorovich.ApollonianLocalGlobal.GroundNormalization

/-! BK Theorem 4.1. Normalization of the upper half-space Poisson transform. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped ContDiff

theorem ps_ground_of_invariant_integrable {Γ : Subgroup BKH3Spin}
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν] (hν : ν ≠ 0)
    (hi : bkH3Invariant Γ (psPoissonIntegral δ ν))
    (hL : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2^3) D) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧ bkH3Invariant Γ φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D φ φ = 1 ∧
      ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z := by
  exact normalize_h3_ground hfinite hD (psPoissonIntegral δ ν)
    (ps_poisson_integral_smooth δ ν) hi (fun _ hz => ps_poisson_integral_pos δ ν hν hz)
    hL (fun _ hz => ps_poisson_integral_laplace δ ν hz)

end Kontorovich.ApollonianLocalGlobal
