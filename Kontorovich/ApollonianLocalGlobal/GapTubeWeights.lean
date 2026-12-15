module

public import Kontorovich.ApollonianLocalGlobal.GapGroundEnergy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact

/-! The ground-state and Fermi-density factors in the compact tube estimate. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory

/-- The positive ground-state weight has a positive lower bound on a fixed
compact tube. -/
theorem bkH3_compact_ground_weight_min {N : Set BKH3Coordinates} (hN : IsCompact N)
    (hne : N.Nonempty) {φ : BKH3Coordinates → ℝ} (hφ : ContinuousOn φ N)
    (hpos : ∀ z ∈ N, 0 < φ z) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ N, m ≤ φ z ^ 2 := by
  obtain ⟨z, hz, hmin⟩ := hN.exists_isMinOn hne (hφ.pow 2)
  exact ⟨φ z ^ 2, pow_pos (hpos z hz) _, fun w hw => hmin hw⟩

/-- The unweighted tube integral is bounded by the hyperbolic, ground-state
weighted integral divided by the tube minimum. The Fermi factor is `cosh ρ`. -/
theorem bkTube_integral_le_ground_weighted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {g φ ρ : X → ℝ} {m : ℝ} (hm : 0 < m) (hg : 0 ≤ᵐ[μ] g)
    (hφ : ∀ᵐ z ∂μ, m ≤ φ z ^ 2) (hi : Integrable g μ)
    (hiw : Integrable (fun z => φ z ^ 2 * g z * Real.cosh (ρ z)) μ) :
    (∫ z, g z ∂μ) ≤ (∫ z, φ z ^ 2 * g z * Real.cosh (ρ z) ∂μ) / m := by
  apply (le_div_iff₀ hm).2
  rw [mul_comm _ m, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul m) hiw
  filter_upwards [hg, hφ] with z hgz hφz
  calc
    m * g z ≤ φ z ^ 2 * g z := mul_le_mul_of_nonneg_right hφz hgz
    _ = φ z ^ 2 * g z * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (mul_nonneg (sq_nonneg _) hgz)

end Kontorovich.ApollonianLocalGlobal
