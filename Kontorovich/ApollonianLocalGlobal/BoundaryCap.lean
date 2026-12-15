module
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory

/-- The depth and rank witnesses in the boundary interface allow exactly the
uniform upper exponent `2 * δ - 2`. The extremal witnesses are `t` and `2`. -/
theorem boundary_cap_power_iff
    (ν : Measure BisectorSphere)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : δ ≤ 2) :
    (∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ,
      0 ≤ depth ∧ depth ≤ t ∧ rank ≤ 2 ∧
      (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
        M * (Real.exp (-t * δ) * Real.exp (-depth * (δ - rank)))) ↔
    (∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t →
      (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
        M * Real.exp (-t * (2 * δ - 2))) := by
  constructor
  · intro h
    filter_upwards [h] with z hz
    intro t ht
    obtain ⟨depth, rank, hd, hdt, hr, hbound⟩ := hz t ht
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← Real.exp_add, Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_left (show rank - δ ≤ 2 - δ by linarith) hd
    have h₂ := mul_le_mul_of_nonneg_right hdt (show 0 ≤ 2 - δ by linarith)
    linarith only [h₁.trans h₂]
  · intro h
    filter_upwards [h] with z hz
    intro t ht
    refine ⟨t, 2, ht.le, le_rfl, le_rfl, ?_⟩
    rw [← Real.exp_add, show -t * δ + -t * (δ - 2) = -t * (2 * δ - 2) by ring]
    exact hz t ht

end Kontorovich.ApollonianLocalGlobal
