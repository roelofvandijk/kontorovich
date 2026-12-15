module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Kontorovich.ApollonianLocalGlobal.SpinBallChart
import Kontorovich.ApollonianLocalGlobal.SpinFormBounds

/-! Uniform upper bounds for the change in chart height under a fixed spin element. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem h3_height_scale (g : BKH3Spin) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ bkH3, h3Height (bkH3Act g z) ≤ B * h3Height z := by
  refine ⟨max 1 (bisectorFrobeniusSq g), le_max_left _ _, ?_⟩
  intro z hz
  have hbase : ((0, 1) : BKH3Coordinates) ∈ bkH3 := by
    change (0 : ℝ) < 1
    exact zero_lt_one
  let s := spinSimilarity z.1 z.2 hz
  have hs : bkH3Act s (0, 1) = z := by
    simpa using spinSimilarity_act z.1 z.2 hz ((0, 1) : BKH3Coordinates)
  have hnonneg : 0 ≤ bisectorFrobeniusSq s :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  calc
    h3Height (bkH3Act g z) = bisectorFrobeniusSq (g * s) := by
      rw [spin_origin_height, bkH3Act_mul _ _ hbase, hs]
    _ ≤ bisectorFrobeniusSq g * bisectorFrobeniusSq s := bisectorFrobeniusSq_mul_le g s
    _ ≤ max 1 (bisectorFrobeniusSq g) * bisectorFrobeniusSq s :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg
    _ = _ := by rw [spin_origin_height s, hs]

end Kontorovich.ApollonianLocalGlobal
