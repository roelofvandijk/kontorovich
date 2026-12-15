module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped BigOperators

/-- At most 125 pairwise (r/2)-separated centres have radius-(r) caps
containing a given point. The packing uses ambient balls of radius (r/4). -/
private theorem bisectorCap_multiplicity (S : Finset BisectorSphere) (y : BisectorSphere)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r / 2 ≤ dist x z) :
    ((S.filter fun x => dist y x < r).card : ℝ) ≤ 125 := by
  classical
  let T := S.filter fun x => dist y x < r
  let B (x : BisectorSphere) := Metric.ball (x : EuclideanSpace ℝ (Fin 3)) (r / 4)
  have hdisj : Set.PairwiseDisjoint (↑T : Set BisectorSphere) B := by
    intro x hx z hz hxz
    apply Metric.ball_disjoint_ball
    change r / 4 + r / 4 ≤ dist x z
    rw [show r / 4 + r / 4 = r / 2 by ring]
    exact hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
  have hsub : (⋃ x ∈ T, B x) ⊆ Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (5 * (r / 4)) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨x, hx, hw⟩ := hw
    have hxy := (Finset.mem_filter.mp hx).2
    rw [dist_comm] at hxy
    change dist (x : EuclideanSpace ℝ (Fin 3)) y < r at hxy
    change dist w (x : EuclideanSpace ℝ (Fin 3)) < r / 4 at hw
    change dist w (y : EuclideanSpace ℝ (Fin 3)) < 5 * (r / 4)
    have htri := dist_triangle w (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))
    linarith
  have hsum : (∑ x ∈ T, volume.real (B x)) ≤
      volume.real (Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (5 * (r / 4))) := by
    rw [← measureReal_biUnion_finset (μ := volume) hdisj
      (fun _ _ => Metric.isOpen_ball.measurableSet) (fun _ _ => measure_ball_ne_top)]
    exact measureReal_mono hsub measure_ball_ne_top
  have hp : 0 < (r / 4) ^ 3 * (Real.pi * 4 / 3) := by positivity
  simp only [B, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 5 * (r / 4)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3),
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [show (5 * (r / 4)) ^ 3 * (Real.pi * 4 / 3) =
    125 * ((r / 4) ^ 3 * (Real.pi * 4 / 3)) by ring] at hsum
  exact le_of_mul_le_mul_right hsum hp

/-- Uniform cap-mass bound for separated centres and any probability measure
on the sphere. -/
theorem bisectorCap_sum_measure_le (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (S : Finset BisectorSphere) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r / 2 ≤ dist x z) :
    (∑ x ∈ S, (ν (bisectorCap x r)).toReal) ≤ 125 := by
  classical
  let f (x : BisectorSphere) : BisectorSphere → ℝ := (bisectorCap x r).indicator 1
  have hm (x : BisectorSphere) : MeasurableSet (bisectorCap x r) :=
    Metric.isOpen_ball.measurableSet
  have hi (x : BisectorSphere) : Integrable (f x) ν :=
    (integrable_const (1 : ℝ)).indicator (hm x)
  calc
    (∑ x ∈ S, (ν (bisectorCap x r)).toReal) = ∫ y, ∑ x ∈ S, f x y ∂ν := by
      rw [integral_finsetSum S (fun x _ => hi x)]
      exact Finset.sum_congr rfl fun x _ => (integral_indicator_one (hm x)).symm
    _ ≤ ∫ _ : BisectorSphere, (125 : ℝ) ∂ν := by
      apply integral_mono (integrable_finsetSum S (fun x _ => hi x)) (integrable_const _)
      intro y
      calc
        (∑ x ∈ S, f x y) = ((S.filter fun x => dist y x < r).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : dist y x < r <;> simp [f, bisectorCap, h]
        _ ≤ 125 := bisectorCap_multiplicity S y hr hsep
    _ = 125 := by simp

end Kontorovich.ApollonianLocalGlobal
