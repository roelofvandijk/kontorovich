module
public import Kontorovich.ApollonianLocalGlobal.SpinExponent
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Kontorovich.ApollonianLocalGlobal.SpinCartan
import Kontorovich.ApollonianLocalGlobal.BoundaryAppMeasure

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Matrix

/-- Cartan decomposition in the Euler sections of BK (4.9), citing
Vinogradov [49, (3.4)]. The construction uses the
TauCeti special-linear KAK theorem and PaperLib's Bloch description of
rank-one projectors. The radial coordinate vanishes exactly on SU(2),
and the phase is normalized to the arc `[0, 1)`. -/
theorem apollonian_spin_cartan : Nonempty BisectorCartan := by
  exact spin_cartan_exists

/-- BK Remark 4.2, the exponent bounds needed for the signed level-one lift.
The proof estimates the orbital series directly using the four reflections.
It does not identify this exponent with Hausdorff dimension. -/
theorem apollonian_critical_exponent_bounds (A : BisectorCartan) :
    1 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A ∧
    bisectorCriticalExponent (bkAppendixH3Subgroup 1) A < 2 := by
  obtain ⟨hl,hu⟩ := Growth.exponent_bounds A
  constructor <;> linarith

/-- The angular orbital probabilities in BK (4.3) converge to a probability
giving positive mass to every neighborhood of each parabolic fixed point.
For almost every center and every positive time we use only the upper bound
from the global measure formula (Fraser–Stuart, Theorem 2.2).
The conformal identity is proved separately in BoundaryConformal. -/
theorem spin_boundary_probability_and_cap_bound (A : BisectorCartan)
    (δ : ℝ) (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hd₁ : 1 < δ) (hd₂ : δ < 2) :
    ∃ (M : ℝ) (ν : Measure BisectorSphere), IsProbabilityMeasure ν ∧
      bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν ∧ 0 < M ∧
      (∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
        rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
          M*(Real.exp (-t*δ) * Real.exp (-depth*(δ-rank)))) ∧
      ∀ z : BisectorSphere,
        (∃ g ∈ bkAppendixH3Subgroup 1, g.val ≠ 1 ∧ (g.val-1)^2 = 0 ∧ g.val * spinLine z = spinLine z) →
        ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal :=
  apollonian_spin_boundary_measure A δ hd hd₁ hd₂

end Kontorovich.ApollonianLocalGlobal
