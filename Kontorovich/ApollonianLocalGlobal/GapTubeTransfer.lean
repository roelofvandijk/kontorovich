module

public import Kontorovich.ApollonianLocalGlobal.GapTubePath
public import Kontorovich.ApollonianLocalGlobal.GapTubeFibre

/-! Combining the cross-section estimate with expansion in each regular fibre. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped BigOperators

/-- Kim's cross-section comparison for the Apollonian fibres. A family
of generator paths with length bounded by `L` and squared derivative integral
bounded by `C * E` controls the integrated fibre variance uniformly in `q`. -/
theorem bkAppendixFibre_variance_le_of_tubes {q : ℕ} [NeZero q]
    {ε L C E : ℝ} (hL : 0 ≤ L) (hgap : HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    (u : BKH3Coordinates → ℝ) (hu : bkH3Invariant (bkAppendixH3Subgroup q) u)
    (μ : Measure BKH3Coordinates) (hμ : ∀ᵐ z ∂μ, z ∈ bkH3)
    (hvar : Integrable (bkAppendixFibreVariance q u) μ)
    (γ : bkAppendixGroup → BKH3Coordinates → ℝ → BKH3Coordinates)
    (l : bkAppendixGroup → BKH3Coordinates → ℝ)
    (d : bkAppendixGroup → BKH3Coordinates → BKAppendixQuotient q → ℝ → ℝ)
    (hends : ∀ a : bkAppendixGroup, a.val ∈ bkAppendixGenerators → ∀ᵐ z ∂μ,
      γ a z 0 = z ∧ γ a z (l a z) = bkH3Act (bkAppendixSpinEmbedding a.val) z)
    (hpath : ∀ a : bkAppendixGroup, a.val ∈ bkAppendixGenerators → ∀ᵐ z ∂μ,
      0 ≤ l a z ∧ l a z ≤ L ∧ ∀ x,
        ContinuousOn (fun t => bkAppendixFibre q u (γ a z t) x) (Icc 0 (l a z)) ∧
        (∀ t ∈ Ioo 0 (l a z), HasDerivAt (fun v => bkAppendixFibre q u (γ a z v) x) (d a z x t) t) ∧
        IntervalIntegrable (d a z x) volume 0 (l a z) ∧
        IntervalIntegrable (fun t => d a z x t ^ 2) volume 0 (l a z))
    (hdisp : ∀ a : bkAppendixGroup, a.val ∈ bkAppendixGenerators →
      Integrable (bkAppendixFibreDisplacement q u a) μ)
    (henergy : ∀ a : bkAppendixGroup, a.val ∈ bkAppendixGenerators →
      Integrable (fun z => ∑ x, ∫ t in 0..l a z, d a z x t ^ 2) μ ∧
      (∫ z, ∑ x, (∫ t in 0..l a z, d a z x t ^ 2) ∂μ) ≤ C * E) :
    ε * (∫ z, bkAppendixFibreVariance q u z ∂μ) ≤ ((L * C) * E) / 2 := by
  apply bkAppendixFibre_variance_le_of_generator_displacements hgap u hu μ hμ hvar
  intro a ha
  let v (z : BKH3Coordinates) (x : BKAppendixQuotient q) (t : ℝ) :=
    bkAppendixFibre q u (γ a z t) x
  have heq : (fun z => ∑ x, (v z x (l a z) - v z x 0) ^ 2) =ᵐ[μ]
      bkAppendixFibreDisplacement q u a := by
    filter_upwards [hends a ha] with z hz
    simp only [v, bkAppendixFibreDisplacement, hz.1, hz.2]
  obtain ⟨hi, hI⟩ := henergy a ha
  refine ⟨hdisp a ha, ?_⟩
  rw [← integral_congr_ae heq]
  exact bkTube_sq_displacement μ v (d a) (l a) (hpath a ha)
    ((hdisp a ha).congr heq.symm) hi hI hL

end Kontorovich.ApollonianLocalGlobal
