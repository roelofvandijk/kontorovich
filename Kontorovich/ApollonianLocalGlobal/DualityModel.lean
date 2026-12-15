module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Quotient representation model and scalar ground-gap predicate used by
`SphericalExclusion.lean` and its supporting Rayleigh modules. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace ContDiff ENNReal
open MeasureTheory

universe u

abbrev BKSpinQuotientL2 (μ : Measure BKSpinGroup) (F : Set BKSpinGroup) :=
  Lp ℂ 2 (μ.restrict F)

/-- Realization of the non-ground action inside the right regular
representation on the quotient by the level `q` subgroup. The set of vectors
orthogonal to every translate of `ground` is the orthogonal complement
of its closed cyclic subspace. The scalar projection of the spin Haar
domain has hyperbolic measure up to a single positive normalization. -/
structure BKQuotientGroundComplement (q : ℕ) (D : Set BKH3Coordinates)
    (φ : BKH3Coordinates → ℝ) {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) where
  scalar_fundamental : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D
  μ : Measure BKSpinGroup
  haar : Measure.IsHaarMeasure μ
  F : Set BKSpinGroup
  measurable_F : MeasurableSet F
  fundamental : ∀ᵐ g ∂μ, ∃! h, h ∈ F ∧ ∃ γ : bkAppendixH3Subgroup q, (γ : BKSpinGroup)*g = h
  scalar_measure : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
    Measure.map (fun g => bkH3Act g (0,1)) (μ.restrict F) =
      c • (volume.restrict D).withDensity (fun z => ENNReal.ofReal (1/z.2^3))
  regular : BKUnitaryAction (BKSpinQuotientL2 μ F)
  rep : BKSpinQuotientL2 μ F → BKSpinGroup → ℂ
  rep_ae : ∀ v, rep v =ᵐ[μ.restrict F] v
  rep_invariant : ∀ v (γ : bkAppendixH3Subgroup q) g, rep v ((γ : BKSpinGroup)*g) = rep v g
  right_translation : ∀ g v, rep (regular.operator g v) =ᵐ[μ] fun h => rep v (h*g)
  ground : BKSpinQuotientL2 μ F
  ground_ne_zero : ground ≠ 0
  ground_lift : rep ground =ᵐ[μ] fun g => (φ (bkH3Act g (0,1)) : ℂ)
  embed : V →ₗᵢ[ℂ] BKSpinQuotientL2 μ F
  intertwine : ∀ g v, embed (ρ.operator g v) = regular.operator g (embed v)
  complement : Set.range embed = {v | ∀ g, ⟪regular.operator g ground, v⟫_ℂ = 0}

/-- The test class on the scalar side is exactly the one in the
geometric transfer theorem of `CoverGapDefinitions.lean`. -/
def bkScalarGroundGap (q : ℕ) (D : Set BKH3Coordinates)
    (φ : BKH3Coordinates → ℝ) (gap : ℝ) : Prop :=
  ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
    bkH3Invariant (bkAppendixH3Subgroup q) f →
    IntegrableOn (fun z => f z * f z / z.2^3) D →
    IntegrableOn (bkH3EnergyDensity f) D →
    bkH3ScalarProduct D f φ = 0 →
    gap * bkH3ScalarProduct D f f ≤ ∫ z in D, bkH3EnergyDensity f z

end Kontorovich.ApollonianLocalGlobal
