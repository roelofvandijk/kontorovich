module
import Kontorovich.ApollonianLocalGlobal.MixingDecay
import Kontorovich.ApollonianLocalGlobal.GapBaseMain

public import Kontorovich.ApollonianLocalGlobal.DualityModel
import Kontorovich.ApollonianLocalGlobal.RayleighBumpWitness
import Mathlib.Tactic.Linarith

/-! The scalar gap excludes spherical parameters close to δ on every congruence
cover. The distance from δ is uniform in the level. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace ContDiff ENNReal
open MeasureTheory

universe u

/-- The Rayleigh test in the argument of Kontorovich–Oh §5. A smooth
bi-K-invariant kernel turns weak containment at s into a scalar test of
energy at most s(2−s) + ε. -/
theorem bk_spherical_rayleigh_witness
    (q : ℕ) [NeZero q] (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ bkH3)
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (s ε : ℝ) (hs : 1 < s) (hs₂ : s ≤ 2) (hε : 0 < ε)
    (hweak : bkWeaklyContainsSpherical ρ s) :
    ∃ f : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ f bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) f ∧
      IntegrableOn (fun z => f z * f z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity f) D ∧
      bkH3ScalarProduct D f φ = 0 ∧ bkH3ScalarProduct D f f = 1 ∧
      (∫ z in D, bkH3EnergyDensity f z) ≤ s*(2-s)+ε :=
  bk_rayleigh_witness_of_weak_containment q D φ hφ ρ model s ε hs hs₂ hε hweak

/-- A positive scalar gap gives a uniform parameter strictly below
`δ`, with room for the slack in the cited coefficient theorem. -/
private theorem bk_scalar_gap_parameter (δ η : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2) (hη : 0 < η) :
    let τ := δ - min ((δ-1)/2) (η/4)
    1 < τ ∧ τ < δ ∧
      ∀ s : ℝ, τ < s → s*(2-s) < δ*(2-δ)+η := by
  let d := min ((δ-1)/2) (η/4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdδ : d ≤ (δ-1)/2 := min_le_left _ _
  have hdη : d ≤ η/4 := min_le_right _ _
  let τ := δ-d
  have hτ : 1 < τ := by dsimp [τ]; linarith
  refine ⟨hτ, by change τ < δ; dsimp [τ]; linarith, ?_⟩
  intro s hs
  change τ < s at hs
  have hm : 0 < (s-τ)*(s+τ-2) := mul_pos (sub_pos.mpr hs) (by linarith)
  have hscalar : s*(2-s) < τ*(2-τ) := by nlinarith only [hm]
  have hp : 0 ≤ d*(4-2*δ+d) := mul_nonneg hd.le (by linarith)
  have hscalar' : τ*(2-τ) ≤ δ*(2-δ)+2*d := by
    dsimp [τ]
    nlinarith only [hp]
  exact hscalar.trans_le (hscalar'.trans (by linarith))

/-- Deduce the exclusion uniformly in all geometric covers for which
the concrete right regular realization is supplied. -/
theorem bk_spherical_exclusion_at
    (δ η : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2) (hη : 0 < η)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hgap : ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D →
      bkScalarGroundGap q D φ (δ*(2-δ)+η)) :
    let τ := δ - min ((δ-1)/2) (η/4)
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V),
        BKQuotientGroundComplement q D φ ρ →
        ∀ s : ℝ, τ < s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s := by
  intro τ
  obtain ⟨hτ,_,hparam⟩ := bk_scalar_gap_parameter δ η hδ hδ₂ hη
  intro q _ D V _ _ _ ρ model s hs hs₂ hweak
  let ε := (δ*(2-δ)+η-s*(2-s))/2
  have hsep := hparam s hs
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨f, hf, hInv, hL₂, hEnergy, hOrth, hnorm, hup⟩ :=
    bk_spherical_rayleigh_witness q D φ hφ ρ model s ε (hτ.trans hs) hs₂ hε hweak
  have hlo := hgap q D model.scalar_fundamental f hf hInv hL₂ hEnergy hOrth
  rw [hnorm, mul_one] at hlo
  dsimp [ε] at hup
  linarith

theorem bk_uniform_spherical_exclusion_of_scalar_gap
    (δ η : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2) (hη : 0 < η)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hgap : ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D →
      bkScalarGroundGap q D φ (δ*(2-δ)+η)) :
    ∃ τ : ℝ, 1 < τ ∧ τ < δ ∧
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V),
        BKQuotientGroundComplement q D φ ρ →
        ∀ s : ℝ, τ < s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s := by
  obtain ⟨ht,ht',_⟩ := bk_scalar_gap_parameter δ η hδ hδ₂ hη
  exact ⟨_, ht, ht',
    bk_spherical_exclusion_at δ η hδ hδ₂ hη φ hφ hgap⟩

/-- Appendix A's combinatorial transfer and the spherical correspondence
produce the uniform exclusion consumed by `bk_mixing_with_gap`. -/
theorem bk_appendix_uniform_spherical_exclusion
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q],
      HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    (δ : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφNorm : bkH3ScalarProduct D₁ φ φ = 1)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) :
    ∃ τ : ℝ, 1 < τ ∧ τ < δ ∧
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V),
        BKQuotientGroundComplement q D φ ρ →
        ∀ s : ℝ, τ < s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s := by
  obtain ⟨η, hη, hgap'⟩ := bk_scalar_gap_of_expansion hgap δ hδ hδ₂
    D₁ hD₁ φ hφ hφInv hφPos hφNorm hφEigen
  exact bk_uniform_spherical_exclusion_of_scalar_gap δ η hδ hδ₂ hη φ hφ
    (fun q _ D hD => hgap' q D hD)


/-- Convert the uniform exclusion into the uniform Frobenius coefficient
estimate while retaining an exponent strictly below the base parameter.
The same constant works for every compatible cover realization. -/
theorem bk_uniform_mixing_of_spherical_exclusion
    (δ : ℝ) (hδ₂ : δ < 2) (φ : BKH3Coordinates → ℝ)
    (hex : ∃ τ : ℝ, 1 < τ ∧ τ < δ ∧
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V),
        BKQuotientGroundComplement q D φ ρ →
        ∀ s : ℝ, τ < s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s) :
    ∃ Θ : ℝ, 1 < Θ ∧ Θ < δ ∧ ∃ C > 0,
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V), BKQuotientGroundComplement q D φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
            C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  obtain ⟨τ, hτ, hτδ, h⟩ := hex
  let Θ := (τ+δ)/2
  have hτΘ : τ < Θ := by dsimp [Θ]; linarith
  have hΘδ : Θ < δ := by dsimp [Θ]; linarith
  obtain ⟨C, hC, hmix⟩ := bk_mixing_with_gap τ Θ hτ hτΘ (hΘδ.trans hδ₂)
  refine ⟨Θ, hτ.trans hτΘ, hΘδ, C, hC, ?_⟩
  intro q _ D V _ _ _ ρ mod v w g hv hw
  exact hmix ρ (h q D ρ mod) v w g hv hw

end Kontorovich.ApollonianLocalGlobal
