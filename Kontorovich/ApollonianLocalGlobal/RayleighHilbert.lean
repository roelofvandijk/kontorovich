module

public import Kontorovich.ApollonianLocalGlobal.DualityModel
public import Kontorovich.ApollonianLocalGlobal.RayleighFell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.NormNum

/-! Hilbert-space hypotheses for the irreducible direct integral in BK §4.3,
including the trivial endpoint of the spherical family. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ENNReal InnerProductSpace
open MeasureTheory

theorem bk_spherical_coefficient_one (s : ℝ) : bkSphericalCoefficient s 1 = 1 := by
  norm_num [bkSphericalCoefficient, bkFrobenius, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]

theorem bk_spherical_coefficient_parameter_two (g : BKSpinGroup) :
    bkSphericalCoefficient 2 g = 1 := by
  unfold bkSphericalCoefficient
  dsimp only
  split
  · rfl
  · rename_i ht
    simp [show (2 : ℝ) - 1 = 1 by norm_num, Real.sinh_ne_zero.mpr ht]

theorem bk_rayleigh_nontrivial_of_spherical {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (s : ℝ) (hweak : bkWeaklyContainsSpherical ρ s) : Nontrivial V := by
  obtain ⟨m, v, hv⟩ := hweak {1} isCompact_singleton (1/2) (by norm_num)
  have h : ∃ i, v i ≠ 0 := by
    by_contra! h
    have h1 := hv 1 (by simp)
    norm_num [h, bk_spherical_coefficient_one] at h1
  obtain ⟨i, hi⟩ := h
  exact nontrivial_of_ne (v i) 0 hi

theorem bk_rayleigh_complement_secondCountable
    (q : ℕ) (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ) :
    SecondCountableTopology V := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : SigmaCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SigmaCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).sigmaCompactSpace
  let _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ : SigmaFinite model.μ := inferInstance
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (BKSpinQuotientL2 model.μ model.F) := inferInstance
  exact model.embed.isometry.isEmbedding.secondCountableTopology

def bkRayleighTrivialAction : BKUnitaryAction ℂ where
  operator := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  map_one := by
    intro x
    rfl
  map_mul := by
    intro g h x
    rfl
  strong_continuous := fun _ => continuous_const

/-- At `s = 2` the spherical model is the cyclic trivial representation. -/
theorem bk_rayleigh_fell_gram_parameter_two {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (hweak : bkWeaklyContainsSpherical ρ 2)
    (n : ℕ) (u : Fin n → ℂ) (K : Set BKSpinGroup) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → Fin n → V), ∀ a b, ∀ g ∈ K,
      ‖⟪u a, u b⟫_ℂ - ∑ r, ⟪ρ.operator g (w r a), w r b⟫_ℂ‖ < ε := by
  have hcoeff (g : BKSpinGroup) :
      ⟪bkRayleighTrivialAction.operator g 1, (1 : ℂ)⟫_ℂ = bkSphericalCoefficient 2 g := by
    rw [bk_spherical_coefficient_parameter_two]
    change ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1
    simp
  have hcyc : Dense (Submodule.span ℂ (Set.range
      (fun g => bkRayleighTrivialAction.operator g 1)) : Set ℂ) := by
    have htop : Submodule.span ℂ (Set.range (fun g => bkRayleighTrivialAction.operator g 1)) = ⊤ := by
      apply top_unique
      intro z _
      have h1 : (1 : ℂ) ∈ Submodule.span ℂ (Set.range
          (fun g => bkRayleighTrivialAction.operator g 1)) := Submodule.subset_span ⟨1, rfl⟩
      simpa using Submodule.smul_mem _ z h1
    rw [htop, Submodule.top_coe]
    exact dense_univ
  obtain ⟨m, w, hw⟩ := bk_rayleigh_fell_gram_of_cyclic bkRayleighTrivialAction ρ 1 2 hcoeff
    hcyc hweak n u K hK ε hε
  refine ⟨m, w, fun a b g hg => ?_⟩
  exact hw a b g hg

end Kontorovich.ApollonianLocalGlobal
