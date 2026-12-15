module

public import Kontorovich.ApollonianLocalGlobal.MixingTransfer
import all Kontorovich.ApollonianLocalGlobal.MixingRepTempered
public import TauCeti.RepresentationTheory.SU2.Exhaustion
import TauCeti.RepresentationTheory.Continuous.Character
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Compact-type copies obtained by averaging rank-one operators. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped InnerProductSpace

universe u

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local instance (priority := low) mixingCopiesRealNormedSpace : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

/-- Identify the compact subgroup of the spin realization with the standard `SU(2)`. -/
public def bkCompactSU2Equiv : bkRayleighCompactSubgroup ≃ₜ* TauCeti.SU2 := bkSU2Equiv

private def bkKTypeAverageIntegrand (ρ : BKUnitaryAction V) (n : ℕ) (v : V)
    (i : Fin (n + 1)) (x : EuclideanSpace ℂ (Fin (n + 1))) (k : bkRayleighCompactSubgroup) : V :=
  (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k⁻¹) x i) • ρ.operator k.val v

omit [CompleteSpace V] in
private theorem bkKTypeAverageIntegrand_integrable (ρ : BKUnitaryAction V) (n : ℕ)
    (v : V) (i : Fin (n + 1)) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    Integrable (bkKTypeAverageIntegrand ρ n v i x) bkCHHKHaar := by
  have hcoord : Continuous (fun y : EuclideanSpace ℂ (Fin (n + 1)) => y i) :=
    PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℂ) i
  have hvector : Continuous (fun k : bkRayleighCompactSubgroup =>
      TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k⁻¹) x) :=
    Continuous.clm_apply ((TauCeti.SU2.continuous_symPowerModel n).comp
      (bkCompactSU2Equiv.continuous.comp continuous_inv)) continuous_const
  have hc : Continuous (bkKTypeAverageIntegrand ρ n v i x) :=
    (hcoord.comp hvector).smul ((ρ.strong_continuous v).comp continuous_subtype_val)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def bkKTypeAverage (ρ : BKUnitaryAction V) (n : ℕ) (v : V) (i : Fin (n + 1)) :
    EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∫ k, bkKTypeAverageIntegrand ρ n v i x k ∂bkCHHKHaar
      map_add' := fun x y => by
        simp only [bkKTypeAverageIntegrand, map_add, PiLp.add_apply, add_smul]
        exact integral_add (bkKTypeAverageIntegrand_integrable ρ n v i x)
          (bkKTypeAverageIntegrand_integrable ρ n v i y)
      map_smul' := fun c x => by
        simp only [bkKTypeAverageIntegrand, map_smul, PiLp.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply]
        exact integral_smul c _ }

private theorem bkKTypeAverage_intertwines (ρ : BKUnitaryAction V) (n : ℕ) (v : V)
    (i : Fin (n + 1)) (k : bkRayleighCompactSubgroup) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    bkKTypeAverage ρ n v i (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) =
      ρ.operator k.val (bkKTypeAverage ρ n v i x) := by
  change (∫ h, bkKTypeAverageIntegrand ρ n v i
    (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) h ∂bkCHHKHaar) =
      (ρ.operator k.val).toLinearIsometry
        (∫ h, bkKTypeAverageIntegrand ρ n v i x h ∂bkCHHKHaar)
  rw [← LinearIsometry.integral_comp_comm]
  rw [← integral_mul_left_eq_self (bkKTypeAverageIntegrand ρ n v i
    (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have hτ : TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv (k * h)⁻¹)
        (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) =
      TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv h⁻¹) x := by
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp [mul_inv_rev, mul_assoc]
  change (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv (k * h)⁻¹)
      (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) i) • ρ.operator (k * h).val v =
    ρ.operator k.val
      ((TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv h⁻¹) x i) • ρ.operator h.val v)
  rw [hτ, Subgroup.coe_mul, ρ.map_mul, map_smul]

private theorem bkKTypeAverage_diagonal (n : ℕ) (k : bkRayleighCompactSubgroup) :
    (∑ i : Fin (n + 1), TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k⁻¹)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i) i) = (bkSU2Char n k : ℂ) := by
  change (∑ i : Fin (n + 1), TauCeti.SU2.symPowerModel n (bkSU2Equiv k⁻¹)
    (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i) i) = (bkSU2Char n k : ℂ)
  have hinv := ContRepresentation.character_apply_inv (bkSU2IrrepModel n).rep
    (bkSU2IrrepModel n).continuous_rep (bkSU2IrrepModel n).isUnitary (bkSU2Equiv k)
  rw [bkSU2IrrepModel_char, ← map_inv, ← bkSU2Char_eq_symPowerCharacter,
    ← bkSU2Char_eq_symPowerCharacter, Complex.conj_ofReal] at hinv
  calc
    _ = TauCeti.SU2.symPowerCharacter n (bkSU2Equiv k⁻¹) := by
      rw [← TauCeti.SU2.character_symPowerModel, ContRepresentation.character_apply_eq_sum_inner
        _ _ (EuclideanSpace.basisFun (Fin (n + 1)) ℂ)]
      simp only [EuclideanSpace.basisFun_inner]
    _ = _ := by rw [← bkSU2Char_eq_symPowerCharacter]; exact hinv

private theorem bkKTypeAverage_sum (ρ : BKUnitaryAction V) (n : ℕ) (v : V) :
    ((n : ℂ) + 1) • ∑ i : Fin (n + 1),
      bkKTypeAverage ρ n v i (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i) = bkKTypeProj ρ n v := by
  rw [← bk_isotypic_eq_ktype, bkIsotypicProj_haar ρ n v bkCHHKHaar]
  congr 1
  change (∑ i : Fin (n + 1), ∫ k, bkKTypeAverageIntegrand ρ n v i
      (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i) k ∂bkCHHKHaar) = _
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    bkKTypeAverageIntegrand_integrable ρ n v i (EuclideanSpace.basisFun (Fin (n + 1)) ℂ i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [bkKTypeAverageIntegrand, ← Finset.sum_smul, bkKTypeAverage_diagonal]

/-- A nonzero compact-type projection in a closed invariant subspace yields a copy there. -/
public theorem bk_exists_ktype_intertwiner_in (ρ : BKUnitaryAction V) (n : ℕ)
    (W : Submodule ℂ V) (hW : IsClosed (W : Set V))
    (hKW : ∀ (k : bkRayleighCompactSubgroup) (x : V), x ∈ W → ρ.operator k.val x ∈ W)
    (v : V) (hv : v ∈ W) (hproj : bkKTypeProj ρ n v ≠ 0) :
    ∃ T : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] V, T ≠ 0 ∧ (∀ x, T x ∈ W) ∧
      ∀ (k : bkRayleighCompactSubgroup) x,
        T (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) = ρ.operator k.val (T x) := by
  classical
  have hex : ∃ i : Fin (n + 1), bkKTypeAverage ρ n v i ≠ 0 := by
    by_contra h
    apply hproj
    rw [← bkKTypeAverage_sum]
    have hi (i : Fin (n + 1)) : bkKTypeAverage ρ n v i = 0 :=
      not_not.mp (fun hneq => h ⟨i, hneq⟩)
    simp [hi]
  obtain ⟨i, hi⟩ := hex
  refine ⟨bkKTypeAverage ρ n v i, hi, ?_, bkKTypeAverage_intertwines ρ n v i⟩
  intro x
  change (∫ k, bkKTypeAverageIntegrand ρ n v i x k ∂bkCHHKHaar) ∈ W
  exact (W.restrictScalars ℝ).convex.integral_mem hW
    (Filter.Eventually.of_forall fun k => W.smul_mem _ (hKW k v hv))
    (bkKTypeAverageIntegrand_integrable ρ n v i x)

/-- A nonzero compact-type projection yields a nonzero intertwiner from the standard model. -/
public theorem bk_exists_ktype_intertwiner (ρ : BKUnitaryAction V) (n : ℕ)
    (hproj : bkKTypeProj ρ n ≠ 0) :
    ∃ T : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] V, T ≠ 0 ∧
      ∀ (k : bkRayleighCompactSubgroup) x,
        T (TauCeti.SU2.symPowerModel n (bkCompactSU2Equiv k) x) = ρ.operator k.val (T x) := by
  classical
  have hex : ∃ v, bkKTypeProj ρ n v ≠ 0 := by
    by_contra h
    apply hproj
    apply ContinuousLinearMap.ext
    intro v
    exact not_not.mp (fun hv => h ⟨v, hv⟩)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨T, hT, _, hintertwines⟩ := bk_exists_ktype_intertwiner_in ρ n ⊤
    isClosed_univ (fun _ _ _ => Submodule.mem_top) v Submodule.mem_top hv
  exact ⟨T, hT, hintertwines⟩

end Kontorovich.ApollonianLocalGlobal
