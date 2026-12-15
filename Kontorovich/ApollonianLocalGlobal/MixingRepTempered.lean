module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import PaperLib.RepresentationTheory.Compact.PeterWeylCharInterop.IsotypicProjectionSchurBridge
import TauCeti.RepresentationTheory.SU2.Exhaustion
import TauCeti.RepresentationTheory.SU2.Weyl.Integration
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tempered Matrix-Coefficient Decay on the Non-Spherical Subspace of `SL₂(ℂ)`

Proves the Cowling–Haagerup–Howe [18] / Kontorovich–Oh Prop. 5.3 tempered matrix-coefficient bound
on the non-spherical subspace `bkNonSphericalSubspace ρ` (`V^K = {0}`) of any strongly continuous
unitary action `ρ : BKUnitaryAction V` of `SL₂(ℂ)`.
-/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ComplexConjugate InnerProductSpace ContDiff Matrix ENNReal
open MeasureTheory Filter Topology

universe u

local instance (priority := low) mixingTemperedRealNormedSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val
    (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

/-! ## Section 1: `SU(2)` Isotypic Projections and Casimir Sobolev Bridge -/

section SU2Isotypic

private theorem bkCompact_coe_continuous :
    Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
    continuous_subtype_val

/-- Continuous group isomorphism between `bkRayleighCompactSubgroup` and `TauCeti.SU2`. -/
private def bkSU2Equiv : bkRayleighCompactSubgroup ≃ₜ* TauCeti.SU2 where
  toFun k := ⟨(k.val : BisectorMatrix),
    Matrix.mem_unitaryGroup_iff'.mpr k.property, k.val.det_coe⟩
  invFun u := ⟨Matrix.SpecialLinearGroup.mk u.val u.property.2,
    Matrix.mem_unitaryGroup_iff'.mp u.property.1⟩
  left_inv k := by ext i j; rfl
  right_inv u := by ext i j; rfl
  map_mul' k₁ k₂ := by ext i j; rfl
  continuous_toFun := Continuous.subtype_mk bkCompact_coe_continuous _
  continuous_invFun := by
    have h1 : Continuous (fun u : TauCeti.SU2 => Matrix.SpecialLinearGroup.mk u.val (by exact u.property.2)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous_iff.mpr
        continuous_subtype_val
    exact h1.subtype_mk _

private instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

private instance : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

private instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

private instance : SecondCountableTopology TauCeti.SU2 :=
  bkSU2Equiv.symm.toHomeomorph.isEmbedding.secondCountableTopology

private def bkSU2Haar : Measure bkRayleighCompactSubgroup :=
  Measure.map bkSU2Equiv.symm (TauCeti.haarProb TauCeti.SU2)

private theorem bkSU2Equiv_symm_measurable : Measurable (bkSU2Equiv.symm : TauCeti.SU2 → _) :=
  bkSU2Equiv.symm.continuous.measurable

private theorem bkSU2Equiv_measurable : Measurable (bkSU2Equiv : bkRayleighCompactSubgroup → _) :=
  bkSU2Equiv.continuous.measurable

private theorem bkSU2Equiv_symm_mp :
    MeasurePreserving bkSU2Equiv.symm (TauCeti.haarProb TauCeti.SU2) bkSU2Haar :=
  ⟨bkSU2Equiv_symm_measurable, rfl⟩

private theorem bkSU2Equiv_mp :
    MeasurePreserving bkSU2Equiv bkSU2Haar (TauCeti.haarProb TauCeti.SU2) :=
  ⟨bkSU2Equiv_measurable, by
    rw [bkSU2Haar, Measure.map_map bkSU2Equiv_measurable bkSU2Equiv_symm_measurable]
    have hc : ((bkSU2Equiv : _ → _) ∘ (bkSU2Equiv.symm : _ → _)) = id :=
      funext fun u => bkSU2Equiv.apply_symm_apply u
    rw [hc, Measure.map_id]⟩

private instance : IsProbabilityMeasure bkSU2Haar :=
  ⟨by rw [bkSU2Haar, Measure.map_apply bkSU2Equiv_symm_measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private instance : bkSU2Haar.IsMulLeftInvariant := ⟨fun k => by
  rw [bkSU2Haar, Measure.map_map (continuous_const_mul k).measurable bkSU2Equiv_symm_measurable]
  have hc : ((fun x => k * x) ∘ (bkSU2Equiv.symm : _ → _)) =
      ((bkSU2Equiv.symm : _ → _) ∘ fun u => bkSU2Equiv k * u) :=
    funext fun u => by simp [Function.comp, map_mul]
  rw [hc, ← Measure.map_map bkSU2Equiv_symm_measurable
    (continuous_const_mul (bkSU2Equiv k)).measurable,
    map_mul_left_eq_self (TauCeti.haarProb TauCeti.SU2)]⟩

private instance : bkSU2Haar.IsMulRightInvariant := ⟨fun k => by
  rw [bkSU2Haar, Measure.map_map (continuous_mul_const k).measurable bkSU2Equiv_symm_measurable]
  have hc : ((fun x => x * k) ∘ (bkSU2Equiv.symm : _ → _)) =
      ((bkSU2Equiv.symm : _ → _) ∘ fun u => u * bkSU2Equiv k) :=
    funext fun u => by simp [Function.comp, map_mul]
  rw [hc, ← Measure.map_map bkSU2Equiv_symm_measurable
    (continuous_mul_const (bkSU2Equiv k)).measurable,
    map_mul_right_eq_self (TauCeti.haarProb TauCeti.SU2)]⟩

private instance : bkSU2Haar.IsInvInvariant := ⟨by
  change Measure.map Inv.inv bkSU2Haar = bkSU2Haar
  rw [bkSU2Haar, Measure.map_map continuous_inv.measurable bkSU2Equiv_symm_measurable]
  have hc : (Inv.inv ∘ (bkSU2Equiv.symm : _ → _)) = ((bkSU2Equiv.symm : _ → _) ∘ Inv.inv) :=
    funext fun u => by simp [Function.comp, map_inv]
  rw [hc, ← Measure.map_map bkSU2Equiv_symm_measurable continuous_inv.measurable]
  have hinv : Measure.map Inv.inv (TauCeti.haarProb TauCeti.SU2) = TauCeti.haarProb TauCeti.SU2 :=
    Measure.inv_eq_self (TauCeti.haarProb TauCeti.SU2)
  rw [hinv]⟩

private theorem bkSU2Char_continuous (m : ℕ) :
    Continuous (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ)) :=
  Complex.continuous_ofReal.comp ((Polynomial.Chebyshev.U ℝ m).continuous.comp
    (Complex.continuous_re.comp ((continuous_apply 0).comp
      ((continuous_apply 0).comp bkCompact_coe_continuous))))

private theorem bkSU2Char_eq_symPowerCharacter (m : ℕ) (k : bkRayleighCompactSubgroup) :
    (bkSU2Char m k : ℂ) = TauCeti.SU2.symPowerCharacter m (bkSU2Equiv k) := by
  rw [TauCeti.SU2.symPowerCharacter_apply, TauCeti.SU2.character_symPower_eq_chebyshevU_eval]
  unfold bkSU2Char
  have h11 : k.val 1 1 = star (k.val 0 0) := by
    have hdet : k.val 0 0 * k.val 1 1 - k.val 0 1 * k.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two, k.val.det_coe]
    have h00 := congrFun (congrFun (bk_rayleigh_compact_mul_adjoint k) 0) 0
    have h10 := congrFun (congrFun (bk_rayleigh_compact_mul_adjoint k) 1) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
    have hid : k.val 1 1 = (k.val 0 0 * k.val 1 1 - k.val 0 1 * k.val 1 0) * star (k.val 0 0) +
        k.val 0 1 * (k.val 1 0 * star (k.val 0 0) + k.val 1 1 * star (k.val 0 1)) +
        k.val 1 1 * (1 - (k.val 0 0 * star (k.val 0 0) + k.val 0 1 * star (k.val 0 1))) := by ring
    rw [hdet, h10, h00] at hid; simpa using hid
  have htr : Matrix.trace ((bkSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) / 2 =
      ((k.val 0 0).re : ℂ) := by
    have hv : Matrix.trace ((bkSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        k.val 0 0 + k.val 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]; rfl
    rw [hv, h11, Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [htr]
  have hev := congrArg (Polynomial.eval (algebraMap ℝ ℂ (k.val 0 0).re))
    (Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ) m)
  rw [Polynomial.eval_map_apply] at hev; exact hev

private noncomputable def bkSU2IrrepEquiv (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))))) :=
  (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel m) (TauCeti.SU2.continuous_symPowerModel m)).choose

private noncomputable def bkSU2IrrepModel (m : ℕ) : TauCeti.IrrepModel ℂ TauCeti.SU2 where
  dim := Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1)))
  rep := (bkSU2IrrepEquiv m).congr (TauCeti.SU2.symPowerModel m)
  continuous_rep := ContinuousLinearEquiv.continuous_congr (bkSU2IrrepEquiv m)
    (TauCeti.SU2.continuous_symPowerModel m)
  isUnitary := (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel m) (TauCeti.SU2.continuous_symPowerModel m)).choose_spec
  isIrreducible := ContinuousLinearEquiv.isIrreducible_congr (bkSU2IrrepEquiv m)
    (TauCeti.SU2.isIrreducible_symPowerModel m)

private theorem bkSU2IrrepModel_char (m : ℕ) :
    ContRepresentation.character (bkSU2IrrepModel m).rep (bkSU2IrrepModel m).continuous_rep =
      TauCeti.SU2.symPowerCharacter m := by
  rw [← TauCeti.SU2.character_symPowerModel m]
  exact ContinuousLinearEquiv.character_congr (bkSU2IrrepEquiv m) (bkSU2IrrepModel m).continuous_rep

private theorem bkSU2IrrepModel_pairwise_inequiv :
    Pairwise fun i j : ℕ =>
      IsEmpty (_root_.ContRepresentation.Equiv (bkSU2IrrepModel i).rep (bkSU2IrrepModel j).rep) := by
  intro i j hij; refine ⟨fun e => hij ?_⟩
  have h1 := (TauCeti.SU2.symPowerModel i).congrEquiv (bkSU2IrrepEquiv i)
  have h2 := (TauCeti.SU2.symPowerModel j).congrEquiv (bkSU2IrrepEquiv j)
  exact (TauCeti.SU2.nonempty_equiv_symPower_iff i j).mp
    ⟨(TauCeti.SU2.symPowerModelEquiv i).trans
      ((ContRepresentation.nonempty_equiv_iff.mp ⟨h1.trans (e.trans h2.symm)⟩).some.trans
        (TauCeti.SU2.symPowerModelEquiv j).symm)⟩

private theorem bkSU2IrrepModel_kernel (d : ℕ) (u : TauCeti.SU2) :
    ContRepresentation.isotypicKernel (bkSU2IrrepModel d).rep (bkSU2IrrepModel d).continuous_rep u =
      ((d : ℂ) + 1) * TauCeti.SU2.symPowerCharacter d u := by
  have hk_real : star (TauCeti.SU2.symPowerCharacter d u) = TauCeti.SU2.symPowerCharacter d u := by
    have hu := bkSU2Char_eq_symPowerCharacter d (bkSU2Equiv.symm u)
    rw [bkSU2Equiv.apply_symm_apply] at hu; rw [← hu]; simp
  rw [ContRepresentation.isotypicKernel_apply, bkSU2IrrepModel_char, hk_real,
    finrank_euclideanSpace_fin]
  simp [bkSU2IrrepModel]

private theorem bkSU2Char_conv_eq_ite (m n : ℕ) (k : bkRayleighCompactSubgroup) :
    ((m : ℂ) + 1) * ((n : ℂ) + 1) *
      ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂bkSU2Haar =
    if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0 := by
  have hconv := congrArg (fun f : C(TauCeti.SU2, ℂ) => f (bkSU2Equiv k))
    (RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_eq_ite
      bkSU2IrrepModel bkSU2IrrepModel_pairwise_inequiv m n)
  rw [TauCeti.continuousConv_apply_eq_integral_mul_inv] at hconv
  have hleft : (∫ h : bkRayleighCompactSubgroup,
      ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) *
        (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂bkSU2Haar) =
      ∫ y : TauCeti.SU2,
        ContRepresentation.isotypicKernel (bkSU2IrrepModel m).rep
          (bkSU2IrrepModel m).continuous_rep (bkSU2Equiv k * y⁻¹) *
        ContRepresentation.isotypicKernel (bkSU2IrrepModel n).rep
          (bkSU2IrrepModel n).continuous_rep y ∂TauCeti.haarProb TauCeti.SU2 := by
    conv_rhs =>
      rw [← MeasureTheory.integral_mul_right_eq_self _ (bkSU2Equiv k),
        ← MeasureTheory.integral_inv_eq_self]
    have hsub : (∫ u : TauCeti.SU2,
        ContRepresentation.isotypicKernel (bkSU2IrrepModel m).rep
          (bkSU2IrrepModel m).continuous_rep (bkSU2Equiv k * (u⁻¹ * bkSU2Equiv k)⁻¹) *
        ContRepresentation.isotypicKernel (bkSU2IrrepModel n).rep
          (bkSU2IrrepModel n).continuous_rep (u⁻¹ * bkSU2Equiv k) ∂TauCeti.haarProb TauCeti.SU2) =
        ∫ u : TauCeti.SU2,
          ((m : ℂ) + 1) * TauCeti.SU2.symPowerCharacter m u *
          (((n : ℂ) + 1) * TauCeti.SU2.symPowerCharacter n (u⁻¹ * bkSU2Equiv k))
            ∂TauCeti.haarProb TauCeti.SU2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by
        simp only [bkSU2IrrepModel_kernel, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul])
    rw [hsub, ← bkSU2Equiv_mp.integral_comp bkSU2Equiv.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
      simp [bkSU2Char_eq_symPowerCharacter, map_mul, map_inv])
  rw [show ((m : ℂ) + 1) * ((n : ℂ) + 1) *
        ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂bkSU2Haar =
        ∫ h, ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) *
          (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂bkSU2Haar by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring),
    hleft, hconv]
  split_ifs with hmn
  · subst hmn; rw [bkSU2IrrepModel_kernel, ← bkSU2Char_eq_symPowerCharacter]
  · simp

private theorem bkSU2Char_abs_le (m : ℕ) (k : bkRayleighCompactSubgroup) :
    |bkSU2Char m k| ≤ (m : ℝ) + 1 := by
  have h2 := ContRepresentation.norm_character_apply_le
    (bkSU2IrrepModel m).rep (bkSU2IrrepModel m).continuous_rep
    (bkSU2IrrepModel m).isUnitary (bkSU2Equiv k)
  rw [bkSU2IrrepModel_char, ← bkSU2Char_eq_symPowerCharacter m k,
    Complex.norm_real, Real.norm_eq_abs] at h2
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (bkSU2IrrepModel m).dim)) = m + 1 := by
    rw [finrank_euclideanSpace_fin]; exact finrank_euclideanSpace_fin
  rw [hdim] at h2
  simpa using h2

private theorem bkSU2Char_conj (m : ℕ) (k h : bkRayleighCompactSubgroup) :
    bkSU2Char m (k * h * k⁻¹) = bkSU2Char m h := by
  have h1 := bkSU2Char_eq_symPowerCharacter m (k * h * k⁻¹)
  have h2 := bkSU2Char_eq_symPowerCharacter m h
  rw [map_mul bkSU2Equiv, map_mul bkSU2Equiv, map_inv bkSU2Equiv] at h1
  have hconj : TauCeti.SU2.symPowerCharacter m (bkSU2Equiv k * bkSU2Equiv h * (bkSU2Equiv k)⁻¹) =
      TauCeti.SU2.symPowerCharacter m (bkSU2Equiv h) := by
    simp only [TauCeti.SU2.symPowerCharacter_apply]
    exact Representation.char_conj (TauCeti.SU2.symPower m) (bkSU2Equiv h) (bkSU2Equiv k)
  exact Complex.ofReal_injective (h1.trans (hconj.trans h2.symm))

private theorem bkIsotypicProj_integrable {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) (m : ℕ) (v : V) :
    Integrable (fun k : bkRayleighCompactSubgroup =>
      (bkSU2Char m k : ℂ) • ρ.operator k.val v) bkSU2Haar :=
  ((bkSU2Char_continuous m).smul ((ρ.strong_continuous v).comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `m`-th `SU(2)` isotypic projection `P_m v = (m + 1) ∫_K χ_m(k) ρ(k) v dk`. -/
def bkIsotypicProj {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (m : ℕ) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => ((m : ℂ) + 1) •
        ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar
      map_add' := fun v w => by
        simp only [map_add, smul_add,
          integral_add (bkIsotypicProj_integrable ρ m v) (bkIsotypicProj_integrable ρ m w)]
      map_smul' := fun c v => by
        simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (((m : ℝ) + 1) ^ 2) fun v => by
      change ‖((m : ℂ) + 1) • ∫ k : bkRayleighCompactSubgroup,
          (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar‖ ≤ _
      rw [norm_smul, show ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 by
        rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      have hint_le : ‖∫ k : bkRayleighCompactSubgroup,
          (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar‖ ≤ ((m : ℝ) + 1) * ‖v‖ := by
        refine (norm_integral_le_of_norm_le_const (C := ((m : ℝ) + 1) * ‖v‖)
          (Filter.Eventually.of_forall fun k => ?_)).trans_eq ?_
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, (ρ.operator k.val).norm_map]
          exact mul_le_mul_of_nonneg_right (bkSU2Char_abs_le m k) (norm_nonneg v)
        · simp [Measure.real, measure_univ]
      calc ((m : ℝ) + 1) * ‖∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar‖
          ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * ‖v‖) := by gcongr
        _ = ((m : ℝ) + 1) ^ 2 * ‖v‖ := by ring

private theorem bkIsotypicProj_inner {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪bkIsotypicProj ρ m v, w⟫_ℂ =
      ((m : ℂ) + 1) * ∫ k : bkRayleighCompactSubgroup,
        (bkSU2Char m k : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar := by
  unfold bkIsotypicProj
  change ⟪((m : ℂ) + 1) • ∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar, w⟫_ℂ = _
  rw [inner_smul_left, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp]
  congr 1
  rw [← inner_conj_symm (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkSU2Haar) w,
    ← integral_inner (bkIsotypicProj_integrable ρ m v) w, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only; rw [inner_conj_symm, inner_smul_left, Complex.conj_ofReal])

private theorem bkIsotypicProj_selfAdjoint {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪bkIsotypicProj ρ m v, w⟫_ℂ = ⟪v, bkIsotypicProj ρ m w⟫_ℂ := by
  rw [bkIsotypicProj_inner, ← inner_conj_symm, bkIsotypicProj_inner, map_mul,
    show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, ← integral_conj,
    ← MeasureTheory.integral_inv_eq_self]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only
    rw [map_mul, Complex.conj_ofReal, bkSU2Char_inv, inner_conj_symm, Subgroup.coe_inv,
      bkUnitaryAction_inner_inv, inv_inv])

private theorem bkIsotypicProj_comm_k {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ)
    (k : bkRayleighCompactSubgroup) (v : V) :
    ρ.operator k.val (bkIsotypicProj ρ m v) = bkIsotypicProj ρ m (ρ.operator k.val v) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [bkUnitaryAction_inner_inv, bkIsotypicProj_inner, bkIsotypicProj_inner]
  congr 1
  rw [← MeasureTheory.integral_mul_left_eq_self _ k⁻¹, ← MeasureTheory.integral_mul_right_eq_self _ k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  have hconj : bkSU2Char m (k⁻¹ * (h * k)) = bkSU2Char m h := by
    simpa [mul_assoc] using bkSU2Char_conj m k⁻¹ h
  rw [hconj]; congr 1
  rw [show (k⁻¹ * (h * k)).val = k.val⁻¹ * h.val * k.val by simp [mul_assoc],
    ρ.map_mul, ρ.map_mul, (ρ.operator k.val⁻¹).inner_map_map]

private theorem bkIsotypicProj_comp {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (m n : ℕ) (v : V) :
    bkIsotypicProj ρ m (bkIsotypicProj ρ n v) = if m = n then bkIsotypicProj ρ m v else 0 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [bkIsotypicProj_inner]
  have hinner (h : bkRayleighCompactSubgroup) :
      ⟪ρ.operator h.val (bkIsotypicProj ρ n v), w⟫_ℂ =
      ((n : ℂ) + 1) * ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar := by
    rw [bkUnitaryAction_inner_inv, bkIsotypicProj_inner]
    congr 1; rw [← MeasureTheory.integral_mul_left_eq_self _ h⁻¹]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      dsimp only
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ρ.map_mul, (ρ.operator h.val⁻¹).inner_map_map])
  simp_rw [hinner]
  have hF_int : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (bkSU2Char n (p.1⁻¹ * p.2) : ℂ) *
        ⟪ρ.operator p.2.val v, w⟫_ℂ) (bkSU2Haar.prod bkSU2Haar) :=
    ((((continuous_const.mul ((bkSU2Char_continuous m).comp continuous_fst)).mul
      ((bkSU2Char_continuous n).comp (continuous_fst.inv.mul continuous_snd))).mul
      (((ρ.strong_continuous v).comp (continuous_subtype_val.comp continuous_snd)).inner
        continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs : ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) *
        ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar) ∂bkSU2Haar =
      ∫ h, ∫ k, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) *
        (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar ∂bkSU2Haar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ k, ∫ h, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) *
        (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar ∂bkSU2Haar) =
      ∫ k, (if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0) *
        ⟪ρ.operator k.val v, w⟫_ℂ ∂bkSU2Haar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← bkSU2Char_conv_eq_ite m n k, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hrhs]; split_ifs with hmn
  · rw [bkIsotypicProj_inner, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  · simp

private theorem bkIsotypicProj_pairwise_orth {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) :
    Pairwise fun m n => ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ n v⟫_ℂ = 0 := fun _ _ hmn => by
  dsimp only
  rw [bkIsotypicProj_selfAdjoint, bkIsotypicProj_comp, ite_eq_right hmn, inner_zero_right]

private theorem bkIsotypicProj_zero_mem_kFixed {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) :
    bkIsotypicProj ρ 0 v ∈ bkKFixedSubspace ρ := fun k => by
  refine ext_inner_right ℂ fun w => ?_
  rw [bkUnitaryAction_inner_inv, bkIsotypicProj_inner, bkIsotypicProj_inner]
  congr 1; rw [← MeasureTheory.integral_mul_left_eq_self _ k⁻¹]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
    dsimp only
    simp [bkSU2Char, Subgroup.coe_mul, ρ.map_mul, bkUnitaryAction_inner_inv])

private def bkAvgClassFun {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (r : V) : C(TauCeti.SU2, ℂ) where
  toFun x := ∫ h : bkRayleighCompactSubgroup,
    ⟪ρ.operator (h.val * (bkSU2Equiv.symm x).val * h.val⁻¹) r, r⟫_ℂ ∂bkSU2Haar
  continuous_toFun := by
    refine continuous_of_dominated (bound := fun _ => ‖r‖ ^ 2) ?_ ?_ (integrable_const _) ?_
    · intro x
      exact (((ρ.strong_continuous r).comp
        (((continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv))).inner
          continuous_const).aestronglyMeasurable
    · intro _; exact Filter.Eventually.of_forall fun h =>
        (norm_inner_le_norm _ _).trans_eq (by rw [(ρ.operator _).norm_map]; ring)
    · exact Filter.Eventually.of_forall fun h =>
        ((ρ.strong_continuous r).comp
          ((continuous_const.mul (continuous_subtype_val.comp bkSU2Equiv.symm.continuous)).mul
            continuous_const)).inner continuous_const

private theorem bkAvgClassFun_conj {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (r : V) (u g : TauCeti.SU2) :
    bkAvgClassFun ρ r (g * u * g⁻¹) = bkAvgClassFun ρ r u := by
  change (∫ h, ⟪ρ.operator (h.val * (bkSU2Equiv.symm (g * u * g⁻¹)).val * h.val⁻¹) r, r⟫_ℂ
    ∂bkSU2Haar) = _
  rw [← MeasureTheory.integral_mul_right_eq_self _ (bkSU2Equiv.symm g)⁻¹]
  exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
    dsimp only
    have hmul : (h * (bkSU2Equiv.symm g)⁻¹).val * (bkSU2Equiv.symm (g * u * g⁻¹)).val *
        (h * (bkSU2Equiv.symm g)⁻¹).val⁻¹ = h.val * (bkSU2Equiv.symm u).val * h.val⁻¹ := by
      simp [map_mul, map_inv, mul_assoc]
    rw [hmul])

private theorem bkAvgClassFun_orth_char {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) {r : V}
    (hr : ∀ m : ℕ, bkIsotypicProj ρ m r = 0) (m : ℕ) :
    ∫ x : TauCeti.SU2, bkAvgClassFun ρ r x * TauCeti.SU2.symPowerCharacter m x
      ∂TauCeti.haarProb TauCeti.SU2 = 0 := by
  rw [← bkSU2Equiv_mp.integral_comp bkSU2Equiv.toHomeomorph.measurableEmbedding]
  have hswap : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ⟪ρ.operator (p.2.val * p.1.val * p.2.val⁻¹) r, r⟫_ℂ * (bkSU2Char m p.1 : ℂ))
      (bkSU2Haar.prod bkSU2Haar) :=
    ((((ρ.strong_continuous r).comp (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd).inv)).inner continuous_const).mul
      ((bkSU2Char_continuous m).comp continuous_fst)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hl : (∫ k : bkRayleighCompactSubgroup,
      bkAvgClassFun ρ r (bkSU2Equiv k) * TauCeti.SU2.symPowerCharacter m (bkSU2Equiv k) ∂bkSU2Haar) =
      ∫ k, ∫ h, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ *
        (bkSU2Char m k : ℂ) ∂bkSU2Haar ∂bkSU2Haar :=
    integral_congr_ae (Filter.Eventually.of_forall fun k => by
      dsimp only
      rw [← bkSU2Char_eq_symPowerCharacter m k]
      change (∫ h, ⟪ρ.operator (h.val * (bkSU2Equiv.symm (bkSU2Equiv k)).val * h.val⁻¹) r, r⟫_ℂ
        ∂bkSU2Haar) * (bkSU2Char m k : ℂ) = _
      rw [bkSU2Equiv.symm_apply_apply, ← integral_mul_const])
  rw [hl, integral_integral_swap hswap]
  have hzero (h : bkRayleighCompactSubgroup) :
      (∫ k, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ * (bkSU2Char m k : ℂ) ∂bkSU2Haar) = 0 := by
    have h1 : ((m : ℂ) + 1) * (∫ k, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ *
        (bkSU2Char m k : ℂ) ∂bkSU2Haar) =
        ⟪bkIsotypicProj ρ m (ρ.operator h.val⁻¹ r), ρ.operator h.val⁻¹ r⟫_ℂ := by
      rw [bkIsotypicProj_inner]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
        dsimp only
        rw [mul_comm, ρ.map_mul, ρ.map_mul, bkUnitaryAction_inner_inv])
    rw [← Subgroup.coe_inv, ← bkIsotypicProj_comm_k ρ m h⁻¹ r, hr m, map_zero, inner_zero_left] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
  simp [hzero]

private theorem bkIsotypicProj_eq_zero_of_all_zero {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) {r : V}
    (hr : ∀ m : ℕ, bkIsotypicProj ρ m r = 0) : r = 0 := by
  let F := bkAvgClassFun ρ r
  have hF_orth (m : ℕ) :
      ⟪ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F,
        ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ
          (TauCeti.SU2.symPowerCharacter m)⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have heq : (∫ x : TauCeti.SU2,
        inner ℂ (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F x)
          (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ
            (TauCeti.SU2.symPowerCharacter m) x) ∂TauCeti.haarProb TauCeti.SU2) =
        starRingEnd ℂ (∫ x : TauCeti.SU2,
          F x * TauCeti.SU2.symPowerCharacter m x ∂TauCeti.haarProb TauCeti.SU2) := by
      rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ) F,
        ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ)
          (TauCeti.SU2.symPowerCharacter m)] with x hx1 hx2
      have hreal : starRingEnd ℂ (TauCeti.SU2.symPowerCharacter m x) =
          TauCeti.SU2.symPowerCharacter m x := by
        have h1 := bkSU2Char_eq_symPowerCharacter m (bkSU2Equiv.symm x)
        rw [bkSU2Equiv.apply_symm_apply] at h1; rw [← h1]; simp
      rw [hx1, hx2, RCLike.inner_apply, map_mul, hreal]; ring
    rw [heq, bkAvgClassFun_orth_char ρ hr m, map_zero]
  let Λ : C(TauCeti.SU2, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F)).comp
      (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ)
  have hself : ⟪ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F,
      ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F⟫_ℂ = 0 :=
    LinearMap.mem_ker.1 (Submodule.topologicalClosure_minimal _
      (TauCeti.SU2.characterSpan_le_iff.2 fun d => LinearMap.mem_ker.2 (hF_orth d))
      Λ.isClosed_ker (TauCeti.SU2.mem_topologicalClosure_characterSpan_iff.2
        (fun u g => bkAvgClassFun_conj ρ r g u)))
  have hLp0 : ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F = 0 :=
    inner_self_eq_zero.mp hself
  have hF0 : F 1 = 0 := by
    have hae : (F : TauCeti.SU2 → ℂ) =ᵐ[TauCeti.haarProb TauCeti.SU2] (fun _ => (0 : ℂ)) :=
      (ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ) F).symm.trans
        (hLp0 ▸ Lp.coeFn_zero ℂ 2 (TauCeti.haarProb TauCeti.SU2))
    exact congrFun ((F.continuous.ae_eq_iff_eq (TauCeti.haarProb TauCeti.SU2) continuous_const).mp hae) 1
  have hF1 : F 1 = ⟪r, r⟫_ℂ := by
    change (∫ h : bkRayleighCompactSubgroup,
      ⟪ρ.operator (h.val * (bkSU2Equiv.symm 1).val * h.val⁻¹) r, r⟫_ℂ ∂bkSU2Haar) = ⟪r, r⟫_ℂ
    simp [map_one, mul_inv_cancel, ρ.map_one]
  exact inner_self_eq_zero.mp (hF1.symm.trans hF0)

private theorem bkIsotypicProj_sum_norm_sq {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) (s : Finset ℕ) :
    ‖∑ m ∈ s, bkIsotypicProj ρ m v‖ ^ 2 = ∑ m ∈ s, ‖bkIsotypicProj ρ m v‖ ^ 2 := by
  have h1 : ⟪∑ m ∈ s, bkIsotypicProj ρ m v, ∑ m ∈ s, bkIsotypicProj ρ m v⟫_ℂ =
      ((∑ m ∈ s, ‖bkIsotypicProj ρ m v‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [inner_sum, Finset.sum_eq_single m]
    · simp [Complex.ofReal_pow]
    · intro n _ hnm; exact bkIsotypicProj_pairwise_orth ρ v (Ne.symm hnm)
    · intro hm'; exact (hm' hm).elim
  have h2 : ⟪∑ m ∈ s, bkIsotypicProj ρ m v, ∑ m ∈ s, bkIsotypicProj ρ m v⟫_ℂ =
      ((‖∑ m ∈ s, bkIsotypicProj ρ m v‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.ofReal_pow]
  exact Complex.ofReal_injective (h2.symm.trans h1)

private theorem bkIsotypicProj_hasSum {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) :
    HasSum (fun m => bkIsotypicProj ρ m v) v := by
  have hsq (s : Finset ℕ) : ∑ m ∈ s, ‖bkIsotypicProj ρ m v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    let u := ∑ m ∈ s, bkIsotypicProj ρ m v
    have hinner : ⟪u, v⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [bkIsotypicProj_sum_norm_sq]; dsimp only [u]; rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hidem : bkIsotypicProj ρ m (bkIsotypicProj ρ m v) = bkIsotypicProj ρ m v := by
        rw [bkIsotypicProj_comp, ite_eq_left rfl]
      have hi : ⟪bkIsotypicProj ρ m v, v⟫_ℂ = ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ m v⟫_ℂ := by
        calc ⟪bkIsotypicProj ρ m v, v⟫_ℂ = ⟪bkIsotypicProj ρ m (bkIsotypicProj ρ m v), v⟫_ℂ := by
              rw [hidem]
          _ = ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ m v⟫_ℂ := bkIsotypicProj_selfAdjoint _ _ _ _
      rw [hi]; simp [Complex.ofReal_pow]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hcs
    rw [← bkIsotypicProj_sum_norm_sq]
    change ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hle : ‖u‖ ≤ ‖v‖ := le_of_mul_le_mul_left (by simpa [sq] using hcs) hup
      exact pow_le_pow_left₀ (norm_nonneg u) hle 2
  have hsumm : Summable (fun m => ‖bkIsotypicProj ρ m v‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hsq
  have hcauchy : CauchySeq (fun s : Finset ℕ => ∑ m ∈ s, bkIsotypicProj ρ m v) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := hsumm.vanishing (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))
    refine ⟨s₀, fun s hs t ht => ?_⟩
    rw [dist_eq_norm]
    have hdiff : (∑ m ∈ s, bkIsotypicProj ρ m v) - (∑ m ∈ t, bkIsotypicProj ρ m v) =
        (∑ m ∈ s \ t, bkIsotypicProj ρ m v) - (∑ m ∈ t \ s, bkIsotypicProj ρ m v) := by
      have hs1 := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := t) (s₂ := s))
        (f := fun m => bkIsotypicProj ρ m v)
      have ht1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := t) (s₂ := s))
        (f := fun m => bkIsotypicProj ρ m v)
      rw [Finset.sdiff_inter_self_right] at hs1; rw [Finset.sdiff_inter_self_left] at ht1
      rw [← hs1, ← ht1]; abel
    have hperp : ⟪∑ m ∈ s \ t, bkIsotypicProj ρ m v, ∑ m ∈ t \ s, bkIsotypicProj ρ m v⟫_ℂ = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun m hm => ?_
      rw [inner_sum]; refine Finset.sum_eq_zero fun n hn =>
        bkIsotypicProj_pairwise_orth ρ v fun hmn => by
          subst hmn; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hn).1
    have hdisj_st : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun m hm1 hm2 =>
      (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp hm2).1
    have hsq_d : ‖(∑ m ∈ s, bkIsotypicProj ρ m v) - (∑ m ∈ t, bkIsotypicProj ρ m v)‖ ^ 2 =
        ∑ m ∈ s \ t ∪ t \ s, ‖bkIsotypicProj ρ m v‖ ^ 2 := by
      rw [hdiff, norm_sub_sq (𝕜 := ℂ), hperp, RCLike.zero_re, mul_zero, sub_zero,
        bkIsotypicProj_sum_norm_sq, bkIsotypicProj_sum_norm_sq,
        Finset.sum_union hdisj_st]
    have hdisj : Disjoint (s \ t ∪ t \ s) s₀ := Finset.disjoint_left.mpr fun m hm hm0 => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (ht hm0)
      · exact (Finset.mem_sdiff.mp h2).2 (hs hm0)
    have hlt := hs₀ (s \ t ∪ t \ s) hdisj
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hsq_d] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu' : HasSum (fun m => bkIsotypicProj ρ m v) u := hu
  have hrem (m : ℕ) : bkIsotypicProj ρ m (v - u) = 0 := by
    have hPm : bkIsotypicProj ρ m u = bkIsotypicProj ρ m v :=
      (hu'.mapL (bkIsotypicProj ρ m)).unique ((hasSum_ite_eq m (bkIsotypicProj ρ m v)).congr_fun
        fun n => by rw [bkIsotypicProj_comp]; by_cases hmn : m = n <;> simp [hmn, eq_comm])
    rw [map_sub, hPm, sub_self]
  exact (sub_eq_zero.mp (bkIsotypicProj_eq_zero_of_all_zero ρ hrem)) ▸ hu'

private def bkKGenMatrix (i : Fin 3) : Fin 2 → Fin 2 → ℂ :=
  if i = 0 then !![Complex.I, 0; 0, -Complex.I]
  else if i = 1 then !![0, 1; -1, 0]
  else !![0, Complex.I; Complex.I, 0]

private theorem bkKCurve_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun t : ℝ => bkSpinEntries (bkKCurve i t)) (bkKGenMatrix i) 0 := by
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0))
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0))
  rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [bkSpinEntries, bkKCurve, bkKMatrix, bkKGenMatrix, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · convert hcos.add (hsin.const_mul Complex.I) using 1; ring
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · convert hcos.sub (hsin.const_mul Complex.I) using 1; ring
  · exact hcos
  · exact hsin
  · convert hsin.neg using 1
  · exact hcos
  · exact hcos
  · simpa using hsin.const_mul Complex.I
  · simpa using hsin.const_mul Complex.I
  · exact hcos

private def bkMatMul (A B : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun a b => ∑ c : Fin 2, A a c * B c b

private theorem bkKDerivative_smooth {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkSmoothVector ρ (bkKDerivative ρ i v) := fun g => by
  obtain ⟨U, F, hU, hgU, hF, hFeq⟩ := hv g
  let mulR : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => bkMatMul M (bkKGenMatrix i)
        map_add' := fun M₁ M₂ => by ext a b; simp [bkMatMul, Fin.sum_univ_two]; ring
        map_smul' := fun c M => by
          ext a b; simp [bkMatMul, Fin.sum_univ_two, Complex.real_smul]; ring }
  let G : (Fin 2 → Fin 2 → ℂ) → V := fun M => fderiv ℝ F M (mulR M)
  have hG_smooth : ContDiffOn ℝ ∞ G U :=
    (hF.fderiv_of_isOpen hU (by simp)).clm_apply mulR.contDiff.contDiffOn
  refine ⟨U, G, hU, hgU, hG_smooth, fun h hhU => ?_⟩
  have hmul_curve (t : ℝ) : bkSpinEntries (h * bkKCurve i t) =
      bkMatMul (bkSpinEntries h) (bkSpinEntries (bkKCurve i t)) := by
    ext a b; simp [bkSpinEntries, bkMatMul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
  let mulL : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => bkMatMul (bkSpinEntries h) M
        map_add' := fun M₁ M₂ => by ext a b; simp [bkMatMul, Fin.sum_univ_two]; ring
        map_smul' := fun c M => by
          ext a b; simp [bkMatMul, Fin.sum_univ_two, Complex.real_smul]; ring }
  have hcurve_d : HasDerivAt (fun t : ℝ => bkSpinEntries (h * bkKCurve i t))
      (mulR (bkSpinEntries h)) 0 := by
    have hc := mulL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkKCurve_hasDerivAt_zero i)
    have heq : (⇑mulL ∘ fun t => bkSpinEntries (bkKCurve i t)) =
        fun t => bkSpinEntries (h * bkKCurve i t) := funext fun t => (hmul_curve t).symm
    rw [heq] at hc; exact hc
  have hF_d : HasFDerivAt F (fderiv ℝ F (bkSpinEntries h)) (bkSpinEntries h) :=
    ((hF.differentiableOn (by simp) _ hhU).differentiableAt (hU.mem_nhds hhU)).hasFDerivAt
  have hcomp := (by simpa [bkKCurve_zero] using hF_d :
      HasFDerivAt F (fderiv ℝ F (bkSpinEntries h)) (bkSpinEntries (h * bkKCurve i 0))).comp_hasDerivAt
    (0 : ℝ) hcurve_d
  have hev : (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) =ᶠ[nhds 0]
      (fun t : ℝ => F (bkSpinEntries (h * bkKCurve i t))) := by
    have hcont : ContinuousAt (fun t : ℝ => bkSpinEntries (h * bkKCurve i t)) 0 :=
      hcurve_d.continuousAt
    have h0U : bkSpinEntries (h * bkKCurve i 0) ∈ U := by simpa [bkKCurve_zero] using hhU
    filter_upwards [hcont.preimage_mem_nhds (hU.mem_nhds h0U)] with t ht
    exact (hFeq (h * bkKCurve i t) ht).symm
  have hderiv1 : deriv (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) 0 = G (bkSpinEntries h) :=
    (hev.deriv_eq).trans hcomp.deriv
  have hderiv2 : ρ.operator h (bkKDerivative ρ i v) =
      deriv (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) 0 := by
    let Th : V →L[ℝ] V := (ρ.operator h).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hd := Th.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
    have heq : (⇑Th ∘ fun t => ρ.operator (bkKCurve i t) v) =
        fun t => ρ.operator (h * bkKCurve i t) v := funext fun t => (ρ.map_mul h (bkKCurve i t) v).symm
    rw [heq] at hd; exact hd.deriv.symm
  exact hderiv1.symm.trans hderiv2.symm

private theorem bkSmoothVector_kOrbit_second_deriv {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v)
    (u : V) (i : Fin 3) :
    deriv (deriv (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ)) 0 =
      ⟪u, bkKDerivative ρ i (bkKDerivative ρ i v)⟫_ℂ := by
  have hd_all (s : ℝ) : HasDerivAt (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ)
      ⟪u, ρ.operator (bkKCurve i s) (bkKDerivative ρ i v)⟫_ℂ s := by
    let T : V →L[ℝ] ℂ := ((innerSL ℂ u).comp
      (ρ.operator (bkKCurve i s)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
    have h0 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hcomp : HasDerivAt ((⇑T ∘ fun t => ρ.operator (bkKCurve i t) v) ∘ fun t => t - s)
        ((1 : ℝ) • T (deriv (fun t => ρ.operator (bkKCurve i t) v) 0)) s :=
      HasDerivAt.scomp s (by simpa [sub_self] using h0) hshift
    rw [one_smul] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Function.comp_apply, T]
    change ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ =
      ⟪u, ρ.operator (bkKCurve i s) (ρ.operator (bkKCurve i (t - s)) v)⟫_ℂ
    rw [← ρ.map_mul, ← bkKCurve_add, add_sub_cancel]
  have hd1 : deriv (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ) =
      fun s => ⟪u, ρ.operator (bkKCurve i s) (bkKDerivative ρ i v)⟫_ℂ :=
    funext fun s => (hd_all s).deriv
  rw [hd1]
  have hv2 := bkSmoothVector_kOrbit_differentiableAt ρ (bkKDerivative_smooth ρ hv i) i
  let S : V →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  exact (S.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv2.hasDerivAt).deriv

private def bkKOrbitA (k : bkRayleighCompactSubgroup) : ℝ := (k.val 0 0).re

private def bkKOrbitB (i : Fin 3) (k : bkRayleighCompactSubgroup) : ℝ :=
  if i = 0 then (k.val 0 0).im else if i = 1 then (k.val 0 1).re else (k.val 0 1).im

private theorem bkKOrbitA_continuous : Continuous bkKOrbitA :=
  Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp
    bkCompact_coe_continuous))

private theorem bkKOrbitB_continuous (i : Fin 3) : Continuous (bkKOrbitB i) := by
  unfold bkKOrbitB
  fin_cases i
  · exact Complex.continuous_im.comp ((continuous_apply 0).comp ((continuous_apply 0).comp
      bkCompact_coe_continuous))
  · exact Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp
      bkCompact_coe_continuous))
  · exact Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp
      bkCompact_coe_continuous))

private theorem bkSU2Char_kOrbit_deriv_eq (m : ℕ) (i : Fin 3) (k : bkRayleighCompactSubgroup)
    (t : ℝ) :
    HasDerivAt (fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩))
      ((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval
          (bkKOrbitA k * Real.cos t - bkKOrbitB i k * Real.sin t) *
        (-bkKOrbitA k * Real.sin t - bkKOrbitB i k * Real.cos t)) t := by
  have hfun : (fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩)) =
      fun s => (Polynomial.Chebyshev.U ℝ m).eval
        (bkKOrbitA k * Real.cos s - bkKOrbitB i k * Real.sin s) := funext fun s => by
    unfold bkSU2Char bkKOrbitA bkKOrbitB; congr 1
    fin_cases i <;> simp [bkKCurve, bkKMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [hfun]
  have hf : HasDerivAt (fun s => bkKOrbitA k * Real.cos s - bkKOrbitB i k * Real.sin s)
      (-bkKOrbitA k * Real.sin t - bkKOrbitB i k * Real.cos t) t := by
    convert ((Real.hasDerivAt_cos t).const_mul (bkKOrbitA k)).sub
      ((Real.hasDerivAt_sin t).const_mul (bkKOrbitB i k)) using 1; ring
  exact ((Polynomial.Chebyshev.U ℝ m).hasDerivAt _).comp t hf

private def bkSU2CharOrbitD2 (m : ℕ) (i : Fin 3) (t : ℝ) (k : bkRayleighCompactSubgroup) : ℝ :=
  let P := Polynomial.Chebyshev.U ℝ m
  let arg := bkKOrbitA k * Real.cos t - bkKOrbitB i k * Real.sin t
  let darg := -bkKOrbitA k * Real.sin t - bkKOrbitB i k * Real.cos t
  let ddarg := -bkKOrbitA k * Real.cos t + bkKOrbitB i k * Real.sin t
  (Polynomial.derivative (Polynomial.derivative P)).eval arg * darg * darg +
    (Polynomial.derivative P).eval arg * ddarg

private theorem bkSU2Char_kOrbit_second_deriv_hasDerivAt (m : ℕ) (i : Fin 3)
    (k : bkRayleighCompactSubgroup) (t : ℝ) :
    HasDerivAt (deriv fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩))
      (bkSU2CharOrbitD2 m i t k) t := by
  have hfun : (deriv fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩)) =
      fun s => (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval
          (bkKOrbitA k * Real.cos s - bkKOrbitB i k * Real.sin s) *
        (-bkKOrbitA k * Real.sin s - bkKOrbitB i k * Real.cos s) :=
    funext fun s => (bkSU2Char_kOrbit_deriv_eq m i k s).deriv
  rw [hfun]
  have harg : HasDerivAt (fun s => bkKOrbitA k * Real.cos s - bkKOrbitB i k * Real.sin s)
      (-bkKOrbitA k * Real.sin t - bkKOrbitB i k * Real.cos t) t := by
    convert ((Real.hasDerivAt_cos t).const_mul (bkKOrbitA k)).sub
      ((Real.hasDerivAt_sin t).const_mul (bkKOrbitB i k)) using 1; ring
  have hdarg : HasDerivAt (fun s => -bkKOrbitA k * Real.sin s - bkKOrbitB i k * Real.cos s)
      (-bkKOrbitA k * Real.cos t + bkKOrbitB i k * Real.sin t) t := by
    convert ((Real.hasDerivAt_sin t).const_mul (-bkKOrbitA k)).sub
      ((Real.hasDerivAt_cos t).const_mul (bkKOrbitB i k)) using 1; ring
  exact (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).hasDerivAt _).comp t harg).mul hdarg

private theorem bkSU2CharOrbitD2_continuous (m : ℕ) (i : Fin 3) :
    Continuous (fun p : ℝ × bkRayleighCompactSubgroup => bkSU2CharOrbitD2 m i p.1 p.2) := by
  unfold bkSU2CharOrbitD2
  have hc_fst : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => p.1) := continuous_fst
  have hc_a : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => bkKOrbitA p.2) :=
    bkKOrbitA_continuous.comp continuous_snd
  have hc_b : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => bkKOrbitB i p.2) :=
    (bkKOrbitB_continuous i).comp continuous_snd
  have hc_arg := (hc_a.mul (Real.continuous_cos.comp hc_fst)).sub
    (hc_b.mul (Real.continuous_sin.comp hc_fst))
  have hc_d := (hc_a.neg.mul (Real.continuous_sin.comp hc_fst)).sub
    (hc_b.mul (Real.continuous_cos.comp hc_fst))
  have hc_dd := (hc_a.neg.mul (Real.continuous_cos.comp hc_fst)).add
    (hc_b.mul (Real.continuous_sin.comp hc_fst))
  exact (((Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m))).continuous.comp
    hc_arg).mul hc_d).mul hc_d |>.add
    (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).continuous.comp hc_arg).mul hc_dd)

private theorem bkSU2Char_integral_second_deriv (m : ℕ) (i : Fin 3)
    (g : bkRayleighCompactSubgroup → ℂ) (hg : Continuous g) :
    deriv (deriv (fun t : ℝ =>
      ∫ k, (bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) : ℂ) * g k ∂bkSU2Haar)) 0 =
    ∫ k, ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
      g k ∂bkSU2Haar := by
  let F (t : ℝ) (k : bkRayleighCompactSubgroup) : ℂ :=
    (bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) : ℂ) * g k
  let F' (t : ℝ) (k : bkRayleighCompactSubgroup) : ℂ :=
    ((deriv (fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩)) t : ℝ) : ℂ) * g k
  let F'' (t : ℝ) (k : bkRayleighCompactSubgroup) : ℂ :=
    ((bkSU2CharOrbitD2 m i t k : ℝ) : ℂ) * g k
  have hF'c : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => F' p.1 p.2) := by
    have h1 : (fun p : ℝ × bkRayleighCompactSubgroup => F' p.1 p.2) = fun p =>
        (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval
            (bkKOrbitA p.2 * Real.cos p.1 - bkKOrbitB i p.2 * Real.sin p.1) *
          (-bkKOrbitA p.2 * Real.sin p.1 - bkKOrbitB i p.2 * Real.cos p.1) : ℝ) : ℂ) * g p.2 :=
      funext fun p => by dsimp only [F']; rw [(bkSU2Char_kOrbit_deriv_eq m i p.2 p.1).deriv]
    rw [h1]
    have hc_fst : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => p.1) := continuous_fst
    have hc_a : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => bkKOrbitA p.2) :=
      bkKOrbitA_continuous.comp continuous_snd
    have hc_b : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => bkKOrbitB i p.2) :=
      (bkKOrbitB_continuous i).comp continuous_snd
    have hc_arg := (hc_a.mul (Real.continuous_cos.comp hc_fst)).sub
      (hc_b.mul (Real.continuous_sin.comp hc_fst))
    have hc_d := (hc_a.neg.mul (Real.continuous_sin.comp hc_fst)).sub
      (hc_b.mul (Real.continuous_cos.comp hc_fst))
    exact (Complex.continuous_ofReal.comp
      (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).continuous.comp hc_arg).mul hc_d)).mul
      (hg.comp continuous_snd)
  have hF''c : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => F'' p.1 p.2) :=
    (Complex.continuous_ofReal.comp (bkSU2CharOrbitD2_continuous m i)).mul (hg.comp continuous_snd)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hF'c.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hF''c.continuousOn
  have hball_mem {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) 1) (k : bkRayleighCompactSubgroup) :
      (s, k) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set bkRayleighCompactSubgroup) :=
    ⟨⟨by linarith [(abs_lt.mp (by simpa [Metric.mem_ball] using hs)).1],
      by linarith [(abs_lt.mp (by simpa [Metric.mem_ball] using hs)).2]⟩, Set.mem_univ k⟩
  have hd1 (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      HasDerivAt (fun s => ∫ k, F s k ∂bkSU2Haar) (∫ k, F' t k ∂bkSU2Haar) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
      (Filter.Eventually.of_forall fun s =>
        (((bkSU2Char_continuous m).comp (continuous_id.mul continuous_const)).mul hg).aestronglyMeasurable)
      ((((bkSU2Char_continuous m).comp (continuous_id.mul continuous_const)).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k s hs => hM₁ (s, k) (hball_mem hs k)) (integrable_const M₁)
      (Filter.Eventually.of_forall fun k s _ => by
        have h1 := bkSU2Char_kOrbit_deriv_eq m i k s
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const (g k)
        simpa [F, F', h1.deriv, Function.comp_def] using h2)).2
  have hd1_eq : (fun t => deriv (fun s => ∫ k, F s k ∂bkSU2Haar) t) =ᶠ[nhds 0]
      (fun t => ∫ k, F' t k ∂bkSU2Haar) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    exact (hd1 t ht).deriv
  have hd2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := bkSU2Haar)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun s =>
      (hF'c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF'c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((hF''c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k s hs => hM₂ (s, k) (hball_mem hs k))
    (integrable_const (μ := bkSU2Haar) M₂) (Filter.Eventually.of_forall fun k s _ => by
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (bkSU2Char_kOrbit_second_deriv_hasDerivAt m i k s)).mul_const (g k)
      simpa [F', F'', Function.comp_def] using h2)
  refine (hd1_eq.deriv_eq).trans (hd2.2.deriv.trans ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only [F'']; rw [(bkSU2Char_kOrbit_second_deriv_hasDerivAt m i k 0).deriv])

private theorem bkIsotypicProj_casimir_eq {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    {v : V} (hv : bkSmoothVector ρ v) (m : ℕ) :
    ⟪bkIsotypicProj ρ m v, v - bkCasimir ρ v⟫_ℂ =
      (((m : ℝ) + 1) ^ 2 : ℂ) * ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ m v⟫_ℂ := by
  have hcas_term (i : Fin 3) :
      ⟪bkIsotypicProj ρ m v, bkKDerivative ρ i (bkKDerivative ρ i v)⟫_ℂ =
      ((m : ℂ) + 1) * ∫ k,
        ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
        ⟪ρ.operator k.val v, v⟫_ℂ ∂bkSU2Haar := by
    rw [← bkSmoothVector_kOrbit_second_deriv ρ hv (bkIsotypicProj ρ m v) i]
    have hfun : (fun t : ℝ => ⟪bkIsotypicProj ρ m v, ρ.operator (bkKCurve i t) v⟫_ℂ) =
        fun t => ((m : ℂ) + 1) * ∫ k,
          (bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ ∂bkSU2Haar := funext fun t => by
      rw [bkIsotypicProj_inner]; congr 1
      let kt : bkRayleighCompactSubgroup := ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩
      rw [← MeasureTheory.integral_mul_left_eq_self _ kt]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp only
      have hconj : bkSU2Char m (kt * k) = bkSU2Char m (k * kt) :=
        (by simpa [mul_assoc] using bkSU2Char_conj m kt⁻¹ (kt * k) :
          bkSU2Char m (k * kt) = bkSU2Char m (kt * k)).symm
      rw [hconj]; congr 1
      rw [Subgroup.coe_mul, ρ.map_mul, (ρ.operator kt.val).inner_map_map]
    rw [hfun]
    have hscale (f : ℝ → ℂ) (c : ℂ) : deriv (deriv (fun t => c * f t)) 0 = c * deriv (deriv f) 0 := by
      simp only [deriv_const_mul_field']
    rw [hscale, bkSU2Char_integral_second_deriv m i (fun k => ⟪ρ.operator k.val v, v⟫_ℂ)
      (((ρ.strong_continuous v).comp continuous_subtype_val).inner continuous_const)]
  have hcas : ⟪bkIsotypicProj ρ m v, bkCasimir ρ v⟫_ℂ =
      -(((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) * ⟪bkIsotypicProj ρ m v, v⟫_ℂ := by
    unfold bkCasimir; rw [inner_sum]
    simp_rw [hcas_term, ← Finset.mul_sum]
    have hint (i : Fin 3) : Integrable (fun k : bkRayleighCompactSubgroup =>
        ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ) bkSU2Haar := by
      have heq : (fun k : bkRayleighCompactSubgroup =>
          ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
            ⟪ρ.operator k.val v, v⟫_ℂ) =
          fun k => (bkSU2CharOrbitD2 m i 0 k : ℂ) * ⟪ρ.operator k.val v, v⟫_ℂ :=
        funext fun k => by rw [(bkSU2Char_kOrbit_second_deriv_hasDerivAt m i k 0).deriv]
      rw [heq]
      exact ((Complex.continuous_ofReal.comp
        ((bkSU2CharOrbitD2_continuous m i).comp (continuous_const.prodMk continuous_id))).mul
        (((ρ.strong_continuous v).comp continuous_subtype_val).inner continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hsum_int : (∑ i : Fin 3, ∫ k,
          ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
            ⟪ρ.operator k.val v, v⟫_ℂ ∂bkSU2Haar) =
        ∫ k, (∑ i : Fin 3,
          ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
            ⟪ρ.operator k.val v, v⟫_ℂ) ∂bkSU2Haar := by
      simp only [Fin.sum_univ_three]
      have hint01 : Integrable (fun k : bkRayleighCompactSubgroup =>
          ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve 0 t, bkKCurve_mem_compact 0 t⟩))) 0 : ℝ) : ℂ) *
            ⟪ρ.operator k.val v, v⟫_ℂ +
          ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve 1 t, bkKCurve_mem_compact 1 t⟩))) 0 : ℝ) : ℂ) *
            ⟪ρ.operator k.val v, v⟫_ℂ) bkSU2Haar := (hint 0).add (hint 1)
      rw [← integral_add (hint 0) (hint 1), ← integral_add hint01 (hint 2)]
    rw [hsum_int]
    have hpt (k : bkRayleighCompactSubgroup) :
        (∑ i : Fin 3, ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ) =
        (-(((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ)) * ((bkSU2Char m k : ℂ) * ⟪ρ.operator k.val v, v⟫_ℂ) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, bkSU2Char_casimir_eigenfunction m k]
      push_cast; ring
    simp_rw [hpt, integral_const_mul, bkIsotypicProj_inner]; ring
  have hidem_v : bkIsotypicProj ρ m (bkIsotypicProj ρ m v) = bkIsotypicProj ρ m v := by
    rw [bkIsotypicProj_comp, ite_eq_left rfl]
  have hidem : ⟪bkIsotypicProj ρ m v, v⟫_ℂ = ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ m v⟫_ℂ := by
    calc ⟪bkIsotypicProj ρ m v, v⟫_ℂ = ⟪bkIsotypicProj ρ m (bkIsotypicProj ρ m v), v⟫_ℂ := by
          rw [hidem_v]
      _ = ⟪bkIsotypicProj ρ m v, bkIsotypicProj ρ m v⟫_ℂ := bkIsotypicProj_selfAdjoint _ _ _ _
  rw [inner_sub_right, hcas, hidem]; push_cast; ring

/-- Use the same normalized compact Haar measure in the Casimir expansion
and in the regular-representation estimate. -/
theorem bkIsotypicProj_haar {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v : V)
    (μ : Measure bkRayleighCompactSubgroup) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    bkIsotypicProj ρ m v = ((m:ℂ)+1) • ∫ k : bkRayleighCompactSubgroup,
      (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂μ := by
  have he := Measure.isMulLeftInvariant_eq_smul bkSU2Haar μ
  have hu := congrArg (fun ν : Measure bkRayleighCompactSubgroup => ν Set.univ) he
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [ENNReal.coe_inj.mp hu.symm,one_smul] at he
  rw [← he]
  rfl

end SU2Isotypic

/-! ## Section 2: Strong Gelfand Pair `(SL₂(ℂ), SU(2))` -/

section StrongGelfand

/-- A function `f` on `SL₂(ℂ)` is `K`-central if `f (k * g * k⁻¹) = f g` for all `k ∈ SU(2)`. -/
@[expose] def IsKCentral {E : Type*} (f : BKSpinGroup → E) : Prop :=
  ∀ (k : bkRayleighCompactSubgroup) (g : BKSpinGroup), f (k.val * g * k.val⁻¹) = f g

private theorem bkSpinGroup_exists_su2_upper (g : BKSpinGroup) (lam : ℂ)
    (hlam : lam ^ 2 - (g 0 0 + g 1 1) * lam + 1 = 0) :
    ∃ (u : bkRayleighCompactSubgroup) (b : ℂ),
      (u.val⁻¹ * g * u.val) 0 0 = lam ∧ (u.val⁻¹ * g * u.val) 0 1 = b ∧
      (u.val⁻¹ * g * u.val) 1 0 = 0 ∧ (u.val⁻¹ * g * u.val) 1 1 = lam⁻¹ := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two, g.det_coe]
  have hlam_ne : lam ≠ 0 := fun h0 => by rw [h0] at hlam; norm_num at hlam
  have heig : ∃ v0 v1 : ℂ, (v0 ≠ 0 ∨ v1 ≠ 0) ∧
      g 0 0 * v0 + g 0 1 * v1 = lam * v0 ∧ g 1 0 * v0 + g 1 1 * v1 = lam * v1 := by
    by_cases h01 : g 0 1 ≠ 0
    · refine ⟨g 0 1, lam - g 0 0, Or.inl h01, by ring, ?_⟩
      linear_combination -hlam - hdet
    · push Not at h01
      by_cases h10 : g 1 0 ≠ 0
      · refine ⟨lam - g 1 1, g 1 0, Or.inr h10, ?_, by ring⟩
        have hfac : (lam - g 0 0) * (lam - g 1 1) = 0 := by linear_combination hlam + hdet + g 1 0 * h01
        linear_combination -hfac + g 1 0 * h01
      · push Not at h10
        have hfac : (lam - g 0 0) * (lam - g 1 1) = 0 := by linear_combination hlam + hdet + g 1 0 * h01
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact ⟨1, 0, Or.inl one_ne_zero, by linear_combination -h0, by simp [h10]⟩
        · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h01], by linear_combination -h1⟩
  obtain ⟨v0, v1, hv_ne, he0, he1⟩ := heig
  let r : ℝ := Real.sqrt (‖v0‖ ^ 2 + ‖v1‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr <| by
    rcases hv_ne with h0 | h1
    · positivity [norm_pos_iff.mpr h0]
    · positivity [norm_pos_iff.mpr h1]
  have hr_sq : (r : ℂ) ^ 2 = ((‖v0‖ ^ 2 + ‖v1‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖v0‖ ^ 2 + ‖v1‖ ^ 2)
  let a0 : ℂ := v0 / r; let a1 : ℂ := v1 / r
  have hnorm : star a0 * a0 + star a1 * a1 = 1 := by
    have hsm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    simp only [a0, a1, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← sq, hr_sq]
    rw [show (starRingEnd ℂ) v0 * v0 = ((‖v0‖ ^ 2 : ℝ) : ℂ) by simpa [Complex.star_def] using hsm v0,
      show (starRingEnd ℂ) v1 * v1 = ((‖v1‖ ^ 2 : ℝ) : ℂ) by simpa [Complex.star_def] using hsm v1]
    push_cast
    refine div_self ?_
    have hne : ((‖v0‖ ^ 2 + ‖v1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by rw [← hr_sq]; exact pow_ne_zero 2 hrC
    simpa using hne
  let U : BisectorMatrix := !![a0, -star a1; a1, star a0]
  have hU_det : U.det = 1 := by
    simp only [U, Matrix.det_fin_two_of]; linear_combination hnorm
  have hU_unit : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · exact hnorm
    · ring
    · ring
    · simp only [Complex.star_def] at hnorm ⊢; linear_combination hnorm
  let u : bkRayleighCompactSubgroup := ⟨Matrix.SpecialLinearGroup.mk U hU_det, hU_unit⟩
  have hga0 : g 0 0 * a0 + g 0 1 * a1 = lam * a0 := by
    dsimp only [a0, a1]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, he0, mul_div_assoc]
  have hga1 : g 1 0 * a0 + g 1 1 * a1 = lam * a1 := by
    dsimp only [a0, a1]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, he1, mul_div_assoc]
  have hu_inv : ((u.val⁻¹ : BKSpinGroup) : BisectorMatrix) = Uᴴ :=
    (bk_rayleigh_adjoint_eq_inv u.val u.property).symm
  have hM : ((u.val⁻¹ * g * u.val : BKSpinGroup) : BisectorMatrix) = Uᴴ * (g : BisectorMatrix) * U := by
    simp [Matrix.SpecialLinearGroup.coe_mul, hu_inv, u]
  have h00 : (u.val⁻¹ * g * u.val) 0 0 = lam := by
    rw [hM]; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination star a0 * hga0 + star a1 * hga1 + lam * hnorm
  have h10 : (u.val⁻¹ * g * u.val) 1 0 = 0 := by
    rw [hM]; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_neg, star_star]
    linear_combination -a1 * hga0 + a0 * hga1
  have h11 : (u.val⁻¹ * g * u.val) 1 1 = lam⁻¹ := by
    have hd := (u.val⁻¹ * g * u.val).det_coe
    rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hd
    exact eq_inv_of_mul_eq_one_right hd
  exact ⟨u, (u.val⁻¹ * g * u.val) 0 1, h00, rfl, h10, h11⟩

/-- Every matrix `g ∈ SL₂(ℂ)` is `SU(2)`-conjugate to its transpose `gᵀ`. -/
theorem bkSpinGroup_exists_su2_conj_transpose (g : BKSpinGroup) :
    ∃ u : bkRayleighCompactSubgroup, u.val * g * u.val⁻¹ = bkTranspose g := by
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (g 0 0 + g 1 1) * Polynomial.X + 1
  have hdeg : P.degree ≠ 0 := by
    have h2 : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at h2), h2]; decide
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root P hdeg
  have hlam : lam ^ 2 - (g 0 0 + g 1 1) * lam + 1 = 0 := by
    simpa [P] using Polynomial.IsRoot.def.mp hlam_root
  have hlam_t : lam ^ 2 - (bkTranspose g 0 0 + bkTranspose g 1 1) * lam + 1 = 0 := by
    simpa [bkTranspose] using hlam
  obtain ⟨u₁, b, hb00, hb01, hb10, hb11⟩ := bkSpinGroup_exists_su2_upper g lam hlam
  obtain ⟨u₂, c, hc00, hc01, hc10, hc11⟩ := bkSpinGroup_exists_su2_upper (bkTranspose g) lam hlam_t
  have hnb : ‖b‖ = ‖c‖ := by
    have hf_conj (h : BKSpinGroup) (u : bkRayleighCompactSubgroup) :
        bisectorFrobeniusSq (u.val⁻¹ * h * u.val) = bisectorFrobeniusSq h := by
      rw [bk_rayleigh_frobenius_trace, bk_rayleigh_frobenius_trace]
      have hM : ((u.val⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((u.val⁻¹ : BKSpinGroup) : BisectorMatrix) = 1 :=
        u⁻¹.property
      have hB : ((u.val : BKSpinGroup) : BisectorMatrix) * ((u.val : BKSpinGroup) : BisectorMatrix)ᴴ = 1 :=
        bk_rayleigh_compact_mul_adjoint u
      have htr : Matrix.trace ((((u.val⁻¹ : BKSpinGroup) : BisectorMatrix) * (h : BisectorMatrix) *
          (u.val : BisectorMatrix))ᴴ * (((u.val⁻¹ : BKSpinGroup) : BisectorMatrix) *
          (h : BisectorMatrix) * (u.val : BisectorMatrix))) =
          Matrix.trace ((h : BisectorMatrix)ᴴ * (h : BisectorMatrix)) := by
        calc _ = Matrix.trace (((u.val : BKSpinGroup) : BisectorMatrix)ᴴ * ((h : BisectorMatrix)ᴴ *
              ((((u.val⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((u.val⁻¹ : BKSpinGroup) : BisectorMatrix)) *
              (h : BisectorMatrix))) * (u.val : BisectorMatrix)) := by
                simp only [Matrix.conjTranspose_mul, mul_assoc]
          _ = _ := by rw [hM, one_mul, Matrix.trace_mul_cycle, hB, one_mul]
      simpa [Matrix.SpecialLinearGroup.coe_mul] using congrArg Complex.re htr
    have hft : bisectorFrobeniusSq (bkTranspose g) = bisectorFrobeniusSq g := by
      unfold bisectorFrobeniusSq; rw [Finset.sum_comm]; rfl
    have heq : bisectorFrobeniusSq (u₁.val⁻¹ * g * u₁.val) =
        bisectorFrobeniusSq (u₂.val⁻¹ * bkTranspose g * u₂.val) := by
      rw [hf_conj g u₁, hf_conj (bkTranspose g) u₂, hft]
    unfold bisectorFrobeniusSq at heq
    simp only [Fin.sum_univ_two, hb00, hb01, hb10, hb11, hc00, hc01, hc10, hc11,
      Complex.normSq_eq_norm_sq] at heq
    have hsq : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg b) (norm_nonneg c)).mp hsq
  have hphase : ∃ θ : ℝ, Complex.exp (Complex.I * (2 * θ)) * b = c := by
    by_cases hb0 : b = 0
    · have hc0 : c = 0 := norm_eq_zero.mp (by rw [← hnb, hb0, norm_zero])
      exact ⟨0, by simp [hb0, hc0]⟩
    · refine ⟨(c / b).arg / 2, ?_⟩
      have hnorm_div : ‖c / b‖ = 1 := by rw [norm_div, ← hnb, div_self (norm_ne_zero_iff.mpr hb0)]
      have hexp : Complex.exp (Complex.I * (2 * (((c / b).arg / 2 : ℝ) : ℂ))) = c / b := by
        have h := Complex.norm_mul_exp_arg_mul_I (c / b)
        rw [hnorm_div, Complex.ofReal_one, one_mul] at h
        convert h using 2; push_cast; ring
      rw [hexp, div_mul_cancel₀ c hb0]
  obtain ⟨θ, hθ⟩ := hphase
  let d : bkRayleighCompactSubgroup := ⟨bkKCurve 0 θ, bkKCurve_mem_compact 0 θ⟩
  refine ⟨u₂ * d * u₁⁻¹, ?_⟩
  have hconj_d : d.val * (u₁.val⁻¹ * g * u₁.val) * d.val⁻¹ = u₂.val⁻¹ * bkTranspose g * u₂.val := by
    have hd_val : (d.val : BisectorMatrix) =
        !![Complex.exp (Complex.I * θ), 0; 0, Complex.exp (-(Complex.I * θ))] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [d, bkKCurve, bkKMatrix]
      · rw [show Complex.I * ↑θ = ↑θ * Complex.I by ring, Complex.exp_mul_I]; ring
      · rw [show -(Complex.I * ↑θ) = (-↑θ) * Complex.I by ring, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg]; ring
    have hd_inv : ((d.val⁻¹ : BKSpinGroup) : BisectorMatrix) =
        !![Complex.exp (-(Complex.I * θ)), 0; 0, Complex.exp (Complex.I * θ)] := by
      have h1 : (d.val⁻¹ : BKSpinGroup) = bkKCurve 0 (-θ) := (bkKCurve_neg 0 θ).symm
      rw [h1]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bkKCurve, bkKMatrix]
      · rw [show -(Complex.I * ↑θ) = (-↑θ) * Complex.I by ring, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg]; ring
      · rw [show Complex.I * ↑θ = ↑θ * Complex.I by ring, Complex.exp_mul_I]; ring
    set M₁ : BisectorMatrix := ((u₁.val⁻¹ * g * u₁.val : BKSpinGroup) : BisectorMatrix)
    have hM₁00 : M₁ 0 0 = lam := hb00
    have hM₁01 : M₁ 0 1 = b := hb01
    have hM₁10 : M₁ 1 0 = 0 := hb10
    have hM₁11 : M₁ 1 1 = lam⁻¹ := hb11
    ext i j
    change ((d.val : BisectorMatrix) * M₁ * ((d.val⁻¹ : BKSpinGroup) : BisectorMatrix)) i j =
      (u₂.val⁻¹ * bkTranspose g * u₂.val) i j
    rw [hd_val, hd_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        hM₁00, hM₁01, hM₁10, hM₁11, hc00, hc01, hc10, hc11]
    · rw [mul_comm _ lam, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · rw [mul_comm _ b, mul_assoc, ← Complex.exp_add,
        show Complex.I * ↑θ + Complex.I * ↑θ = Complex.I * (2 * ↑θ) by ring, mul_comm]; exact hθ
    · rw [mul_comm _ lam⁻¹, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; erw [MulOneClass.mul_one]
  calc (u₂ * d * u₁⁻¹).val * g * (u₂ * d * u₁⁻¹).val⁻¹
      = u₂.val * (d.val * (u₁.val⁻¹ * g * u₁.val) * d.val⁻¹) * u₂.val⁻¹ := by
          simp [Subgroup.coe_mul, mul_assoc]
    _ = u₂.val * (u₂.val⁻¹ * bkTranspose g * u₂.val) * u₂.val⁻¹ := by rw [hconj_d]
    _ = bkTranspose g := by group

theorem IsKCentral.transpose_eq {E : Type*} {f : BKSpinGroup → E} (hf : IsKCentral f)
    (g : BKSpinGroup) : f (bkTranspose g) = f g := by
  obtain ⟨u, hu⟩ := bkSpinGroup_exists_su2_conj_transpose g
  rw [← hu, hf u g]

/-- **Strong Gelfand-pair commutativity** for `(SL₂(ℂ), SU(2))`: convolution of `K`-central
functions on `SL₂(ℂ)` is commutative under any left Haar measure `μ`. -/
theorem bkCentralConv_comm (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {f₁ f₂ : BKSpinGroup → ℂ} (h₁ : IsKCentral f₁) (h₂ : IsKCentral f₂) :
    bkConvolve μ f₁ f₂ = bkConvolve μ f₂ f₁ := by
  have : μ.IsMulRightInvariant := spin_right_invariant μ
  have hcentral : IsKCentral (bkConvolve μ f₁ f₂) := fun k g => by
    unfold bkConvolve
    rw [← integral_mul_left_eq_self (μ := μ) _ k.val,
      ← integral_mul_right_eq_self (μ := μ) _ k.val⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    change f₁ (k.val * (h * k.val⁻¹)) * f₂ ((k.val * (h * k.val⁻¹))⁻¹ * (k.val * g * k.val⁻¹)) =
      f₁ h * f₂ (h⁻¹ * g)
    have harg1 : k.val * (h * k.val⁻¹) = k.val * h * k.val⁻¹ := (mul_assoc _ _ _).symm
    have harg2 : (k.val * (h * k.val⁻¹))⁻¹ * (k.val * g * k.val⁻¹) = k.val * (h⁻¹ * g) * k.val⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    rw [harg2, harg1, h₁ k h, h₂ k (h⁻¹ * g)]
  funext g
  rw [← hcentral.transpose_eq g]
  unfold bkConvolve
  let J : bkRayleighCompactSubgroup := ⟨bkKCurve 1 (Real.pi / 2), bkKCurve_mem_compact 1 (Real.pi / 2)⟩
  rw [← integral_mul_left_eq_self (μ := μ)
        (fun h => f₁ h * f₂ (h⁻¹ * bkTranspose g)) (bkTranspose g * J.val),
      ← integral_mul_right_eq_self (μ := μ)
        (fun u => f₁ ((bkTranspose g * J.val) * u) *
          f₂ (((bkTranspose g * J.val) * u)⁻¹ * bkTranspose g)) J.val⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change f₁ ((bkTranspose g * J.val) * (u * J.val⁻¹)) *
      f₂ (((bkTranspose g * J.val) * (u * J.val⁻¹))⁻¹ * bkTranspose g) =
    f₂ u * f₁ (u⁻¹ * g)
  have hsp (x : BKSpinGroup) : J.val * x * J.val⁻¹ = bkTranspose x⁻¹ := by
    have hdet : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by rw [← Matrix.det_fin_two, x.det_coe]
    have hJ : (bkTranspose x * J.val) * x = J.val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, bkKCurve, bkKMatrix, bkTranspose, Matrix.mul_apply, Fin.sum_univ_two,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
      · ring
      · linear_combination hdet
      · linear_combination -hdet
      · ring
    have h1 : bkTranspose x * (J.val * x * J.val⁻¹) = 1 := by
      calc bkTranspose x * (J.val * x * J.val⁻¹) = ((bkTranspose x * J.val) * x) * J.val⁻¹ := by
            simp only [mul_assoc]
        _ = 1 := by rw [hJ, mul_inv_cancel]
    have h2 : bkTranspose x * bkTranspose x⁻¹ = 1 := by
      rw [← bkTranspose_mul, inv_mul_cancel]; ext i j; simp [bkTranspose]
    exact mul_left_cancel (h1.trans h2.symm)
  have h1' : (bkTranspose g * J.val) * (u * J.val⁻¹) = bkTranspose (u⁻¹ * g) := by
    calc (bkTranspose g * J.val) * (u * J.val⁻¹) = bkTranspose g * (J.val * u * J.val⁻¹) := by
          simp only [mul_assoc]
      _ = bkTranspose g * bkTranspose u⁻¹ := by rw [hsp u]
      _ = bkTranspose (u⁻¹ * g) := (bkTranspose_mul u⁻¹ g).symm
  have h2' : ((bkTranspose g * J.val) * (u * J.val⁻¹))⁻¹ * bkTranspose g = bkTranspose u := by
    calc ((bkTranspose g * J.val) * (u * J.val⁻¹))⁻¹ * bkTranspose g = J.val * u⁻¹ * J.val⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
      _ = bkTranspose (u⁻¹)⁻¹ := hsp u⁻¹
      _ = bkTranspose u := by rw [inv_inv]
  rw [h2', h1', h₁.transpose_eq, h₂.transpose_eq, mul_comm]

end StrongGelfand

/-! ## Section 3: Principal-Series Polar Integral and Harish-Chandra `Ξ` Majorization Core -/

section PrincipalSeriesPolar

/-- Möbius fractional-linear action of `SL₂(ℂ)` on `ℂ`. -/
@[expose] def psAct (g : BKSpinGroup) (z : ℂ) : ℂ :=
  (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)

/-- Automorphy factor `j(g, z) = g₁₀ z + g₁₁`. -/
@[expose] def psCocycle (g : BKSpinGroup) (z : ℂ) : ℂ :=
  g 1 0 * z + g 1 1

/-- Principal-series multiplier `|ζ|^{-2 + iν - m₀} ζ^{m₀}` on `ℂ`. -/
@[expose] def psWeight (m₀ : ℕ) (ν : ℝ) (ζ : ℂ) : ℂ :=
  if ζ = 0 then 0 else ((‖ζ‖ : ℂ) ^ (-(2 : ℂ) + Complex.I * (ν : ℂ) - (m₀ : ℂ))) * ζ ^ m₀

theorem psWeight_norm (m₀ : ℕ) (ν : ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖psWeight m₀ ν ζ‖ = ‖ζ‖ ^ (-2 : ℝ) := by
  unfold psWeight; rw [ite_eq_right hζ, norm_mul, norm_pow]
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  have hre : (-(2 : ℂ) + Complex.I * (ν : ℂ) - (m₀ : ℂ)).re = -2 - (m₀ : ℝ) := by simp
  rw [hre, ← Real.rpow_natCast ‖ζ‖ m₀, ← Real.rpow_add hpos]; congr 1; ring

/-- Polar-coordinate integration of a radial function on `ℂ`:
`∫ z : ℂ, h (‖z‖²) = π ∫_{r > 0} h r dr`. -/
theorem ps_radial_polar_integral (h : ℝ → ℝ) :
    (∫ z : ℂ, h (‖z‖ ^ 2)) = Real.pi * ∫ r in Set.Ioi (0 : ℝ), h r := by
  have h1 : (∫ z : ℂ, h (‖z‖ ^ 2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * h (p.1 ^ 2) := by
    rw [← Complex.integral_comp_polarCoord_symm (fun z : ℂ => h (‖z‖ ^ 2))]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    congr 2
    have hnorm : ‖(p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Set.mem_Ioi.mp hp.1).le,
        Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hnorm]
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod : (∫ p : ℝ × ℝ, p.1 * h (p.1 ^ 2) ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
      (∫ r in Set.Ioi (0 : ℝ), r * h (r ^ 2)) * ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) := by
    simpa only [mul_one] using integral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      (f := fun r : ℝ => r * h (r ^ 2)) (g := fun _ : ℝ => (1 : ℝ))
  rw [hprod]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
    Set.univ_inter, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    sub_neg_eq_add, smul_eq_mul, mul_one]
  have hsq : ∫ u in Set.Ioi (0 : ℝ), h u = ∫ r in Set.Ioi (0 : ℝ), (2 * r) * h (r ^ 2) := by
    have him : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; constructor
      · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos hr
      · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
    conv_lhs => rw [← him]
    rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ => (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ h12 => by
        exact (sq_eq_sq₀ (Set.mem_Ioi.mp hr₁).le (Set.mem_Ioi.mp hr₂).le).mp h12)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := Set.mem_Ioi.mp hr
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * r)]
  rw [hsq]
  have h2 : (∫ r in Set.Ioi (0 : ℝ), (2 * r) * h (r ^ 2)) =
      2 * ∫ r in Set.Ioi (0 : ℝ), r * h (r ^ 2) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [h2]; ring

/-- Exact Herz-majorization integral on `ℂ` giving Harish-Chandra `Ξ(a_t) = t / sinh t`. -/
theorem ps_xi_integral (t : ℝ) (ht : 0 ≤ t) :
    Real.exp t * (∫ z : ℂ, (1 / Real.pi) / ((1 + Real.exp (2 * t) * ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2))) =
      bkHarishChandraXi (bkCartanA t) := by
  rw [ps_radial_polar_integral (fun r => (1 / Real.pi) / ((1 + Real.exp (2 * t) * r) * (1 + r)))]
  have hpi : Real.pi * ∫ r in Set.Ioi (0 : ℝ),
      (1 / Real.pi) / ((1 + Real.exp (2 * t) * r) * (1 + r)) =
      ∫ r in Set.Ioi (0 : ℝ), 1 / ((1 + Real.exp (2 * t) * r) * (1 + r)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  unfold bkHarishChandraXi; rw [bkCartanT_bkCartanA ht]
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [mul_zero, Real.exp_zero, one_mul, ↓reduceIte]
    have hd : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun r : ℝ => -(1 + r)⁻¹) (1 / ((1 + x) * (1 + x))) x := fun x hx => by
      have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
      have h1 : HasDerivAt (fun r : ℝ => -(1 + r)⁻¹) (-(-1 / (1 + x) ^ 2)) x :=
        (((hasDerivAt_id x).const_add (1 : ℝ)).inv hpos.ne').neg
      convert h1 using 1
      field_simp [hpos.ne']
    have hcont0 : ContinuousAt (fun r : ℝ => -(1 + r)⁻¹) 0 :=
      (((continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)).neg)
    have htinf : Tendsto (fun r : ℝ => -(1 + r)⁻¹) atTop (𝓝 0) := by
      have hadd : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp hadd).neg
    have hint : IntegrableOn (fun r : ℝ => 1 / ((1 + r) * (1 + r))) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg hcont0.continuousWithinAt
        (fun x hx => hd x (Set.Ioi_subset_Ici_self hx))
        (fun x hx => by have := Set.mem_Ioi.mp hx; positivity) htinf
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htinf
    simpa using heval
  · simp only [htpos.ne', ↓reduceIte]
    set E : ℝ := Real.exp (2 * t)
    have hE1 : 1 < E := Real.one_lt_exp_iff.mpr (by linarith)
    have hEsub : 0 < E - 1 := sub_pos.mpr hE1
    let F : ℝ → ℝ := fun r => (E - 1)⁻¹ * Real.log ((1 + E * r) / (1 + r))
    have hd : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (1 / ((1 + E * x) * (1 + x))) x := fun x hx => by
      have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
      have h1 : 0 < 1 + E * x := by positivity
      have h2 : 0 < 1 + x := by positivity
      have hnum : HasDerivAt (fun r => 1 + E * r) E x := by
        simpa using ((hasDerivAt_id x).const_mul E).const_add 1
      have hden : HasDerivAt (fun r => 1 + r) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have hq := hnum.div hden h2.ne'
      have hlog := hq.log (div_pos h1 h2).ne'
      convert hlog.const_mul (E - 1)⁻¹ using 1
      dsimp only [Pi.div_apply]
      field_simp [hEsub.ne', h1.ne', h2.ne']; ring
    have hcont0 : ContinuousAt F 0 := by
      refine ContinuousAt.mul continuousAt_const ?_
      refine ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.div
        (continuous_const.add continuous_id).continuousAt (by norm_num : (1 : ℝ) + 0 ≠ 0)).log
        (by norm_num)
    have htinf : Tendsto F atTop (𝓝 ((E - 1)⁻¹ * (2 * t))) := by
      have hq : Tendsto (fun r : ℝ => (1 + E * r) / (1 + r)) atTop (𝓝 E) := by
        have heq : (fun r : ℝ => (1 + E * r) / (1 + r)) =ᶠ[atTop]
            fun r => (r⁻¹ + E) / (r⁻¹ + 1) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          field_simp [hr.ne']
        refine Tendsto.congr' heq.symm ?_
        have hd0 : Tendsto (fun r : ℝ => (r⁻¹ + E) / (r⁻¹ + 1)) atTop (𝓝 ((0 + E) / (0 + 1))) :=
          (tendsto_inv_atTop_zero.add_const E).div (tendsto_inv_atTop_zero.add_const (1 : ℝ))
            (by norm_num)
        simpa using hd0
      have hlog := (Real.continuousAt_log (by linarith : E ≠ 0)).tendsto.comp hq
      simpa [F, E, Real.log_exp] using hlog.const_mul (E - 1)⁻¹
    have hint : IntegrableOn (fun r : ℝ => 1 / ((1 + E * r) * (1 + r))) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg hcont0.continuousWithinAt
        (fun x hx => hd x (Set.Ioi_subset_Ici_self hx))
        (fun x hx => by have := Set.mem_Ioi.mp hx; positivity) htinf
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htinf
    rw [heval]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, Real.sinh_eq]
    have hE_eq : E = Real.exp t * Real.exp t := by dsimp [E]; rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hmul : Real.exp t * (Real.exp t - Real.exp (-t)) = E - 1 := by
      rw [mul_sub, ← hE_eq, mul_comm (Real.exp t), hinv]
    have hsinh_ne : (Real.exp t - Real.exp (-t)) / 2 ≠ 0 := by
      have : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr htpos).ne'
      rwa [Real.sinh_eq] at this
    have hsub_ne : Real.exp t - Real.exp (-t) ≠ 0 := fun h0 => hsinh_ne (by rw [h0]; norm_num)
    have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have hquot : Real.exp t * (E - 1)⁻¹ = (Real.exp t - Real.exp (-t))⁻¹ := by
      rw [← hmul, mul_inv_rev, mul_comm (Real.exp t - Real.exp (-t))⁻¹, ← mul_assoc,
        mul_inv_cancel₀ hexp_ne, one_mul]
    rw [← mul_assoc, hquot]
    field_simp [hsub_ne]

end PrincipalSeriesPolar

/-! ## Section 4: Non-Spherical Sobolev Assembly -/

section NonSphericalAssembly

/-- **Sobolev `Ξ`-decay assembly on `bkNonSphericalSubspace ρ`**: reduces the smooth non-spherical
matrix-coefficient `Ξ`-bound to the uniform `K`-isotypic `Ξ`-bound on `V^K = {0}`. -/
theorem bk_nonspherical_harishChandraXi_bound_of_ktype {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    {v w : V} (hv : v ∈ bkNonSphericalSubspace ρ) (hw : w ∈ bkNonSphericalSubspace ρ)
    (hvs : bkSmoothVector ρ v) (hws : bkSmoothVector ρ w) (g : BKSpinGroup)
    (hktype : ∀ m n : ℕ,
      ‖⟪(bkNonSphericalAction ρ).operator g (bkIsotypicProj (bkNonSphericalAction ρ) m ⟨v, hv⟩),
        bkIsotypicProj (bkNonSphericalAction ρ) n ⟨w, hw⟩⟫_ℂ‖ ≤
      C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) *
        ‖bkIsotypicProj (bkNonSphericalAction ρ) m ⟨v, hv⟩‖ *
        ‖bkIsotypicProj (bkNonSphericalAction ρ) n ⟨w, hw⟩‖ * bkHarishChandraXi g) :
    ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
      2 * C₀ * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkHarishChandraXi g := by
  let σ := bkNonSphericalAction ρ
  let v' : bkNonSphericalSubspace ρ := ⟨v, hv⟩
  let w' : bkNonSphericalSubspace ρ := ⟨w, hw⟩
  have hv_proj : bkNonSphericalProj ρ v = v' :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v'
  have hw_proj : bkNonSphericalProj ρ w = w' :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w'
  have hv'_s : bkSmoothVector σ v' := by
    have h1 := bkSmoothVector_map_intertwiner (bkNonSphericalProj ρ)
      (fun h x => (bkNonSphericalProj_equivariant ρ h x).symm) hvs
    rwa [hv_proj] at h1
  have hw'_s : bkSmoothVector σ w' := by
    have h1 := bkSmoothVector_map_intertwiner (bkNonSphericalProj ρ)
      (fun h x => (bkNonSphericalProj_equivariant ρ h x).symm) hws
    rwa [hw_proj] at h1
  have hproj_norm (x : V) : ‖bkNonSphericalProj ρ x‖ ≤ ‖x‖ := by
    have hsum := bkSphericalProj_add_nonSphericalProj ρ x
    have horth : ⟪(bkSphericalProj ρ x : V), (bkNonSphericalProj ρ x : V)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (bkNonSphericalProj ρ x).2 _ (bkSphericalProj ρ x).2
    have hsq : ‖(bkNonSphericalProj ρ x : V)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hsum, norm_add_sq (𝕜 := ℂ), horth, RCLike.zero_re, mul_zero, add_zero]
      simp [*]
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  have hv_sob : bkSobolevTwo σ v' ≤ bkSobolevTwo ρ v := by
    rw [← hv_proj]
    exact bkSobolevTwo_map_contraction (bkNonSphericalProj ρ)
      (fun h x => (bkNonSphericalProj_equivariant ρ h x).symm) hproj_norm
      (fun i => bkSmoothVector_kOrbit_differentiableAt ρ hvs i)
      (fun i j => bkSmoothVector_kOrbit_differentiableAt ρ (bkKDerivative_smooth ρ hvs j) i)
  have hw_sob : bkSobolevTwo σ w' ≤ bkSobolevTwo ρ w := by
    rw [← hw_proj]
    exact bkSobolevTwo_map_contraction (bkNonSphericalProj ρ)
      (fun h x => (bkNonSphericalProj_equivariant ρ h x).symm) hproj_norm
      (fun i => bkSmoothVector_kOrbit_differentiableAt ρ hws i)
      (fun i j => bkSmoothVector_kOrbit_differentiableAt ρ (bkKDerivative_smooth ρ hws j) i)
  obtain ⟨hv_summ, hv_le⟩ := bkIsotypic_summable_and_tsum_le_sobolevTwo σ v'
    (fun m => bkIsotypicProj σ m v') (bkIsotypicProj_pairwise_orth σ v')
    (bkIsotypicProj_casimir_eq σ hv'_s)
  obtain ⟨hw_summ, hw_le⟩ := bkIsotypic_summable_and_tsum_le_sobolevTwo σ w'
    (fun n => bkIsotypicProj σ n w') (bkIsotypicProj_pairwise_orth σ w')
    (bkIsotypicProj_casimir_eq σ hw'_s)
  have hxi_nn : 0 ≤ bkHarishChandraXi g := (bkHarishChandraXi_pos g).le
  have hbound_m (m : ℕ) :
      ‖⟪σ.operator g (bkIsotypicProj σ m v'), w'⟫_ℂ‖ ≤
        (C₀ * ((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖ * bkHarishChandraXi g) *
          (∑' n : ℕ, ((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖) := by
    have hdom := hw_summ.mul_left (C₀ * ((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖ * bkHarishChandraXi g)
    have hle_n (n : ℕ) : ‖⟪σ.operator g (bkIsotypicProj σ m v'), bkIsotypicProj σ n w'⟫_ℂ‖ ≤
        (C₀ * ((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖ * bkHarishChandraXi g) *
          (((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖) := (hktype m n).trans_eq (by ring)
    have hin : HasSum (fun n => ⟪σ.operator g (bkIsotypicProj σ m v'), bkIsotypicProj σ n w'⟫_ℂ)
        ⟪σ.operator g (bkIsotypicProj σ m v'), w'⟫_ℂ :=
      (bkIsotypicProj_hasSum σ w').mapL (innerSL ℂ (σ.operator g (bkIsotypicProj σ m v')))
    rw [← hin.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom hle_n).norm).trans
      ((Summable.tsum_le_tsum hle_n (Summable.of_norm_bounded hdom hle_n).norm hdom).trans_eq
        tsum_mul_left)
  have hinner_v : HasSum (fun m => ⟪σ.operator g (bkIsotypicProj σ m v'), w'⟫_ℂ)
      ⟪σ.operator g v', w'⟫_ℂ := by
    have hstar := (((bkIsotypicProj_hasSum σ v').mapL
      (σ.operator g).toContinuousLinearEquiv.toContinuousLinearMap).mapL
      (innerSL ℂ w')).mapL Complex.conjCLE.toContinuousLinearMap
    simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      innerSL_apply_apply, Complex.conjCLE_apply, inner_conj_symm] using hstar
  have hdom_v := hv_summ.mul_left
    (C₀ * bkHarishChandraXi g * (∑' n : ℕ, ((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖))
  have hle_m (m : ℕ) : ‖⟪σ.operator g (bkIsotypicProj σ m v'), w'⟫_ℂ‖ ≤
      (C₀ * bkHarishChandraXi g * (∑' n : ℕ, ((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖)) *
        (((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖) := (hbound_m m).trans_eq (by ring)
  have hsum_norm : ‖⟪σ.operator g v', w'⟫_ℂ‖ ≤
      (C₀ * bkHarishChandraXi g * (∑' n : ℕ, ((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖)) *
        (∑' m : ℕ, ((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖) := by
    rw [← hinner_v.tsum_eq]
    exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hdom_v hle_m).norm).trans
      ((Summable.tsum_le_tsum hle_m (Summable.of_norm_bounded hdom_v hle_m).norm hdom_v).trans_eq
        tsum_mul_left)
  have htsum_v_nn : 0 ≤ ∑' m : ℕ, ((m : ℝ) + 1) * ‖bkIsotypicProj σ m v'‖ := tsum_nonneg fun _ => by positivity
  have htsum_w_nn : 0 ≤ ∑' n : ℕ, ((n : ℝ) + 1) * ‖bkIsotypicProj σ n w'‖ := tsum_nonneg fun _ => by positivity
  have hsob_v : 0 ≤ bkSobolevTwo σ v' := (norm_nonneg _).trans (norm_sub_bkCasimir_le_sobolevTwo σ v')
  have hsob_w : 0 ≤ bkSobolevTwo σ w' := (norm_nonneg _).trans (norm_sub_bkCasimir_le_sobolevTwo σ w')
  have hsob_ρv : 0 ≤ bkSobolevTwo ρ v := hsob_v.trans hv_sob
  have hsob_ρw : 0 ≤ bkSobolevTwo ρ w := hsob_w.trans hw_sob
  calc ‖⟪ρ.operator g v, w⟫_ℂ‖ = ‖⟪σ.operator g v', w'⟫_ℂ‖ := rfl
    _ ≤ (C₀ * bkHarishChandraXi g * (Real.sqrt 2 * bkSobolevTwo σ w')) *
          (Real.sqrt 2 * bkSobolevTwo σ v') := hsum_norm.trans (by gcongr)
    _ = (Real.sqrt 2 ^ 2) * C₀ * bkSobolevTwo σ v' * bkSobolevTwo σ w' * bkHarishChandraXi g := by ring
    _ = 2 * C₀ * bkSobolevTwo σ v' * bkSobolevTwo σ w' * bkHarishChandraXi g := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * C₀ * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkHarishChandraXi g := by gcongr

/-- **Non-spherical mixing assembly**: converts any uniform `K`-isotypic `Ξ`-bound into the
`bkMixingDecay (s₀ + slack)` bound on `bkNonSphericalSubspace ρ` for `1 < s₀ < s₀ + slack < 2`. -/
theorem bk_nonspherical_subspace_mixing_bound_of_ktype (s₀ slack C₀ : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2) (hC₀ : 0 < C₀)
    (hktype : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), bkKFixedSubspace ρ = ⊥ →
      ∀ (m n : ℕ) (v w : V) (g : BKSpinGroup),
        ‖⟪ρ.operator g (bkIsotypicProj ρ m v), bkIsotypicProj ρ n w⟫_ℂ‖ ≤
          C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) *
            ‖bkIsotypicProj ρ m v‖ * ‖bkIsotypicProj ρ n w‖ * bkHarishChandraXi g) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkNonSphericalSubspace ρ → w ∈ bkNonSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀ + slack) g := by
  obtain ⟨C₁, hC₁, hdec⟩ := bkHarishChandraXi_le_mixingDecay (s₀ + slack) (by linarith) hθ.le
  refine ⟨2 * C₀ * C₁, by positivity, fun ρ v w g hv hw hvs hws => ?_⟩
  have hk0 : bkKFixedSubspace (bkNonSphericalAction ρ) = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    exact Subtype.ext (bkNonSphericalSubspace_kFixed_eq_zero ρ x.2 fun k =>
      congrArg Subtype.val (hx k))
  have hxi := bk_nonspherical_harishChandraXi_bound_of_ktype ρ C₀ hC₀.le hv hw hvs hws g
    (fun m n => hktype (bkNonSphericalAction ρ) hk0 m n ⟨v, hv⟩ ⟨w, hw⟩ g)
  have hsob_v : 0 ≤ bkSobolevTwo ρ v := (norm_nonneg _).trans (norm_sub_bkCasimir_le_sobolevTwo ρ v)
  have hsob_w : 0 ≤ bkSobolevTwo ρ w := (norm_nonneg _).trans (norm_sub_bkCasimir_le_sobolevTwo ρ w)
  calc ‖⟪ρ.operator g v, w⟫_ℂ‖
      ≤ 2 * C₀ * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkHarishChandraXi g := hxi
    _ ≤ 2 * C₀ * bkSobolevTwo ρ v * bkSobolevTwo ρ w * (C₁ * bkMixingDecay (s₀ + slack) g) :=
        mul_le_mul_of_nonneg_left (hdec g) (by positivity)
    _ = (2 * C₀ * C₁) * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀ + slack) g := by ring

/-- Equivariant contractions preserve smooth vectors and contract the
second-order Sobolev norm used in Kontorovich–Oh, Proposition 5.3. -/
theorem bkSmooth_contraction {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (T : V →L[ℂ] V)
    (ht : ∀ g v, T (ρ.operator g v) = ρ.operator g (T v))
    (hn : ∀ v, ‖T v‖ ≤ ‖v‖) {v : V} (hv : bkSmoothVector ρ v) :
    bkSmoothVector ρ (T v) ∧ bkSobolevTwo ρ (T v) ≤ bkSobolevTwo ρ v := by
  exact ⟨bkSmoothVector_map_intertwiner T ht hv,
    bkSobolevTwo_map_contraction T ht hn
      (fun i => bkSmoothVector_kOrbit_differentiableAt ρ hv i)
      (fun i j => bkSmoothVector_kOrbit_differentiableAt ρ (bkKDerivative_smooth ρ hv j) i)⟩

end NonSphericalAssembly

end Kontorovich.ApollonianLocalGlobal
