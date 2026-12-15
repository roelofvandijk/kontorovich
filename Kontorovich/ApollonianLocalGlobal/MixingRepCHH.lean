module
public import Kontorovich.ApollonianLocalGlobal.MixingRepTempered
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import PaperLib.RepresentationTheory.Compact.PeterWeylCharInterop.IsotypicProjectionSchurBridge
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.SU2.Exhaustion
import TauCeti.RepresentationTheory.SU2.Weyl.Integration
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cowling–Haagerup–Howe Herz Majorization and Weak-Containment `Ξ`-Bounds for `SL₂(ℂ)`

Proves Cowling–Haagerup–Howe [18, Theorem 1] for `SL₂(ℂ)`:
1. Exposed `SU(2)` isotypic projections `bkKTypeProj` and the sharp `L^∞` reproducing bound
   `‖(m + 1) ∫_K χ_m(h) f(h⁻¹ k) dh‖ ≤ (m + 1) ‖f‖_{L²(K)}`.
2. Stereographic/Gaussian `SU(2)` Haar factorization, Iwasawa `K P` cocycle `(κ, a)`,
   exact Harish-Chandra integral `∫_K a(g⁻¹ k)⁻² dμ_K = bkHarishChandraXi g` via `ps_xi_integral`,
   and the sharp `K`-type `Ξ`-bound for the unitary principal series `bkPrincipalSeries ν`.
3. Iwasawa Haar factorization on `SL₂(ℂ) = K · P` and Herz majorization `bkLeftReg_ktype_xi_bound`
   on the left regular representation `bkLeftReg` on `L²(SL₂(ℂ), bkCHHHaar)`.
4. `C_c(SL₂(ℂ))` integrated representations and the Cowling–Haagerup–Howe transfer theorems
   (`bk_ktype_xi_bound_of_cstar_le_reg`, `bk_ktype_xi_bound_of_weaklyContainedInReg`, and
   `bk_ktype_xi_bound_of_weaklyContainedInPrincipalSeries`).
-/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology
open Filter MeasureTheory Set

universe u

local instance (priority := low) mixingCHHRealNormedSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

/-- Ambient bi-invariant Haar measure on `SL₂(ℂ)`. -/
def bkCHHHaar : Measure BKSpinGroup := Classical.choose spin_haar_exists

instance bkCHHHaar_isHaar : bkCHHHaar.IsHaarMeasure := Classical.choose_spec spin_haar_exists
instance bkCHHHaar_isMulRightInvariant : bkCHHHaar.IsMulRightInvariant := spin_right_invariant bkCHHHaar

/-- Normalized Haar probability measure on `K = SU(2)`. -/
def bkCHHKHaar : Measure bkRayleighCompactSubgroup := TauCeti.haarProb bkRayleighCompactSubgroup

instance bkCHHKHaar_isProb : IsProbabilityMeasure bkCHHKHaar := TauCeti.isProbabilityMeasure_haarProb _
instance bkCHHKHaar_isHaar : bkCHHKHaar.IsHaarMeasure := TauCeti.isHaarMeasure_haarProb _
instance bkCHHKHaar_isMulRightInvariant : bkCHHKHaar.IsMulRightInvariant := TauCeti.isMulRightInvariant_haarProb _
instance bkCHHKHaar_isInvInvariant : bkCHHKHaar.IsInvInvariant := TauCeti.isInvInvariant_haarProb _

private theorem norm_nat_add_one_C (m : ℕ) : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
  rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-! ## Section 1: `SU(2)` Isotypic Projections and `L^∞` Reproducing Bound -/

section SU2Reproducing

private theorem bkCHHCompact_coe_continuous :
    Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val

private def bkCHHSU2Equiv : bkRayleighCompactSubgroup ≃ₜ* TauCeti.SU2 where
  toFun k := ⟨(k.val : BisectorMatrix), Matrix.mem_unitaryGroup_iff'.mpr k.property, k.val.det_coe⟩
  invFun u := ⟨⟨u.val, u.property.2⟩, Matrix.mem_unitaryGroup_iff'.mp u.property.1⟩
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext i j; rfl
  map_mul' _ _ := by ext i j; rfl
  continuous_toFun := Continuous.subtype_mk bkCHHCompact_coe_continuous _
  continuous_invFun := by
    have h1 : Continuous (fun u : TauCeti.SU2 => (⟨u.val, u.property.2⟩ : BKSpinGroup)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuous_iff.mpr continuous_subtype_val
    exact h1.subtype_mk _

private instance : SecondCountableTopology TauCeti.SU2 :=
  bkCHHSU2Equiv.symm.toHomeomorph.isEmbedding.secondCountableTopology

private theorem bkCHHSU2Equiv_mp :
    MeasurePreserving bkCHHSU2Equiv bkCHHKHaar (TauCeti.haarProb TauCeti.SU2) := by
  have hmeas : Measurable (bkCHHSU2Equiv : bkRayleighCompactSubgroup → TauCeti.SU2) :=
    bkCHHSU2Equiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  let μ := Measure.map bkCHHSU2Equiv bkCHHKHaar
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : μ.IsMulLeftInvariant := ⟨fun u => by
    rw [Measure.map_map (continuous_const_mul u).measurable hmeas]
    have hc : ((fun x => u * x) ∘ (bkCHHSU2Equiv : _ → _)) =
        ((bkCHHSU2Equiv : _ → _) ∘ fun k => bkCHHSU2Equiv.symm u * k) :=
      funext fun k => by simp [Function.comp, map_mul]
    rw [hc, ← Measure.map_map hmeas (continuous_const_mul (bkCHHSU2Equiv.symm u)).measurable,
      map_mul_left_eq_self bkCHHKHaar]⟩
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ (TauCeti.haarProb TauCeti.SU2)
  have hu := congrArg (fun ν : Measure TauCeti.SU2 => ν Set.univ) hsmul
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  change μ = TauCeti.haarProb TauCeti.SU2; rw [hsmul, ENNReal.coe_inj.mp hu.symm, one_smul]

private theorem bkCHHSU2Char_continuous (m : ℕ) :
    Continuous (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ)) :=
  Complex.continuous_ofReal.comp ((Polynomial.Chebyshev.U ℝ m).continuous.comp
    (Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp bkCHHCompact_coe_continuous))))

private theorem bkSU2_col1_entries (k : bkRayleighCompactSubgroup) :
    (k.val : BisectorMatrix) 0 1 = -star ((k.val : BisectorMatrix) 1 0) ∧
    (k.val : BisectorMatrix) 1 1 = star ((k.val : BisectorMatrix) 0 0) := by
  have hdet : k.val 0 0 * k.val 1 1 - k.val 0 1 * k.val 1 0 = 1 := by rw [← Matrix.det_fin_two, k.val.det_coe]
  have h00 := congrFun (congrFun (bk_rayleigh_compact_mul_adjoint k) 0) 0
  have h10 := congrFun (congrFun (bk_rayleigh_compact_mul_adjoint k) 1) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h10
  have h11 : k.val 1 1 = star (k.val 0 0) := by
    linear_combination star (k.val 0 0) * hdet + k.val 0 1 * h10 - k.val 1 1 * h00
  have h01' : k.val 1 0 + star (k.val 0 1) = 0 := by
    have h00' : k.val 0 0 * k.val 1 1 + k.val 0 1 * star (k.val 0 1) = 1 := by rwa [h11]
    have h10' : k.val 1 0 * k.val 1 1 + k.val 1 1 * star (k.val 0 1) = 0 := by linear_combination h10 + k.val 1 0 * h11
    linear_combination k.val 0 0 * h10' + star (k.val 0 1) * h00' - star (k.val 0 1) * hdet -
      (k.val 1 0 + star (k.val 0 1)) * h00'
  have h01 : k.val 0 1 = -star (k.val 1 0) := by
    have := congrArg star h01'; simp only [star_add, star_star, star_zero] at this; linear_combination this
  exact ⟨h01, h11⟩

private theorem bkSU2_eq_of_col0 {k₁ k₂ : bkRayleighCompactSubgroup}
    (hc0 : k₁.val 0 0 = k₂.val 0 0) (hc1 : k₁.val 1 0 = k₂.val 1 0) : k₁ = k₂ := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> dsimp only
  · exact hc0
  · exact (bkSU2_col1_entries k₁).1.trans ((congrArg (fun x => -star x) hc1).trans (bkSU2_col1_entries k₂).1.symm)
  · exact hc1
  · exact (bkSU2_col1_entries k₁).2.trans ((congrArg star hc0).trans (bkSU2_col1_entries k₂).2.symm)

private theorem bkCHHSU2Char_eq_symPower (m : ℕ) (k : bkRayleighCompactSubgroup) :
    (bkSU2Char m k : ℂ) = TauCeti.SU2.symPowerCharacter m (bkCHHSU2Equiv k) := by
  rw [TauCeti.SU2.symPowerCharacter_apply, TauCeti.SU2.character_symPower_eq_chebyshevU_eval]; unfold bkSU2Char
  have htr : Matrix.trace ((bkCHHSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) / 2 = ((k.val 0 0).re : ℂ) := by
    have hv : Matrix.trace ((bkCHHSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = k.val 0 0 + k.val 1 1 := by
      rw [Matrix.trace, Fin.sum_univ_two]; rfl
    rw [hv, (bkSU2_col1_entries k).2, Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [htr]
  have hev := congrArg (Polynomial.eval (algebraMap ℝ ℂ (k.val 0 0).re)) (Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ) m)
  rw [Polynomial.eval_map_apply] at hev; exact hev

/-- Exact `L²(SU(2))` normalization `∫_K χ_m(k)² dμ_K = 1` of the `SU(2)` irreducible characters. -/
theorem bkSU2Char_sq_integral (m : ℕ) :
    (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℝ) ^ 2 ∂bkCHHKHaar) = 1 := by
  have h1 := TauCeti.SU2.integral_character_symPower_mul_conj m m
  simp only [↓reduceIte] at h1
  rw [← bkCHHSU2Equiv_mp.integral_comp bkCHHSU2Equiv.toHomeomorph.measurableEmbedding] at h1
  have heq : (∫ k : bkRayleighCompactSubgroup,
      (TauCeti.SU2.symPower m).character (bkCHHSU2Equiv k) *
        (starRingEnd ℂ) ((TauCeti.SU2.symPower m).character (bkCHHSU2Equiv k)) ∂bkCHHKHaar) =
      ((∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℝ) ^ 2 ∂bkCHHKHaar : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have hk := bkCHHSU2Char_eq_symPower m k; rw [TauCeti.SU2.symPowerCharacter_apply] at hk
    dsimp only; rw [← hk, Complex.conj_ofReal]; push_cast; ring
  rw [heq] at h1; exact Complex.ofReal_injective (by simpa using h1)

private theorem bkCHHSU2Char_abs_le (m : ℕ) (k : bkRayleighCompactSubgroup) :
    |bkSU2Char m k| ≤ (m : ℝ) + 1 := by
  obtain ⟨e, he⟩ := ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel m) (TauCeti.SU2.continuous_symPowerModel m)
  have h2 := ContRepresentation.norm_character_apply_le (e.congr (TauCeti.SU2.symPowerModel m))
    (ContinuousLinearEquiv.continuous_congr e (TauCeti.SU2.continuous_symPowerModel m)) he (bkCHHSU2Equiv k)
  rw [ContinuousLinearEquiv.character_congr, TauCeti.SU2.character_symPowerModel,
    ← bkCHHSU2Char_eq_symPower m k, Complex.norm_real, Real.norm_eq_abs,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h2
  simpa using h2

private noncomputable def bkCHHIrrepEquiv (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))))) :=
  (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel d) (TauCeti.SU2.continuous_symPowerModel d)).choose

private noncomputable def bkCHHIrrepModel (d : ℕ) : TauCeti.IrrepModel ℂ TauCeti.SU2 where
  dim := Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1)))
  rep := (bkCHHIrrepEquiv d).congr (TauCeti.SU2.symPowerModel d)
  continuous_rep := ContinuousLinearEquiv.continuous_congr (bkCHHIrrepEquiv d) (TauCeti.SU2.continuous_symPowerModel d)
  isUnitary := (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel d) (TauCeti.SU2.continuous_symPowerModel d)).choose_spec
  isIrreducible := ContinuousLinearEquiv.isIrreducible_congr (bkCHHIrrepEquiv d) (TauCeti.SU2.isIrreducible_symPowerModel d)

private theorem bkCHHSU2Char_conv_eq_ite (m n : ℕ) (k : bkRayleighCompactSubgroup) :
    ((m : ℂ) + 1) * ((n : ℂ) + 1) *
      ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂bkCHHKHaar =
    if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0 := by
  have hpair : Pairwise fun i j : ℕ =>
      IsEmpty (_root_.ContRepresentation.Equiv (bkCHHIrrepModel i).rep (bkCHHIrrepModel j).rep) := by
    intro i j hij; refine ⟨fun e => hij ?_⟩
    have h1 := (TauCeti.SU2.symPowerModel i).congrEquiv (bkCHHIrrepEquiv i)
    have h2 := (TauCeti.SU2.symPowerModel j).congrEquiv (bkCHHIrrepEquiv j)
    exact (TauCeti.SU2.nonempty_equiv_symPower_iff i j).mp
      ⟨(TauCeti.SU2.symPowerModelEquiv i).trans
        ((ContRepresentation.nonempty_equiv_iff.mp ⟨h1.trans (e.trans h2.symm)⟩).some.trans
          (TauCeti.SU2.symPowerModelEquiv j).symm)⟩
  have hker (d : ℕ) (u : TauCeti.SU2) :
      ContRepresentation.isotypicKernel (bkCHHIrrepModel d).rep (bkCHHIrrepModel d).continuous_rep u =
        ((d : ℂ) + 1) * TauCeti.SU2.symPowerCharacter d u := by
    have hch : ContRepresentation.character (bkCHHIrrepModel d).rep (bkCHHIrrepModel d).continuous_rep =
        TauCeti.SU2.symPowerCharacter d := by
      rw [← TauCeti.SU2.character_symPowerModel d]; exact ContinuousLinearEquiv.character_congr _ (bkCHHIrrepModel d).continuous_rep
    have hreal : star (TauCeti.SU2.symPowerCharacter d u) = TauCeti.SU2.symPowerCharacter d u := by
      have hu := bkCHHSU2Char_eq_symPower d (bkCHHSU2Equiv.symm u); rw [bkCHHSU2Equiv.apply_symm_apply] at hu; rw [← hu]; simp
    rw [ContRepresentation.isotypicKernel_apply, hch, hreal, finrank_euclideanSpace_fin]; simp [bkCHHIrrepModel]
  have hconv := congrArg (fun f : C(TauCeti.SU2, ℂ) => f (bkCHHSU2Equiv k))
    (RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_eq_ite bkCHHIrrepModel hpair m n)
  rw [TauCeti.continuousConv_apply_eq_integral_mul_inv] at hconv
  have hleft : (∫ h, ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂bkCHHKHaar) =
      ∫ y : TauCeti.SU2, ContRepresentation.isotypicKernel (bkCHHIrrepModel m).rep (bkCHHIrrepModel m).continuous_rep (bkCHHSU2Equiv k * y⁻¹) *
        ContRepresentation.isotypicKernel (bkCHHIrrepModel n).rep (bkCHHIrrepModel n).continuous_rep y ∂TauCeti.haarProb TauCeti.SU2 := by
    conv_rhs => rw [← MeasureTheory.integral_mul_right_eq_self _ (bkCHHSU2Equiv k), ← MeasureTheory.integral_inv_eq_self]
    rw [← bkCHHSU2Equiv_mp.integral_comp bkCHHSU2Equiv.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
      simp only [hker, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, bkCHHSU2Char_eq_symPower, map_mul, map_inv])
  rw [show ((m : ℂ) + 1) * ((n : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂bkCHHKHaar =
        ∫ h, ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂bkCHHKHaar by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring), hleft, hconv]
  split_ifs with hmn
  · subst hmn; rw [hker, ← bkCHHSU2Char_eq_symPower]
  · simp

private theorem bkKTypeProj_integrable {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) (m : ℕ) (v : V) :
    Integrable (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ) • ρ.operator k.val v) bkCHHKHaar :=
  ((bkCHHSU2Char_continuous m).smul ((ρ.strong_continuous v).comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Exposed `m`-th `SU(2)` isotypic projection `P_m v = (m + 1) ∫_K χ_m(k) ρ(k) v dμ_K`. -/
def bkKTypeProj {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (m : ℕ) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => ((m : ℂ) + 1) •
        ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar
      map_add' := fun v w => by
        simp only [map_add, smul_add, integral_add (bkKTypeProj_integrable ρ m v) (bkKTypeProj_integrable ρ m w)]
      map_smul' := fun c v => by simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (((m : ℝ) + 1) ^ 2) fun v => by
      change ‖((m : ℂ) + 1) • ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar‖ ≤ _
      rw [norm_smul, norm_nat_add_one_C]
      have hint_le : ‖∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar‖ ≤ ((m : ℝ) + 1) * ‖v‖ :=
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun k => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, (ρ.operator k.val).norm_map]
          exact mul_le_mul_of_nonneg_right (bkCHHSU2Char_abs_le m k) (norm_nonneg v))).trans_eq
          (by simp [Measure.real, measure_univ])
      nlinarith [norm_nonneg v]

theorem bkKTypeProj_inner {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪bkKTypeProj ρ m v, w⟫_ℂ =
      ((m : ℂ) + 1) * ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar := by
  unfold bkKTypeProj
  change ⟪((m : ℂ) + 1) • ∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar, w⟫_ℂ = _
  rw [inner_smul_left, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp]; congr 1
  rw [← inner_conj_symm (∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar) w,
    ← integral_inner (bkKTypeProj_integrable ρ m v) w, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only; rw [inner_conj_symm, inner_smul_left, Complex.conj_ofReal])

theorem bkKTypeProj_selfAdjoint {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪bkKTypeProj ρ m v, w⟫_ℂ = ⟪v, bkKTypeProj ρ m w⟫_ℂ := by
  rw [bkKTypeProj_inner, ← inner_conj_symm, bkKTypeProj_inner, map_mul,
    show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, ← integral_conj, ← MeasureTheory.integral_inv_eq_self]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only; rw [map_mul, Complex.conj_ofReal, bkSU2Char_inv, inner_conj_symm, Subgroup.coe_inv,
      bkUnitaryAction_inner_inv, inv_inv])

theorem bkKTypeProj_comp {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m n : ℕ) (v : V) :
    bkKTypeProj ρ m (bkKTypeProj ρ n v) = if m = n then bkKTypeProj ρ m v else 0 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [bkKTypeProj_inner]
  have hinner (h : bkRayleighCompactSubgroup) : ⟪ρ.operator h.val (bkKTypeProj ρ n v), w⟫_ℂ =
      ((n : ℂ) + 1) * ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar := by
    rw [bkUnitaryAction_inner_inv, bkKTypeProj_inner]; congr 1
    rw [← MeasureTheory.integral_mul_left_eq_self _ h⁻¹]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      dsimp only; rw [Subgroup.coe_mul, Subgroup.coe_inv, ρ.map_mul, (ρ.operator h.val⁻¹).inner_map_map])
  simp_rw [hinner]
  have hF_int : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (bkSU2Char n (p.1⁻¹ * p.2) : ℂ) *
        ⟪ρ.operator p.2.val v, w⟫_ℂ) (bkCHHKHaar.prod bkCHHKHaar) :=
    ((((continuous_const.mul ((bkCHHSU2Char_continuous m).comp continuous_fst)).mul
      ((bkCHHSU2Char_continuous n).comp (continuous_fst.inv.mul continuous_snd))).mul
      (((ρ.strong_continuous v).comp (continuous_subtype_val.comp continuous_snd)).inner
        continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs : ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) *
        ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar) ∂bkCHHKHaar =
      ∫ h, ∫ k, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) *
        ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar ∂bkCHHKHaar := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only; rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ k, ∫ h, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) *
        ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar ∂bkCHHKHaar) =
      ∫ k, (if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0) * ⟪ρ.operator k.val v, w⟫_ℂ ∂bkCHHKHaar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only; rw [← bkCHHSU2Char_conv_eq_ite m n k, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hrhs]; split_ifs with hmn
  · rw [bkKTypeProj_inner, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  · simp

theorem bkKTypeProj_norm_le {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v : V) :
    ‖bkKTypeProj ρ m v‖ ≤ ‖v‖ := by
  by_cases h0 : bkKTypeProj ρ m v = 0
  · simp [h0]
  have hpos : 0 < ‖bkKTypeProj ρ m v‖ := norm_pos_iff.mpr h0
  have hidem : bkKTypeProj ρ m (bkKTypeProj ρ m v) = bkKTypeProj ρ m v := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hi : ⟪bkKTypeProj ρ m v, bkKTypeProj ρ m v⟫_ℂ = ⟪bkKTypeProj ρ m v, v⟫_ℂ := by
    rw [← bkKTypeProj_selfAdjoint, hidem]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (bkKTypeProj ρ m v) v
  erw [← hi, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at hcs
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcs
  nlinarith

private theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ; set B := ∫ x, f x * g x ∂μ; set C := ∫ x, g x ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _; have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (f x - t * g x) ^ 2) = fun x => (f x ^ 2 - (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 :=
      funext fun _ => by ring
    have hsub_int : Integrable (fun x => f x ^ 2 - (2 * t) * (f x * g x)) μ := hf.sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add hsub_int (hg.const_mul (t ^ 2)), integral_sub hf (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn; linarith
  by_cases hC0 : C = 0
  · have hB0 : B = 0 := by
      by_contra hne; have h1 := hquad ((A + 1) / (2 * B))
      rw [hC0, mul_zero, add_zero, show 2 * ((A + 1) / (2 * B)) * B = A + 1 by field_simp [hne]] at h1; linarith
    rw [hB0]; positivity
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hBsq : B ^ 2 ≤ A * C := by
      have h1 := hquad (B / C)
      have heq : A - 2 * (B / C) * B + (B / C) ^ 2 * C = (A * C - B ^ 2) / C := by field_simp [hC0]; ring
      rw [heq, div_nonneg_iff] at h1; rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    have hsq : (Real.sqrt A * Real.sqrt C) ^ 2 = A * C := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hC]
    nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg C)]

/-- Exact `SU(2)` `L^∞` reproducing bound:
`‖(m + 1) ∫_K χ_m(h) f(h⁻¹ k) dh‖ ≤ (m + 1) ‖f‖_{L²(K)}`. -/
theorem bkSU2_isotypic_linfty_bound (m : ℕ) {f : bkRayleighCompactSubgroup → ℂ}
    (hf : MemLp f 2 bkCHHKHaar) (k : bkRayleighCompactSubgroup) :
    ‖((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * f (h⁻¹ * k) ∂bkCHHKHaar‖ ≤
      ((m : ℝ) + 1) * Real.sqrt (∫ u, ‖f u‖ ^ 2 ∂bkCHHKHaar) := by
  rw [norm_mul, norm_nat_add_one_C]; gcongr
  have hshift_mp : MeasurePreserving (fun h : bkRayleighCompactSubgroup => h⁻¹ * k) bkCHHKHaar bkCHHKHaar :=
    (measurePreserving_mul_right bkCHHKHaar k).comp (Measure.measurePreserving_inv bkCHHKHaar)
  have hf_shift := hf.comp_measurePreserving hshift_mp
  have hchi_cont : Continuous (fun h : bkRayleighCompactSubgroup => |bkSU2Char m h|) :=
    ((bkCHHSU2Char_continuous m).norm).congr fun h => by simp [Complex.norm_real, Real.norm_eq_abs]
  have hprod_int : Integrable (fun h => |bkSU2Char m h| * ‖f (h⁻¹ * k)‖) bkCHHKHaar :=
    (hf_shift.norm.integrable one_le_two).bdd_mul hchi_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => by rw [Real.norm_eq_abs, abs_abs]; exact bkCHHSU2Char_abs_le m h)
  have h1 : ‖∫ h, (bkSU2Char m h : ℂ) * f (h⁻¹ * k) ∂bkCHHKHaar‖ ≤ ∫ h, |bkSU2Char m h| * ‖f (h⁻¹ * k)‖ ∂bkCHHKHaar :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun h => by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
  have h2 := integral_mul_le_sqrt_mul_sqrt
    ((hchi_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hf_shift.norm.integrable_sq hprod_int
  have hchi1 : (∫ h, |bkSU2Char m h| ^ 2 ∂bkCHHKHaar) = 1 := by simpa [sq_abs] using bkSU2Char_sq_integral m
  have hf_eq : (∫ h, ‖f (h⁻¹ * k)‖ ^ 2 ∂bkCHHKHaar) = ∫ u, ‖f u‖ ^ 2 ∂bkCHHKHaar := by
    rw [← MeasureTheory.integral_mul_right_eq_self (μ := bkCHHKHaar) (fun u => ‖f u‖ ^ 2) k,
      ← MeasureTheory.integral_inv_eq_self (μ := bkCHHKHaar) (fun u => ‖f (u * k)‖ ^ 2)]
  dsimp only [Function.comp_apply] at h2
  rw [hchi1, Real.sqrt_one, one_mul, hf_eq] at h2; exact h1.trans h2

end SU2Reproducing

/-! ## Section 2: Stereographic/Gaussian `SU(2)`, Iwasawa Cocycle, and Principal-Series `Ξ`-Bound -/

section PrincipalSeriesCHH

private def bkGauss1 : Measure ℂ :=
  volume.withDensity (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)))

private def bkGauss2 : Measure (ℂ × ℂ) := bkGauss1.prod bkGauss1

private instance bkGauss1_isProb : IsProbabilityMeasure bkGauss1 := ⟨by
  rw [bkGauss1, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hval : (∫ z : ℂ, Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) = 1 := by
    rw [ps_radial_polar_integral (fun r => Real.pi⁻¹ * Real.exp (-r)), integral_const_mul,
      ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul, integral_exp_neg_Ioi_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hval)
    (Filter.Eventually.of_forall fun _ => by positivity), hval, ENNReal.ofReal_one]⟩

private instance : IsProbabilityMeasure bkGauss2 := Measure.prod.instIsProbabilityMeasure _ _

/-- Projection `(z₁, z₂) ↦ ‖z‖⁻¹ !![z₁, -conj z₂; z₂, conj z₁]` from `ℂ × ℂ` to `SU(2)`. -/
def bkNormToSU2 (z : ℂ × ℂ) : bkRayleighCompactSubgroup :=
  let r : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  if hr : r = 0 then 1
  else
    let a : ℂ := z.1 / (r : ℂ); let b : ℂ := z.2 / (r : ℂ)
    have hnorm : star a * a + star b * b = 1 := by
      have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hrsq : (r : ℂ) ^ 2 = ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      have hsm (w : ℂ) : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hne : ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        rw [← hrsq]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hrpos.ne')
      simp only [a, b, map_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, ← sq, hrsq, hsm, hsm]
      push_cast; exact div_self (by simpa using hne)
    ⟨Matrix.SpecialLinearGroup.mk !![a, -star b; b, star a] (by simp only [Matrix.det_fin_two_of]; linear_combination hnorm),
      by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        · exact hnorm
        · ring
        · ring
        · simp only [Complex.star_def] at hnorm ⊢; linear_combination hnorm⟩

private theorem bkNormToSU2_continuousOn : ContinuousOn bkNormToSU2 {z : ℂ × ℂ | z ≠ (0, 0)} := by
  let U : Set (ℂ × ℂ) := {z : ℂ × ℂ | z ≠ (0, 0)}
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuousOn_iff.mpr ?_
  have hr_ne : ∀ z ∈ U, Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≠ 0 := fun z hz h0 => by
    apply hz; have hsq : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 0 := by
      have := congrArg (· ^ 2) h0; simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)] using this
    exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
      (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  refine ContinuousOn.congr (f := fun z : ℂ × ℂ =>
      let r : ℂ := (Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) : ℂ)
      (!![z.1 / r, -star (z.2 / r); z.2 / r, star (z.1 / r)] : BisectorMatrix) i j) ?_
    (fun z hz => by
      change ((bkNormToSU2 z).val : BisectorMatrix) i j = _
      simp only [bkNormToSU2, hr_ne z hz, ↓reduceDIte, Matrix.SpecialLinearGroup.coe_mk])
  have hrc : ContinuousOn (fun z : ℂ × ℂ => (Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) : ℂ)) U := by fun_prop
  have hrneC : ∀ z ∈ U, (Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) : ℂ) ≠ 0 := fun z hz => Complex.ofReal_ne_zero.mpr (hr_ne z hz)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · exact continuousOn_fst.div hrc hrneC
  · exact (continuousOn_snd.div hrc hrneC).star.neg
  · exact continuousOn_snd.div hrc hrneC
  · exact (continuousOn_fst.div hrc hrneC).star

private theorem bkNormToSU2_measurable : Measurable bkNormToSU2 := by
  let U : Set (ℂ × ℂ) := {z : ℂ × ℂ | z ≠ (0, 0)}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  refine measurable_of_isOpen fun s hs => ?_
  have hsplit : bkNormToSU2 ⁻¹' s = (U ∩ bkNormToSU2 ⁻¹' s) ∪ (bkNormToSU2 ⁻¹' s ∩ Uᶜ) := by
    ext z; by_cases hz : z ∈ U <;> simp [hz]
  rw [hsplit]; refine MeasurableSet.union (bkNormToSU2_continuousOn.isOpen_inter_preimage hU hs).measurableSet ?_
  by_cases h1 : (1 : bkRayleighCompactSubgroup) ∈ s
  · have heq : bkNormToSU2 ⁻¹' s ∩ Uᶜ = {(0, 0)} := by
      ext z; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨by simp [h, bkNormToSU2, h1], h⟩⟩
    rw [heq]; exact measurableSet_singleton _
  · have heq : bkNormToSU2 ⁻¹' s ∩ Uᶜ = ∅ := by
      ext z; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_empty_iff_false, iff_false, not_and]
      intro hmem hz0; apply h1; simpa [hz0, bkNormToSU2] using hmem
    rw [heq]; exact MeasurableSet.empty

private theorem bkNormToSU2_scale_pos {r : ℝ} (hr : 0 < r) (w : ℂ × ℂ) :
    bkNormToSU2 ((r : ℂ) * w.1, (r : ℂ) * w.2) = bkNormToSU2 w := by
  by_cases hw : Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) = 0
  · have hsq : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 0 := by
      have := congrArg (· ^ 2) hw; simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)] using this
    have h01 : w.1 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖])
    have h02 : w.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖])
    have hw0 : w = (0, 0) := Prod.ext h01 h02
    simp [hw0]
  · have hrl : Real.sqrt (‖(r : ℂ) * w.1‖ ^ 2 + ‖(r : ℂ) * w.2‖ ^ 2) = r * Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have hne : r * Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≠ 0 := mul_ne_zero hr.ne' hw
    refine bkSU2_eq_of_col0 ?_ ?_
    · unfold bkNormToSU2
      simp only [hrl, hne, hw, ↓reduceDIte, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
        Matrix.cons_val_zero, Complex.ofReal_mul]
      exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')
    · unfold bkNormToSU2
      simp only [hrl, hne, hw, ↓reduceDIte, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
      exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

private theorem bkSU2_mul_C2_norm_sq (h : bkRayleighCompactSubgroup) (z : ℂ × ℂ) :
    ‖h.val 0 0 * z.1 + h.val 0 1 * z.2‖ ^ 2 + ‖h.val 1 0 * z.1 + h.val 1 1 * z.2‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  have hu := h.property
  have h00 := congrFun (congrFun hu 0) 0; have h01 := congrFun (congrFun hu 0) 1
  have h10 := congrFun (congrFun hu 1) 0; have h11 := congrFun (congrFun hu 1) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  have hsm (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := by rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  apply Complex.ofReal_injective; simp only [Complex.ofReal_add, hsm, star_add, star_mul]
  linear_combination star z.1 * z.1 * h00 + star z.1 * z.2 * h01 + star z.2 * z.1 * h10 + star z.2 * z.2 * h11

private theorem bkGauss2_eq_withDensity :
    bkGauss2 = (volume : Measure (ℂ × ℂ)).withDensity (fun z =>
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.1‖ ^ 2)) * ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.2‖ ^ 2))) := by
  let d : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))
  have hd : Measurable d := ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_norm.pow_const 2).neg.exp))
  have hρ : Measurable (fun z : ℂ × ℂ => d z.1 * d z.2) := (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  refine Measure.ext fun s hs => ?_
  rw [bkGauss2, bkGauss1, Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.volume_eq_prod, lintegral_prod _ (hρ.indicator hs).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun z₁ => ?_
  dsimp only [Pi.mul_apply]
  rw [withDensity_apply _ (hs.preimage measurable_prodMk_left),
    ← lintegral_indicator (hs.preimage measurable_prodMk_left),
    ← lintegral_const_mul _ (hd.indicator (hs.preimage measurable_prodMk_left))]
  exact lintegral_congr fun z₂ => by by_cases hm : (z₁, z₂) ∈ s <;> simp [hm, d]

private theorem bkSU2_mul_C2_vol_eq (h : bkRayleighCompactSubgroup) :
    Measure.map (fun z : ℂ × ℂ => (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2))
      (volume : Measure (ℂ × ℂ)) = volume := by
  let L : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ) :=
    { toFun := fun z => (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2)
      map_add' := fun _ _ => by ext <;> simp <;> ring
      map_smul' := fun _ _ => by ext <;> simp [Complex.real_smul] <;> ring }
  let e : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun z => ![z.1.re, z.1.im, z.2.re, z.2.im]
      invFun := fun v => (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
      left_inv := fun _ => by ext <;> simp
      right_inv := fun _ => by ext i; fin_cases i <;> simp }
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix' (e.conj L)
  have hMnorm (v : Fin 4 → ℝ) : dotProduct (M.mulVec v) (M.mulVec v) = dotProduct v v := by
    have heq (z : ℂ × ℂ) : dotProduct (e z) (e z) = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      simp [dotProduct, Fin.sum_univ_four, e, Complex.sq_norm, Complex.normSq_apply]; ring
    have hmv : M.mulVec v = e (L (e.symm v)) := by
      change (Matrix.toLin' (LinearMap.toMatrix' (e.conj L))) v = _; rw [Matrix.toLin'_toMatrix']; rfl
    rw [hmv, heq]; simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [bkSU2_mul_C2_norm_sq h, ← heq, e.apply_symm_apply]
  have hMorth : Mᵀ * M = 1 := by
    ext i j
    have hpol := hMnorm (Pi.single i 1 + Pi.single j 1)
    have h1 := hMnorm (Pi.single i 1); have h2 := hMnorm (Pi.single j 1)
    have hdp (u w : Fin 4 → ℝ) : dotProduct (M.mulVec u) (M.mulVec w) = dotProduct u ((Mᵀ * M).mulVec w) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2,
      dotProduct_add, add_dotProduct, add_dotProduct] at hpol
    have hdot : dotProduct (M.mulVec (Pi.single i 1)) (M.mulVec (Pi.single j 1)) =
        dotProduct (Pi.single i (1 : ℝ)) (Pi.single j 1) := by
      linarith [dotProduct_comm (M.mulVec (Pi.single i 1)) (M.mulVec (Pi.single j 1)),
        dotProduct_comm (Pi.single i (1 : ℝ)) (Pi.single j 1)]
    rw [hdp] at hdot
    have hL : dotProduct (Pi.single i (1 : ℝ)) ((Mᵀ * M).mulVec (Pi.single j 1)) = (Mᵀ * M) i j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hR : dotProduct (Pi.single i (1 : ℝ)) (Pi.single j 1) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      simp [dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm]
    linarith
  have hdet_abs : |LinearMap.det L| = 1 := by
    have h1 : LinearMap.det L = M.det := by
      rw [← LinearMap.det_conj L e, ← LinearMap.det_toMatrix']; rfl
    have hsq : M.det ^ 2 = 1 := by
      rw [sq]; calc M.det * M.det = Mᵀ.det * M.det := by rw [Matrix.det_transpose]
        _ = (Mᵀ * M).det := (Matrix.det_mul Mᵀ M).symm
        _ = 1 := by rw [hMorth, Matrix.det_one]
    rw [h1]; nlinarith [sq_abs M.det, abs_nonneg M.det]
  have hdet_ne : LinearMap.det L ≠ 0 := fun h0 => by rw [h0, abs_zero] at hdet_abs; norm_num at hdet_abs
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    change (volume.prod volume : Measure (ℂ × ℂ)).IsAddHaarMeasure; infer_instance
  change Measure.map L (volume : Measure (ℂ × ℂ)) = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℂ × ℂ)) hdet_ne,
    abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_smul]

private theorem bkSU2_mul_C2_measurePreserving (h : bkRayleighCompactSubgroup) :
    MeasurePreserving (fun z : ℂ × ℂ =>
        (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2)) bkGauss2 bkGauss2 := by
  let L : ℂ × ℂ → ℂ × ℂ := fun z => (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2)
  have hmeasL : Measurable L := by fun_prop
  refine ⟨hmeasL, ?_⟩
  let ρ : ℂ × ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.1‖ ^ 2)) * ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.2‖ ^ 2))
  have hρ_meas : Measurable ρ :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_fst.norm.pow_const 2).neg.exp))).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_snd.norm.pow_const 2).neg.exp)))
  rw [bkGauss2_eq_withDensity]; refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmeasL hs, withDensity_apply _ (hmeasL hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmeasL hs), ← lintegral_indicator hs]
  have hρL (z : ℂ × ℂ) : ρ (L z) = ρ z := by
    have hnn (w : ℂ) : 0 ≤ Real.pi⁻¹ * Real.exp (-‖w‖ ^ 2) := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos _).le
    simp only [ρ, ← ENNReal.ofReal_mul (hnn _)]; congr 1
    have hexp : Real.exp (-‖(L z).1‖ ^ 2) * Real.exp (-‖(L z).2‖ ^ 2) = Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [bkSU2_mul_C2_norm_sq h z]
    calc Real.pi⁻¹ * Real.exp (-‖(L z).1‖ ^ 2) * (Real.pi⁻¹ * Real.exp (-‖(L z).2‖ ^ 2))
        = Real.pi⁻¹ * Real.pi⁻¹ * (Real.exp (-‖(L z).1‖ ^ 2) * Real.exp (-‖(L z).2‖ ^ 2)) := by ring
      _ = Real.pi⁻¹ * Real.pi⁻¹ * (Real.exp (-‖z.1‖ ^ 2) * Real.exp (-‖z.2‖ ^ 2)) := by rw [hexp]
      _ = _ := by ring
  have hind : (fun z => (L ⁻¹' s).indicator ρ z) = fun z => s.indicator ρ (L z) :=
    funext fun z => by by_cases hm : L z ∈ s <;> simp [hm, hρL z]
  rw [hind, ← lintegral_map (hρ_meas.indicator hs) hmeasL, bkSU2_mul_C2_vol_eq h]

private theorem bkNormToSU2_map_gauss2 : Measure.map bkNormToSU2 bkGauss2 = bkCHHKHaar := by
  let μ := Measure.map bkNormToSU2 bkGauss2
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply bkNormToSU2_measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hzero : bkGauss2 {(0, 0)} = 0 := by
    have h1 : bkGauss1 {0} = 0 := by
      rw [bkGauss1, withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
        measure_singleton, zero_smul, lintegral_zero_measure]
    rw [show ({(0, 0)} : Set (ℂ × ℂ)) = {0} ×ˢ {0} by ext ⟨a, b⟩; simp, bkGauss2, Measure.prod_prod, h1, zero_mul]
  have hmul_ae (h : bkRayleighCompactSubgroup) :
      (fun z : ℂ × ℂ => bkNormToSU2 (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2)) =ᵐ[bkGauss2]
        (fun z : ℂ × ℂ => h * bkNormToSU2 z) := by
    have hae : ∀ᵐ z : ℂ × ℂ ∂bkGauss2, z ≠ (0, 0) := by rw [ae_iff]; simpa using hzero
    filter_upwards [hae] with z hz
    have hr0 : Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≠ 0 := fun h0 => by
      apply hz; have hsq : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 0 := by
        have := congrArg (· ^ 2) h0; simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)] using this
      exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
        (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
    refine bkSU2_eq_of_col0 ?_ ?_
    · change (bkNormToSU2 _).val 0 0 = (h.val * (bkNormToSU2 z).val) 0 0
      unfold bkNormToSU2; simp only [bkSU2_mul_C2_norm_sq h z, hr0, ↓reduceDIte,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · change (bkNormToSU2 _).val 1 0 = (h.val * (bkNormToSU2 z).val) 1 0
      unfold bkNormToSU2; simp only [bkSU2_mul_C2_norm_sq h z, hr0, ↓reduceDIte,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have : μ.IsMulLeftInvariant := ⟨fun h => by
    have hmp := bkSU2_mul_C2_measurePreserving h
    rw [show μ = Measure.map bkNormToSU2 bkGauss2 from rfl,
      Measure.map_map (continuous_const_mul h).measurable bkNormToSU2_measurable]
    calc Measure.map ((fun k => h * k) ∘ bkNormToSU2) bkGauss2
        = Measure.map (bkNormToSU2 ∘ fun z : ℂ × ℂ =>
            (h.val 0 0 * z.1 + h.val 0 1 * z.2, h.val 1 0 * z.1 + h.val 1 1 * z.2)) bkGauss2 :=
          Measure.map_congr (hmul_ae h).symm
      _ = Measure.map bkNormToSU2 (Measure.map _ bkGauss2) := (Measure.map_map bkNormToSU2_measurable hmp.measurable).symm
      _ = Measure.map bkNormToSU2 bkGauss2 := by rw [hmp.map_eq]⟩
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ bkCHHKHaar
  have hu := congrArg (fun ν : Measure bkRayleighCompactSubgroup => ν Set.univ) hsmul
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  change μ = bkCHHKHaar; rw [hsmul, ENNReal.coe_inj.mp hu.symm, one_smul]

private theorem bkComplex_mul_vol_eq {z₁ : ℂ} (hz₁ : z₁ ≠ 0) :
    Measure.map (fun w : ℂ => z₁ * w) (volume : Measure ℂ) = ENNReal.ofReal (‖z₁‖ ^ 2)⁻¹ • volume := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun w => z₁ * w
      map_add' := fun _ _ => mul_add _ _ _
      map_smul' := fun c w => by simp [Complex.real_smul]; ring }
  let e : ℂ ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![w.re, w.im]
      invFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
      left_inv := fun _ => Complex.ext rfl rfl
      right_inv := fun _ => by ext i; fin_cases i <;> simp }
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix' (e.conj L)
  have hM : M = !![z₁.re, -z₁.im; z₁.im, z₁.re] := by
    ext i j
    have hv (u : Fin 2 → ℝ) : M.mulVec u = e (L (e.symm u)) := by
      change (Matrix.toLin' (LinearMap.toMatrix' (e.conj L))) u = _; rw [Matrix.toLin'_toMatrix']; rfl
    have hcol := congrFun (hv (Pi.single j 1)) i
    fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, e, L] at hcol ⊢ <;> linarith
  have hdet : LinearMap.det L = ‖z₁‖ ^ 2 := by
    have h1 : LinearMap.det L = M.det := by rw [← LinearMap.det_conj L e, ← LinearMap.det_toMatrix']; rfl
    rw [h1, hM, Matrix.det_fin_two_of, Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < ‖z₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz₁)
  change Measure.map L (volume : Measure ℂ) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) (by rw [hdet]; exact hpos.ne'),
    hdet, abs_of_pos (inv_pos.mpr hpos)]

private theorem lintegral_r_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a * r)))) = ENNReal.ofReal (a ^ 2)⁻¹ := by
  let G : ℝ → ℝ := fun r => -((a * r + 1) / a ^ 2) * Real.exp (-(a * r))
  have hd : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt G (r * Real.exp (-(a * r))) r := fun r _ => by
    have h1 : HasDerivAt (fun u => -((a * u + 1) / a ^ 2)) (-a⁻¹) r := by
      convert ((((hasDerivAt_id r).const_mul a).add_const 1).div_const (a ^ 2)).neg using 1
      · ext u; simp
      · field_simp [ha.ne']
    have h2 : HasDerivAt (fun u => Real.exp (-(a * u))) (Real.exp (-(a * r)) * (-a)) r := by
      convert (((hasDerivAt_id r).const_mul a).neg).exp using 1
      · ext u; simp
      · simp only [Pi.neg_apply, id_eq]; ring
    convert h1.mul h2 using 1; field_simp [ha.ne']; ring
  have ht0 : Tendsto G atTop (𝓝 0) := by
    have hm : Tendsto (fun r : ℝ => a * r) atTop atTop := tendsto_id.const_mul_atTop ha
    have hG : G = fun r => -(a ^ 2)⁻¹ * ((a * r) * Real.exp (-(a * r)) + Real.exp (-(a * r))) :=
      funext fun r => by dsimp [G]; ring
    rw [hG]; simpa using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hm).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hm)).const_mul (-(a ^ 2)⁻¹)
  have hi := integrableOn_Ioi_deriv_of_nonneg (by unfold G; fun_prop : ContinuousAt G 0).continuousWithinAt
    (fun r hr => hd r (Set.Ioi_subset_Ici_self hr)) (fun r hr => by have := Set.mem_Ioi.mp hr; positivity) ht0
  have hv : (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(a * r))) = (a ^ 2)⁻¹ := by
    simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
    have := Set.mem_Ioi.mp hr; positivity), hv]

private theorem lintegral_r3_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 * Real.exp (-(a * r ^ 2)))) = ENNReal.ofReal (2 * a ^ 2)⁻¹ := by
  have him : (fun r : ℝ => r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; exact ⟨fun ⟨r, hr, h⟩ => h ▸ sq_pos_of_pos hr, fun hu => ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have h1 := lintegral_r_exp_neg_mul ha
  conv_lhs at h1 => rw [← him]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun r _ => (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun r₁ hr₁ r₂ hr₂ h12 => (sq_eq_sq₀ (Set.mem_Ioi.mp hr₁).le (Set.mem_Ioi.mp hr₂).le).mp h12)] at h1
  have h2 : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal |(2 : ℝ) * r ^ (2 - 1)| * ENNReal.ofReal (r ^ 2 * Real.exp (-(a * r ^ 2)))) =
      ENNReal.ofReal 2 * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 * Real.exp (-(a * r ^ 2))) := by
    have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3 * Real.exp (-(a * r ^ 2)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 3).mul ((measurable_const.mul (measurable_id.pow_const 2)).neg.exp))
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrp : 0 < r := Set.mem_Ioi.mp hr
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, abs_of_pos (by linarith),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hmul : ENNReal.ofReal 2 * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3 * Real.exp (-(a * r ^ 2))) =
      ENNReal.ofReal (a ^ 2)⁻¹ := by rw [← h2]; exact h1
  have := congrArg (ENNReal.ofReal (2⁻¹ : ℝ) * ·) hmul
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)] at this
  simpa [mul_inv_rev, mul_comm] using this

/-- Stereographic coordinates `(z, θ) ↦ ‖(1, z)‖⁻¹ !![e^{iθ}, -z̄ e^{-iθ}; z e^{iθ}, e^{-iθ}]` on `SU(2)`. -/
private def bkStereoSU2 (z : ℂ) (θ : ℝ) : bkRayleighCompactSubgroup :=
  bkNormToSU2 (Complex.exp ((θ : ℂ) * Complex.I), z * Complex.exp ((θ : ℂ) * Complex.I))

private theorem bkStereoSU2_continuous : Continuous (Function.uncurry bkStereoSU2) :=
  bkNormToSU2_continuousOn.comp_continuous
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).prodMk
      (continuous_fst.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))))
    fun _ h0 => Complex.exp_ne_zero _ (congrArg Prod.fst h0)

private def bkStereoMeas : Measure (ℂ × ℝ) :=
  (volume.withDensity (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2))).prod
    (ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioo (-Real.pi) Real.pi))

private theorem bkStereoSU2_map_apply
    {s : Set bkRayleighCompactSubgroup} (hs : MeasurableSet s)
    (hind_m : Measurable (fun p : ℂ × ℝ => s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 p.1 p.2))) :
    Measure.map (Function.uncurry bkStereoSU2) bkStereoMeas s =
      ∫⁻ w : ℂ, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹ * (2 * (1 + ‖w‖ ^ 2) ^ 2)⁻¹) *
          s.indicator 1 (bkStereoSU2 w θ) := by
  have hmS : Measurable (Function.uncurry bkStereoSU2) := bkStereoSU2_continuous.measurable
  have hR_ind : (∫⁻ p : ℂ × ℝ, ((Function.uncurry bkStereoSU2) ⁻¹' s).indicator (1 : ℂ × ℝ → ℝ≥0∞) p ∂bkStereoMeas) =
      ∫⁻ p : ℂ × ℝ, s.indicator 1 (bkStereoSU2 p.1 p.2) ∂bkStereoMeas :=
    lintegral_congr fun p => by by_cases hm : bkStereoSU2 p.1 p.2 ∈ s <;> simp [Function.uncurry, hm]
  rw [Measure.map_apply hmS hs, ← lintegral_indicator_one (hmS hs), hR_ind, bkStereoMeas,
    lintegral_prod _ hind_m.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (show Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2)) by fun_prop)
      (Measurable.lintegral_prod_right' hind_m)]
  refine lintegral_congr fun w => ?_
  simp only [Pi.mul_apply]
  have hm : Measurable (fun θ : ℝ => s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 w θ)) := by
    simpa only [Function.comp_def, id_eq] using
      hind_m.comp (show Measurable (fun θ : ℝ => (w, θ)) from measurable_const.prodMk measurable_id)
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero]

private theorem bkStereoSU2_polar
    {s : Set bkRayleighCompactSubgroup} (hs : MeasurableSet s)
    (hind_m : Measurable (fun p : ℂ × ℝ => s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 p.1 p.2)))
    (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r • ∫⁻ z₂ : ℂ,
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖Complex.polarCoord.symm (r, θ)‖ ^ 2)) *
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z₂‖ ^ 2)) *
        s.indicator 1 (bkNormToSU2 (Complex.polarCoord.symm (r, θ), z₂))) =
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ w : ℂ,
        ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) * ENNReal.ofReal (r ^ 3 * Real.exp (-((1 + ‖w‖ ^ 2) * r ^ 2))) *
          s.indicator 1 (bkStereoSU2 w θ) := by
  have hd_m : Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_norm.pow_const 2).neg.exp))
  have hrp : 0 < r := Set.mem_Ioi.mp hr
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  set z₁ := Complex.polarCoord.symm (r, θ)
  have hz₁_eq : z₁ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [z₁, Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hz₁_n : ‖z₁‖ = r := by rw [Complex.norm_polarCoord_symm, abs_of_pos hrp]
  have hz₁_ne : z₁ ≠ 0 := by rw [← norm_ne_zero_iff, hz₁_n]; exact hrp.ne'
  have hsub : (∫⁻ z₂ : ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z₁‖ ^ 2)) *
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z₂‖ ^ 2)) * s.indicator 1 (bkNormToSU2 (z₁, z₂))) =
      ENNReal.ofReal (r ^ 2) * ∫⁻ w : ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-r ^ 2)) *
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(r ^ 2 * ‖w‖ ^ 2))) * s.indicator 1 (bkStereoSU2 w θ) := by
    have hm_in : Measurable (fun z₂ : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z₁‖ ^ 2)) *
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z₂‖ ^ 2)) * s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkNormToSU2 (z₁, z₂))) :=
      (measurable_const.mul hd_m).mul ((measurable_const.indicator hs).comp (bkNormToSU2_measurable.comp (measurable_const.prodMk measurable_id)))
    have hmap := lintegral_map (μ := volume) hm_in (measurable_const_mul z₁)
    rw [bkComplex_mul_vol_eq hz₁_ne, hz₁_n, lintegral_smul_measure, smul_eq_mul] at hmap
    have hmul := congrArg (ENNReal.ofReal (r ^ 2) * ·) hmap.symm
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), mul_inv_cancel₀ (sq_pos_of_pos hrp).ne', ENNReal.ofReal_one, one_mul] at hmul
    simp only [hz₁_n]
    rw [← hmul]; congr 1; refine lintegral_congr fun w => ?_
    have hn2 : bkNormToSU2 (z₁, z₁ * w) = bkStereoSU2 w θ := by
      rw [hz₁_eq, mul_assoc, mul_comm (Complex.exp _) w]
      exact bkNormToSU2_scale_pos hrp (Complex.exp ((θ : ℂ) * Complex.I), w * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_mul, hz₁_n, mul_pow, hn2]
  have hm_w : Measurable (fun w : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-r ^ 2)) *
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(r ^ 2 * ‖w‖ ^ 2))) * s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 w θ)) := by
    apply Measurable.mul
    · fun_prop
    · simpa only [Function.comp_def, id_eq] using
        hind_m.comp (show Measurable (fun w : ℂ => (w, θ)) from measurable_id.prodMk measurable_const)
  rw [smul_eq_mul, hsub, ← mul_assoc, ← lintegral_const_mul _ hm_w]
  refine lintegral_congr fun w => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hrp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hexp : Real.exp (-r ^ 2) * Real.exp (-(r ^ 2 * ‖w‖ ^ 2)) =
      Real.exp (-((1 + ‖w‖ ^ 2) * r ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [← hexp]; ring

private theorem bkStereoSU2_map_eq :
    Measure.map (Function.uncurry bkStereoSU2) bkStereoMeas = bkCHHKHaar := by
  have hmS : Measurable (Function.uncurry bkStereoSU2) := bkStereoSU2_continuous.measurable
  refine Measure.ext fun s hs => ?_
  have hind_m : Measurable (fun p : ℂ × ℝ => s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 p.1 p.2)) :=
    (measurable_const.indicator hs).comp hmS
  have hR := bkStereoSU2_map_apply hs hind_m
  rw [hR, ← bkNormToSU2_map_gauss2]
  symm
  rw [Measure.map_apply bkNormToSU2_measurable hs, bkGauss2_eq_withDensity,
    withDensity_apply _ (bkNormToSU2_measurable hs), ← lintegral_indicator (bkNormToSU2_measurable hs),
    Measure.volume_eq_prod]
  have hd_m : Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_norm.pow_const 2).neg.exp))
  have hprod_m : Measurable (fun z : ℂ × ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.1‖ ^ 2)) *
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.2‖ ^ 2)) * s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkNormToSU2 z)) :=
    ((hd_m.comp measurable_fst).mul (hd_m.comp measurable_snd)).mul ((measurable_const.indicator hs).comp bkNormToSU2_measurable)
  have hL_ind : (∫⁻ z : ℂ × ℂ, (bkNormToSU2 ⁻¹' s).indicator
        (fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.1‖ ^ 2)) * ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.2‖ ^ 2))) z ∂volume.prod volume) =
      ∫⁻ z : ℂ × ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.1‖ ^ 2)) * ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z.2‖ ^ 2)) *
        s.indicator 1 (bkNormToSU2 z) ∂volume.prod volume :=
    lintegral_congr fun z => by by_cases hm : bkNormToSU2 z ∈ s <;> simp [hm]
  have hpc_m : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
      funext fun p => by simp [Complex.polarCoord_symm_apply]
    rw [this]; fun_prop
  rw [hL_ind, lintegral_prod _ hprod_m.aemeasurable, ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let J := fun p : ℝ × ℝ => ENNReal.ofReal p.1 • ∫⁻ y : ℂ,
    ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2)) *
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖y‖ ^ 2)) *
        s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkNormToSU2 (Complex.polarCoord.symm p, y))
  have hJ : Measurable J :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hprod_m.comp (hpc_m.prodMap measurable_id)).lintegral_prod_right')
  change (∫⁻ p, J p ∂(volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) = _
  rw [lintegral_prod J hJ.aemeasurable]
  dsimp only [J]
  rw [setLIntegral_congr_fun measurableSet_Ioi (bkStereoSU2_polar hs hind_m)]
  have hm3 : Measurable (fun q : (ℝ × ℝ) × ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) *
      ENNReal.ofReal (q.1.1 ^ 3 * Real.exp (-((1 + ‖q.2‖ ^ 2) * q.1.1 ^ 2))) * s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 q.2 q.1.2)) := by
    apply Measurable.mul
    · fun_prop
    · have h : Measurable (fun q : (ℝ × ℝ) × ℂ => (q.2, q.1.2)) :=
        measurable_snd.prodMk (measurable_snd.comp measurable_fst)
      simpa only [Function.comp_def] using hind_m.comp h
  let μθ : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  let μr : Measure ℝ := volume.restrict (Ioi 0)
  let H := fun p : (ℝ × ℝ) × ℂ => ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) *
    ENNReal.ofReal (p.1.1 ^ 3 * Real.exp (-((1 + ‖p.2‖ ^ 2) * p.1.1 ^ 2))) *
      s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 p.2 p.1.2)
  have hswap1 : Measurable (fun p : ℝ × ℝ => ∫⁻ w : ℂ, H (p, w)) := hm3.lintegral_prod_right' (ν := volume)
  change (∫⁻ r, ∫⁻ θ, ∫⁻ w : ℂ, H ((r, θ), w) ∂volume ∂μθ ∂μr) = _
  rw [lintegral_lintegral_swap (μ := μr) (ν := μθ)
    (f := fun r θ => ∫⁻ w : ℂ, H ((r, θ), w)) hswap1.aemeasurable]
  have hswap2 (θ : ℝ) : (∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ w : ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹) *
        ENNReal.ofReal (r ^ 3 * Real.exp (-((1 + ‖w‖ ^ 2) * r ^ 2))) * s.indicator 1 (bkStereoSU2 w θ)) =
      ∫⁻ w : ℂ, ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹ * (2 * (1 + ‖w‖ ^ 2) ^ 2)⁻¹) * s.indicator 1 (bkStereoSU2 w θ) := by
    have hmeas : Measurable (fun p : ℝ × ℂ => H ((p.1, θ), p.2)) :=
      hm3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    change (∫⁻ r, ∫⁻ w, H ((r, θ), w) ∂volume ∂μr) = _
    rw [lintegral_lintegral_swap (μ := μr) (ν := (volume : Measure ℂ))
      (f := fun r w => H ((r, θ), w)) hmeas.aemeasurable]
    refine lintegral_congr fun w => ?_
    have hm_r : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3 * Real.exp (-((1 + ‖w‖ ^ 2) * r ^ 2)))) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 3).mul ((measurable_const.mul (measurable_id.pow_const 2)).neg.exp))
    let C := ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹)
    let D := s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 w θ)
    let R := fun r : ℝ => ENNReal.ofReal (r ^ 3 * Real.exp (-((1 + ‖w‖ ^ 2) * r ^ 2)))
    change (∫⁻ r, C * R r * D ∂μr) = _
    have hCR : Measurable (fun r => C * R r) := measurable_const.mul hm_r
    rw [lintegral_mul_const _ hCR, lintegral_const_mul _ (show Measurable R from hm_r)]
    change C * (∫⁻ r in Ioi (0 : ℝ), R r) * D = _
    dsimp only [R, C, D]
    rw [lintegral_r3_exp_neg_sq (by positivity : 0 < 1 + ‖w‖ ^ 2), ← ENNReal.ofReal_mul (by positivity)]
  let W := fun (θ : ℝ) (w : ℂ) =>
    ENNReal.ofReal (Real.pi⁻¹ * Real.pi⁻¹ * (2 * (1 + ‖w‖ ^ 2) ^ 2)⁻¹) *
      s.indicator (1 : bkRayleighCompactSubgroup → ℝ≥0∞) (bkStereoSU2 w θ)
  change (∫⁻ θ, ∫⁻ r, ∫⁻ w : ℂ, H ((r, θ), w) ∂volume ∂μr ∂μθ) = ∫⁻ w, ∫⁻ θ, W θ w ∂μθ
  calc
    _ = ∫⁻ θ, ∫⁻ w, W θ w ∂volume ∂μθ := lintegral_congr hswap2
    _ = _ := by
      have hw : Measurable (Function.uncurry W) := by
        unfold Function.uncurry W
        apply Measurable.mul
        · fun_prop
        · simpa only [Function.comp_def, Prod.swap] using hind_m.comp measurable_swap
      have hwa : AEMeasurable (Function.uncurry W) (μθ.prod (volume : Measure ℂ)) := hw.aemeasurable
      apply lintegral_lintegral_swap (f := W)
      exact hwa

/-- Upper triangular `P = AN` matrix `[[a, b], [0, a⁻¹]]` (`a ≠ 0`). -/
def bkUpperP (a : ℝ) (b : ℂ) : BKSpinGroup :=
  if h : a = 0 then 1
  else Matrix.SpecialLinearGroup.mk !![(a : ℂ), b; 0, ((a⁻¹ : ℝ) : ℂ)] (by
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact_mod_cast mul_inv_cancel₀ h)

/-- Iwasawa `A`-component `a(g) = √(|g₀₀|² + |g₁₀|²) > 0` on `SL₂(ℂ)`. -/
def bkIwasawaA (g : BKSpinGroup) : ℝ := Real.sqrt (‖g 0 0‖ ^ 2 + ‖g 1 0‖ ^ 2)

/-- Iwasawa `K`-component `κ(g) ∈ SU(2)` with first column `(g₀₀, g₁₀) / a(g)`. -/
def bkIwasawaK (g : BKSpinGroup) : bkRayleighCompactSubgroup := bkNormToSU2 (g 0 0, g 1 0)

/-- Iwasawa `N`-entry `b(g) = (κ(g)⁻¹ g)₀₁`. -/
def bkIwasawaB (g : BKSpinGroup) : ℂ := ((bkIwasawaK g)⁻¹.val * g) 0 1

theorem bkIwasawaA_pos (g : BKSpinGroup) : 0 < bkIwasawaA g := by
  unfold bkIwasawaA; refine Real.sqrt_pos.mpr ?_; by_contra hle; push Not at hle
  have hdet : (g : BisectorMatrix) 0 0 * (g : BisectorMatrix) 1 1 - (g : BisectorMatrix) 0 1 * (g : BisectorMatrix) 1 0 = 1 := by
    rw [← Matrix.det_fin_two, g.det_coe]
  have h00 : (g : BisectorMatrix) 0 0 = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(g : BisectorMatrix) 0 0‖, sq_nonneg ‖(g : BisectorMatrix) 1 0‖])
  have h10 : (g : BisectorMatrix) 1 0 = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(g : BisectorMatrix) 0 0‖, sq_nonneg ‖(g : BisectorMatrix) 1 0‖])
  rw [h00, h10] at hdet; norm_num at hdet

theorem bkIwasawa_decomp (g : BKSpinGroup) :
    g = (bkIwasawaK g).val * bkUpperP (bkIwasawaA g) (bkIwasawaB g) := by
  have ha : bkIwasawaA g ≠ 0 := (bkIwasawaA_pos g).ne'
  have hinv : ((bkIwasawaK g)⁻¹.val * g) = bkUpperP (bkIwasawaA g) (bkIwasawaB g) := by
    have hk_adj : (((bkIwasawaK g)⁻¹.val : BKSpinGroup) : BisectorMatrix) = ((bkIwasawaK g).val : BisectorMatrix)ᴴ :=
      (bk_rayleigh_adjoint_eq_inv (bkIwasawaK g).val (bkIwasawaK g).property).symm
    have hsm (w : ℂ) : (starRingEnd ℂ) w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hasq : ((bkIwasawaA g : ℝ) : ℂ) ^ 2 = ((‖g 0 0‖ ^ 2 + ‖g 1 0‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ‖g 0 0‖ ^ 2 + ‖g 1 0‖ ^ 2)
    have h00 : ((bkIwasawaK g)⁻¹.val * g) 0 0 = (bkIwasawaA g : ℂ) := by
      change ((((bkIwasawaK g)⁻¹.val : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix)) 0 0 = _
      rw [hk_adj]; unfold bkIwasawaK bkNormToSU2
      simp only [show Real.sqrt (‖g 0 0‖ ^ 2 + ‖g 1 0‖ ^ 2) = bkIwasawaA g from rfl, ha, ↓reduceDIte,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hsm, hsm,
        ← Complex.ofReal_add, ← hasq, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha)]
    have h10 : ((bkIwasawaK g)⁻¹.val * g) 1 0 = 0 := by
      change ((((bkIwasawaK g)⁻¹.val : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix)) 1 0 = _
      rw [hk_adj]; unfold bkIwasawaK bkNormToSU2
      simp only [show Real.sqrt (‖g 0 0‖ ^ 2 + ‖g 1 0‖ ^ 2) = bkIwasawaA g from rfl, ha, ↓reduceDIte,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mk,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]; ring
    have h11 : ((bkIwasawaK g)⁻¹.val * g) 1 1 = ((bkIwasawaA g)⁻¹ : ℝ) := by
      have hd := ((bkIwasawaK g)⁻¹.val * g).det_coe
      rw [Matrix.det_fin_two, h00, h10, mul_zero, sub_zero] at hd
      rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_right hd
    ext i j; unfold bkUpperP; simp only [ha, ↓reduceDIte]
    fin_cases i <;> fin_cases j <;> dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h00
    · rfl
    · exact h10
    · exact h11
  rw [← hinv, Subgroup.coe_inv, mul_inv_cancel_left]

theorem bkIwasawaA_continuous : Continuous bkIwasawaA := by
  have hcoe : Continuous (fun g : BKSpinGroup => (g : BisectorMatrix)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous
  unfold bkIwasawaA
  exact (((((continuous_apply 0).comp ((continuous_apply 0).comp hcoe)).norm).pow 2).add
    ((((continuous_apply 0).comp ((continuous_apply 1).comp hcoe)).norm).pow 2)).sqrt

theorem bkIwasawaK_continuous : Continuous bkIwasawaK := by
  have hcoe : Continuous (fun g : BKSpinGroup => (g : BisectorMatrix)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous
  exact bkNormToSU2_continuousOn.comp_continuous
    (((continuous_apply 0).comp ((continuous_apply 0).comp hcoe)).prodMk
      ((continuous_apply 0).comp ((continuous_apply 1).comp hcoe))) fun g h0 => by
    have hpos := bkIwasawaA_pos g; rcases Prod.mk.inj h0 with ⟨h00, h10⟩; simp [bkIwasawaA, h00, h10] at hpos

private theorem bkIwasawaB_continuous : Continuous bkIwasawaB :=
  (continuous_apply 1).comp ((continuous_apply 0).comp
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
      ((continuous_subtype_val.comp (continuous_inv.comp bkIwasawaK_continuous)).mul continuous_id)))

private theorem bkIwasawa_mul_upperP (k : bkRayleighCompactSubgroup) {a : ℝ} (ha : 0 < a) (b : ℂ) :
    bkIwasawaK (k.val * bkUpperP a b) = k ∧ bkIwasawaA (k.val * bkUpperP a b) = a := by
  have hcol0 : (k.val * bkUpperP a b) 0 0 = k.val 0 0 * (a : ℂ) := by
    unfold bkUpperP; simp [ha.ne', Matrix.mul_apply, Fin.sum_univ_two]
  have hcol1 : (k.val * bkUpperP a b) 1 0 = k.val 1 0 * (a : ℂ) := by
    unfold bkUpperP; simp [ha.ne', Matrix.mul_apply, Fin.sum_univ_two]
  have hk1 : ‖k.val 0 0‖ ^ 2 + ‖k.val 1 0‖ ^ 2 = 1 := by
    have h00 := congrArg Complex.re (congrFun (congrFun k.property 0) 0)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      Complex.add_re, Complex.one_re] at h00
    have hsm (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsm, hsm] at h00; exact h00
  have ha_eq : bkIwasawaA (k.val * bkUpperP a b) = a := by
    unfold bkIwasawaA; rw [hcol0, hcol1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      show (‖k.val 0 0‖ * a) ^ 2 + (‖k.val 1 0‖ * a) ^ 2 = (‖k.val 0 0‖ ^ 2 + ‖k.val 1 0‖ ^ 2) * a ^ 2 by ring,
      hk1, one_mul, Real.sqrt_sq ha.le]
  have hcols :
      ((k.val * bkUpperP a b) 0 0, (k.val * bkUpperP a b) 1 0) =
        ((a : ℂ) * k.val 0 0, (a : ℂ) * k.val 1 0) :=
    Prod.ext (hcol0.trans (mul_comm _ _)) (hcol1.trans (mul_comm _ _))
  have hk : bkNormToSU2 (k.val 0 0, k.val 1 0) = k := by
    refine bkSU2_eq_of_col0 ?_ ?_ <;> unfold bkNormToSU2 <;>
      simp [hk1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ha_eq⟩
  change bkNormToSU2 ((k.val * bkUpperP a b) 0 0, (k.val * bkUpperP a b) 1 0) = k
  rw [hcols, bkNormToSU2_scale_pos ha (k.val 0 0, k.val 1 0), hk]

private theorem bkUpperP_mul_raw {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℂ) :
    bkUpperP a₁ b₁ * bkUpperP a₂ b₂ = bkUpperP (a₁ * a₂) ((a₁ : ℂ) * b₂ + b₁ * ((a₂⁻¹ : ℝ) : ℂ)) := by
  ext i j; unfold bkUpperP; simp only [ha₁.ne', ha₂.ne', (mul_pos ha₁ ha₂).ne', ↓reduceDIte]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_rev, mul_comm]

theorem bkIwasawa_cocycle (g₁ g₂ : BKSpinGroup) (k : bkRayleighCompactSubgroup) :
    bkIwasawaK ((g₁ * g₂)⁻¹ * k.val) = bkIwasawaK (g₂⁻¹ * (bkIwasawaK (g₁⁻¹ * k.val)).val) ∧
    bkIwasawaA ((g₁ * g₂)⁻¹ * k.val) =
      bkIwasawaA (g₂⁻¹ * (bkIwasawaK (g₁⁻¹ * k.val)).val) * bkIwasawaA (g₁⁻¹ * k.val) := by
  let k₁ := bkIwasawaK (g₁⁻¹ * k.val); let a₁ := bkIwasawaA (g₁⁻¹ * k.val); let b₁ := bkIwasawaB (g₁⁻¹ * k.val)
  let k₂ := bkIwasawaK (g₂⁻¹ * k₁.val); let a₂ := bkIwasawaA (g₂⁻¹ * k₁.val); let b₂ := bkIwasawaB (g₂⁻¹ * k₁.val)
  have hprod : (g₁ * g₂)⁻¹ * k.val = k₂.val * bkUpperP (a₂ * a₁) ((a₂ : ℂ) * b₁ + b₂ * ((a₁⁻¹ : ℝ) : ℂ)) := by
    calc (g₁ * g₂)⁻¹ * k.val = g₂⁻¹ * (g₁⁻¹ * k.val) := by rw [mul_inv_rev, mul_assoc]
      _ = (g₂⁻¹ * k₁.val) * bkUpperP a₁ b₁ := by rw [bkIwasawa_decomp (g₁⁻¹ * k.val), mul_assoc]
      _ = k₂.val * (bkUpperP a₂ b₂ * bkUpperP a₁ b₁) := by rw [bkIwasawa_decomp (g₂⁻¹ * k₁.val), mul_assoc]
      _ = _ := by rw [bkUpperP_mul_raw (bkIwasawaA_pos _) (bkIwasawaA_pos _)]
  rw [hprod]; exact bkIwasawa_mul_upperP k₂ (mul_pos (bkIwasawaA_pos _) (bkIwasawaA_pos _)) _

private theorem bkCartanA_inv_eq (t : ℝ) : (bkCartanA t)⁻¹ = bkCartanA (-t) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bkCartanA, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add] <;>
    ring_nf

private theorem bkIwasawa_cartanA_stereo (t : ℝ) (z : ℂ) (θ : ℝ) :
    bkIwasawaK ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) = bkStereoSU2 ((Real.exp t : ℝ) • z) θ ∧
    bkIwasawaA ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) ^ 2 =
      Real.exp (-t) * ((1 + Real.exp (2 * t) * ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) := by
  set u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hr : Real.sqrt (‖u‖ ^ 2 + ‖z * u‖ ^ 2) = Real.sqrt (1 + ‖z‖ ^ 2) := by rw [norm_mul, hu, mul_one, one_pow]
  have hrpos : 0 < Real.sqrt (1 + ‖z‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hu0 : (bkStereoSU2 z θ).val 0 0 = u / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ) := by
    change (bkNormToSU2 (u, z * u)).val 0 0 = _
    unfold bkNormToSU2
    simp only [hr, hrpos.ne', ↓reduceDIte, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero]
  have hu1 : (bkStereoSU2 z θ).val 1 0 = z * u / (Real.sqrt (1 + ‖z‖ ^ 2) : ℂ) := by
    change (bkNormToSU2 (u, z * u)).val 1 0 = _
    unfold bkNormToSU2
    simp only [hr, hrpos.ne', ↓reduceDIte, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcol0 : ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) 0 0 =
      ((Real.exp (-(t / 2)) / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * u := by
    rw [bkCartanA_inv_eq]
    simp only [bkCartanA, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), zero_mul, add_zero,
      Complex.ofReal_div, neg_div, hu0]; ring
  have hcol1 : ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) 1 0 =
      ((Real.exp (-(t / 2)) / Real.sqrt (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * (((Real.exp t : ℝ) • z) * u) := by
    rw [bkCartanA_inv_eq]
    simp only [bkCartanA, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_mul, zero_add,
      Complex.ofReal_div, Complex.real_smul, neg_div, neg_neg, hu1]
    have he : ((Real.exp (-(t / 2)) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = ((Real.exp (t / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [← he]; ring
  refine ⟨?_, ?_⟩
  · change bkNormToSU2 (_, _) = bkStereoSU2 _ θ
    rw [hcol0, hcol1]
    exact bkNormToSU2_scale_pos (div_pos (Real.exp_pos _) hrpos) (u, ((Real.exp t : ℝ) • z) * u)
  · unfold bkIwasawaA; rw [Real.sq_sqrt (by positivity), hcol0, hcol1]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hrpos.le),
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, hu, mul_one, div_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2), ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * -(t / 2) = -t by push_cast; ring, show (2 : ℕ) * t = 2 * t by push_cast; ring]; ring

private theorem bkIwasawa_cartanA_map_eq (t : ℝ) :
    Measure.map (fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val))
      (bkCHHKHaar.withDensity (fun k => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-4 : ℝ)))) = bkCHHKHaar := by
  have hκ_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  have hmS : Measurable (Function.uncurry bkStereoSU2) := bkStereoSU2_continuous.measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hκ_m hs, withDensity_apply _ (hκ_m hs), ← lintegral_indicator (hκ_m hs),
    ← bkStereoSU2_map_eq, lintegral_map (hA_m.indicator (hκ_m hs)) hmS,
    Measure.map_apply hmS hs, ← lintegral_indicator_one (hmS hs), bkStereoMeas,
    lintegral_prod (fun p => (((fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) ⁻¹' s).indicator
      (fun k => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-4 : ℝ)))) (Function.uncurry bkStereoSU2 p))
      ((hA_m.indicator (hκ_m hs)).comp hmS).aemeasurable,
    lintegral_prod ((Function.uncurry bkStereoSU2 ⁻¹' s).indicator (1 : ℂ × ℝ → ℝ≥0∞))
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hmS hs)).aemeasurable]
  have hd_m : Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.add (measurable_norm.pow_const 2)).pow_const 2))
  have hL_m : Measurable (fun p : ℂ × ℝ => ((fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) ⁻¹' s).indicator
      (fun k => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-4 : ℝ))) (Function.uncurry bkStereoSU2 p)) :=
    (hA_m.indicator (hκ_m hs)).comp hmS
  let μθ : Measure ℝ := ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Ioo (-Real.pi) Real.pi)
  have hR_m : Measurable ((Function.uncurry bkStereoSU2 ⁻¹' s).indicator (1 : ℂ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hmS hs)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd_m (hL_m.lintegral_prod_right' (ν := μθ)),
    lintegral_withDensity_eq_lintegral_mul _ hd_m (hR_m.lintegral_prod_right' (ν := μθ))]
  have hS : Measure.map (fun z : ℂ => (Real.exp t : ℝ) • z) (volume : Measure ℂ) = ENNReal.ofReal (Real.exp (2 * t))⁻¹ • volume := by
    rw [Measure.map_addHaar_smul volume (Real.exp_pos t).ne', Complex.finrank_real_complex, ← Real.exp_nat_mul,
      show (2 : ℕ) * t = 2 * t by push_cast; ring, abs_of_pos (inv_pos.mpr (Real.exp_pos _))]
  have hmap := lintegral_map (μ := volume) (hd_m.mul (hR_m.lintegral_prod_right' (ν := μθ)))
    (measurable_const_smul (Real.exp t))
  rw [hS, lintegral_smul_measure, smul_eq_mul] at hmap
  have hmul := congrArg (ENNReal.ofReal (Real.exp (2 * t)) * ·) hmap.symm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_inv_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, one_mul] at hmul
  let G := fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2) *
    ∫⁻ θ, ((Function.uncurry bkStereoSU2 ⁻¹' s).indicator 1) (z, θ) ∂μθ
  have hG_meas : Measurable G := hd_m.mul (hR_m.lintegral_prod_right' (ν := μθ))
  have hG_sc : Measurable (fun z : ℂ => G (Real.exp t • z)) := hG_meas.comp (measurable_const_smul (Real.exp t))
  change ENNReal.ofReal (Real.exp (2 * t)) * (∫⁻ z : ℂ, G (Real.exp t • z)) = ∫⁻ z, G z at hmul
  rw [← lintegral_const_mul _ hG_sc] at hmul
  change _ = ∫⁻ z, G z
  rw [← hmul]; refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, G]
  have hA4 (θ : ℝ) : ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2) *
      ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) ^ (-4 : ℝ)) =
      ENNReal.ofReal (Real.exp (2 * t)) * ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖(Real.exp t : ℝ) • z‖ ^ 2) ^ 2) := by
    have hsq := (bkIwasawa_cartanA_stereo t z θ).2
    have h4 : bkIwasawaA ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) ^ (-4 : ℝ) =
        Real.exp (2 * t) * ((1 + ‖z‖ ^ 2) ^ 2 / (1 + Real.exp (2 * t) * ‖z‖ ^ 2) ^ 2) := by
      rw [show (-4 : ℝ) = ((2 : ℕ) : ℝ) * (-2 : ℝ) by norm_num, Real.rpow_mul (bkIwasawaA_pos _).le,
        Real.rpow_natCast, hsq, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow, div_pow, mul_inv, inv_div, ← Real.exp_nat_mul, ← Real.exp_neg,
        show -((2 : ℕ) * -t) = 2 * t by push_cast; ring]
      norm_num
    rw [h4, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * t = 2 * t by push_cast; ring]
    field_simp [(by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne']
  let Lθ := fun θ : ℝ => ((fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) ⁻¹' s).indicator
    (fun k => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-4 : ℝ))) (Function.uncurry bkStereoSU2 (z, θ))
  let Rθ := fun θ : ℝ => (Function.uncurry bkStereoSU2 ⁻¹' s).indicator (1 : ℂ × ℝ → ℝ≥0∞) (Real.exp t • z, θ)
  have hLθ : Measurable Lθ := hL_m.comp (measurable_const.prodMk measurable_id)
  have hRθ : Measurable Rθ := hR_m.comp (measurable_const.prodMk measurable_id)
  change ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2) * (∫⁻ θ, Lθ θ ∂μθ) =
    ENNReal.ofReal (Real.exp (2 * t)) * (ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖Real.exp t • z‖ ^ 2) ^ 2) *
      ∫⁻ θ, Rθ θ ∂μθ)
  rw [← lintegral_const_mul _ hLθ, ← mul_assoc, ← lintegral_const_mul _ hRθ]
  dsimp only [Lθ, Rθ]
  refine lintegral_congr fun θ => ?_
  have hκ := (bkIwasawa_cartanA_stereo t z θ).1
  by_cases hm : bkStereoSU2 ((Real.exp t : ℝ) • z) θ ∈ s
  · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem (show bkStereoSU2 z θ ∈ (fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) ⁻¹' s by
      simpa [hκ] using hm), Set.indicator_of_mem (show ((Real.exp t : ℝ) • z, θ) ∈ Function.uncurry bkStereoSU2 ⁻¹' s from hm),
      Pi.one_apply, mul_one, hA4 θ]
  · have hmL : bkStereoSU2 z θ ∉ (fun k : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * k.val)) ⁻¹' s := by
      change bkIwasawaK ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) ∉ s
      rwa [hκ]
    have hmR : (Real.exp t • z, θ) ∉ Function.uncurry bkStereoSU2 ⁻¹' s := hm
    simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem hmL, Set.indicator_of_notMem hmR, mul_zero]

/-- Exact Jacobian pushforward for ALL `g ∈ SL₂(ℂ)`:
`Measure.map (k ↦ κ(g⁻¹ k)) (μ_K with density a(g⁻¹ k)⁻⁴) = μ_K`. -/
theorem bkIwasawa_map_eq (g : BKSpinGroup) :
    Measure.map (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val))
      (bkCHHKHaar.withDensity (fun k => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ)))) = bkCHHKHaar := by
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g; set t := bkCartanT g
  have hk_mul (u : bkRayleighCompactSubgroup) (x : BKSpinGroup) :
      bkIwasawaK (u.val * x) = u * bkIwasawaK x ∧ bkIwasawaA (u.val * x) = bkIwasawaA x := by
    have h := bkIwasawa_mul_upperP (u * bkIwasawaK x) (bkIwasawaA_pos x) (bkIwasawaB x)
    rwa [Subgroup.coe_mul, mul_assoc, ← bkIwasawa_decomp x] at h
  have hginv (k : bkRayleighCompactSubgroup) : g⁻¹ * k.val = k₂⁻¹.val * ((bkCartanA t)⁻¹ * (k₁⁻¹ * k).val) := by
    rw [hg, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc]; rfl
  have hfun : (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)) =
      (fun u => k₂⁻¹ * u) ∘ (fun u : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * u.val)) ∘ (fun k => k₁⁻¹ * k) :=
    funext fun k => by simp only [Function.comp_apply, hginv k, (hk_mul k₂⁻¹ _).1]
  have hA : (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ))) =
      (fun u : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) ∘ (fun k => k₁⁻¹ * k) :=
    funext fun k => by simp only [Function.comp_apply, hginv k, (hk_mul k₂⁻¹ _).2]
  have h1 : Measurable (fun u : bkRayleighCompactSubgroup => k₂⁻¹ * u) := (continuous_const_mul _).measurable
  have h2 : Measurable (fun u : bkRayleighCompactSubgroup => bkIwasawaK ((bkCartanA t)⁻¹ * u.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have h3 : Measurable (fun k : bkRayleighCompactSubgroup => k₁⁻¹ * k) := (continuous_const_mul _).measurable
  have hA_m : Measurable (fun u : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  rw [hfun, hA, ← Measure.map_map h1 (h2.comp h3), ← Measure.map_map h2 h3]
  have hpush : Measure.map (fun k : bkRayleighCompactSubgroup => k₁⁻¹ * k)
      (bkCHHKHaar.withDensity ((fun u => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) ∘ (fun k => k₁⁻¹ * k))) =
      bkCHHKHaar.withDensity (fun u => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply h3 hs, withDensity_apply _ (h3 hs), withDensity_apply _ hs, ← lintegral_indicator (h3 hs), ← lintegral_indicator hs]
    have hind : (fun k => ((fun k => k₁⁻¹ * k) ⁻¹' s).indicator
        ((fun u => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) ∘ (fun k => k₁⁻¹ * k)) k) =
        fun k => s.indicator (fun u => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * u.val) ^ (-4 : ℝ))) (k₁⁻¹ * k) :=
      funext fun k => by by_cases hm : k₁⁻¹ * k ∈ s <;> simp [hm]
    rw [hind, ← lintegral_map (hA_m.indicator hs) h3, map_mul_left_eq_self bkCHHKHaar]
  rw [hpush, bkIwasawa_cartanA_map_eq, map_mul_left_eq_self bkCHHKHaar]

/-- Exact Harish-Chandra `Ξ`-integral on `SU(2)`:
`∫_K a(g⁻¹ k)⁻² dμ_K(k) = bkHarishChandraXi g` for every `g ∈ SL₂(ℂ)`. -/
theorem bkIwasawa_xi_integral (g : BKSpinGroup) :
    (∫ k : bkRayleighCompactSubgroup, bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) ∂bkCHHKHaar) = bkHarishChandraXi g := by
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g; set t := bkCartanT g; have ht : 0 ≤ t := bkCartanT_nonneg g
  have hA_inv (k : bkRayleighCompactSubgroup) : bkIwasawaA (g⁻¹ * k.val) = bkIwasawaA ((bkCartanA t)⁻¹ * (k₁⁻¹ * k).val) := by
    have hk_mul (u : bkRayleighCompactSubgroup) (x : BKSpinGroup) : bkIwasawaA (u.val * x) = bkIwasawaA x := by
      have h := (bkIwasawa_mul_upperP (u * bkIwasawaK x) (bkIwasawaA_pos x) (bkIwasawaB x)).2
      rwa [Subgroup.coe_mul, mul_assoc, ← bkIwasawa_decomp x] at h
    have hginv : g⁻¹ * k.val = k₂⁻¹.val * ((bkCartanA t)⁻¹ * (k₁⁻¹ * k).val) := by
      rw [hg, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc]; rfl
    rw [hginv]; exact hk_mul k₂⁻¹ _
  simp_rw [hA_inv]
  rw [MeasureTheory.integral_mul_left_eq_self (μ := bkCHHKHaar) (fun k : bkRayleighCompactSubgroup => bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-2 : ℝ)) k₁⁻¹,
    show bkHarishChandraXi g = bkHarishChandraXi (bkCartanA t) by unfold bkHarishChandraXi; rw [bkCartanT_bkCartanA ht],
    ← ps_xi_integral t ht]
  have hint_k : Integrable (fun k : bkRayleighCompactSubgroup => bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-2 : ℝ)) bkCHHKHaar :=
    ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).rpow_const
      fun _ => Or.inl (bkIwasawaA_pos _).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_z : Integrable (fun z : ℂ => Real.exp t * ((1 / Real.pi) / ((1 + Real.exp (2 * t) * ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2)))) volume := by
    have hpos : 0 < bkHarishChandraXi (bkCartanA t) := bkHarishChandraXi_pos _
    have hval : (∫ z : ℂ, (bkHarishChandraXi (bkCartanA t))⁻¹ * (Real.exp t * ((1 / Real.pi) / ((1 + Real.exp (2 * t) * ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2))))) = 1 := by
      rw [integral_const_mul, integral_const_mul, ps_xi_integral t ht, inv_mul_cancel₀ hpos.ne']
    exact ((integrable_of_integral_eq_one hval).const_mul (bkHarishChandraXi (bkCartanA t))).congr
      (Filter.Eventually.of_forall fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])
  have htoR : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ENNReal.ofReal a = ENNReal.ofReal b → a = b :=
    fun a b ha hb h => by simpa [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using congrArg ENNReal.toReal h
  refine htoR _ _ (integral_nonneg fun _ => Real.rpow_nonneg (bkIwasawaA_pos _).le _)
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => by positivity)) ?_
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA ((bkCartanA t)⁻¹ * k.val) ^ (-2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  have hd_m : Measurable (fun z : ℂ => ENNReal.ofReal (Real.pi⁻¹ / (1 + ‖z‖ ^ 2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div ((measurable_const.add (measurable_norm.pow_const 2)).pow_const 2))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal hint_k (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (bkIwasawaA_pos _).le _),
    ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall fun _ => by positivity),
    ← bkStereoSU2_map_eq, lintegral_map hA_m bkStereoSU2_continuous.measurable, bkStereoMeas]; erw [lintegral_prod _ (hA_m.comp bkStereoSU2_continuous.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hd_m (Measurable.lintegral_prod_right' (hA_m.comp bkStereoSU2_continuous.measurable))]
  refine lintegral_congr fun z => ?_
  have hpt (θ : ℝ) : bkIwasawaA ((bkCartanA t)⁻¹ * (bkStereoSU2 z θ).val) ^ (-2 : ℝ) =
      Real.exp t * ((1 + ‖z‖ ^ 2) / (1 + Real.exp (2 * t) * ‖z‖ ^ 2)) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (bkIwasawaA_pos _).le, Real.rpow_natCast,
      (bkIwasawa_cartanA_stereo t z θ).2, mul_inv, ← Real.exp_neg, neg_neg, inv_div]
  simp only [Pi.mul_apply, Function.comp_apply, Function.uncurry_apply_pair, hpt]
  rw [lintegral_const, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    show (2 * Real.pi)⁻¹ * (Real.pi + Real.pi) = 1 by field_simp [Real.pi_ne_zero]; ring,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_ne_zero, (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne']

/-- Pointwise principal-series multiplier `a(g⁻¹ k)^{-2 + i ν}`. -/
def bkPSMult (ν : ℝ) (g : BKSpinGroup) (k : bkRayleighCompactSubgroup) : ℂ :=
  ((bkIwasawaA (g⁻¹ * k.val) : ℝ) : ℂ) ^ (-(2 : ℂ) + Complex.I * (ν : ℂ))

private theorem bkPSMult_norm (ν : ℝ) (g : BKSpinGroup) (k : bkRayleighCompactSubgroup) :
    ‖bkPSMult ν g k‖ = bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := by
  unfold bkPSMult; rw [Complex.norm_cpow_eq_rpow_re_of_pos (bkIwasawaA_pos _)]; simp

private theorem bkIwasawaK_qmp (g : BKSpinGroup) :
    QuasiMeasurePreserving (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)) bkCHHKHaar bkCHHKHaar := by
  have hκ_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  refine ⟨hκ_m.aemeasurable, ?_⟩
  let ν := bkCHHKHaar.withDensity (fun k => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ)))
  have habs : bkCHHKHaar ≪ ν := by
    intro s hs
    have hts : ν (toMeasurable ν s) = 0 := by rwa [measure_toMeasurable]
    rw [withDensity_apply _ (measurableSet_toMeasurable ν s), lintegral_eq_zero_iff hA_m] at hts
    have h0 := (ae_restrict_iff' (measurableSet_toMeasurable ν s)).mp hts
    have hnull : bkCHHKHaar (toMeasurable ν s) = 0 := by
      have : ∀ᵐ k ∂bkCHHKHaar, k ∉ toMeasurable ν s := by
        filter_upwards [h0] with k hk hks using
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (bkIwasawaA_pos _) _)).ne' (hk hks)
      simpa [ae_iff] using this
    exact measure_mono_null (subset_toMeasurable ν s) hnull
  exact (habs.map hκ_m).trans (by rw [bkIwasawa_map_eq g])

private theorem bkPS_eLpNorm_eq (ν : ℝ) (g : BKSpinGroup) (f : Lp ℂ 2 bkCHHKHaar) :
    eLpNorm (fun k => bkPSMult ν g k * f (bkIwasawaK (g⁻¹ * k.val))) 2 bkCHHKHaar = eLpNorm f 2 bkCHHKHaar := by
  have hκ_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  have hmc : Continuous (fun k : bkRayleighCompactSubgroup => bkPSMult ν g k) :=
    Continuous.cpow (Complex.continuous_ofReal.comp (bkIwasawaA_continuous.comp
      (continuous_const.mul continuous_subtype_val))) continuous_const fun k => Or.inl (by simp [bkIwasawaA_pos])
  have haesm : AEStronglyMeasurable (fun k => bkPSMult ν g k * f (bkIwasawaK (g⁻¹ * k.val))) bkCHHKHaar :=
    hmc.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (bkIwasawaK_qmp g))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top haesm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
  congr 1; simp only [ENNReal.toReal_ofNat]
  have hpt (k : bkRayleighCompactSubgroup) :
      ‖bkPSMult ν g k * f (bkIwasawaK (g⁻¹ * k.val))‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ)) * ‖f (bkIwasawaK (g⁻¹ * k.val))‖ₑ ^ (2 : ℝ) := by
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ofReal_norm, bkPSMult_norm,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (bkIwasawaA_pos _).le _) (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (bkIwasawaA_pos _).le]; norm_num
  simp_rw [hpt]
  let a := fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ))
  let κ := fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)
  let F := fun k : bkRayleighCompactSubgroup => ‖f k‖ₑ ^ (2 : ℝ)
  change (∫⁻ k, (a * (F ∘ κ)) k ∂bkCHHKHaar) = ∫⁻ k, F k ∂bkCHHKHaar
  have hf_meas : AEMeasurable F bkCHHKHaar := (Lp.aestronglyMeasurable f).eNorm.pow_const (2 : ℝ)
  rw [← lintegral_withDensity_eq_lintegral_mul₀ hA_m.aemeasurable
      (hf_meas.comp_quasiMeasurePreserving (bkIwasawaK_qmp g))]
  have hf_map : AEMeasurable F (Measure.map κ (bkCHHKHaar.withDensity a)) := by
    rw [show Measure.map κ (bkCHHKHaar.withDensity a) = bkCHHKHaar from bkIwasawa_map_eq g]
    exact hf_meas
  have hmap := lintegral_map' hf_map (hκ_m.aemeasurable (μ := bkCHHKHaar.withDensity a))
  rw [show Measure.map κ (bkCHHKHaar.withDensity a) = bkCHHKHaar from bkIwasawa_map_eq g] at hmap
  exact hmap.symm

private theorem bkPS_memLp (ν : ℝ) (g : BKSpinGroup) (f : Lp ℂ 2 bkCHHKHaar) :
    MemLp (fun k => bkPSMult ν g k * f (bkIwasawaK (g⁻¹ * k.val))) 2 bkCHHKHaar := by
  rw [memLp_iff, bkPS_eLpNorm_eq]; exact (Lp.memLp f).eLpNorm_lt_top

private def bkPSLinearIso (ν : ℝ) (g : BKSpinGroup) : Lp ℂ 2 bkCHHKHaar →ₗᵢ[ℂ] Lp ℂ 2 bkCHHKHaar where
  toFun f := (bkPS_memLp ν g f).toLp _
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [(bkPS_memLp ν g (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((bkPS_memLp ν g f₁).toLp _) ((bkPS_memLp ν g f₂).toLp _),
      (bkPS_memLp ν g f₁).coeFn_toLp, (bkPS_memLp ν g f₂).coeFn_toLp,
      QuasiMeasurePreserving.ae (bkIwasawaK_qmp g) (Lp.coeFn_add f₁ f₂)] with k h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c f := Lp.ext <| by
    filter_upwards [(bkPS_memLp ν g (c • f)).coeFn_toLp, Lp.coeFn_smul c ((bkPS_memLp ν g f).toLp _),
      (bkPS_memLp ν g f).coeFn_toLp, QuasiMeasurePreserving.ae (bkIwasawaK_qmp g) (Lp.coeFn_smul c f)] with k h1 h2 h3 h4
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢; rw [h1, h2, h3, h4]; ring
  norm_map' f := by
    change ‖(bkPS_memLp ν g f).toLp _‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (bkPS_memLp ν g f).coeFn_toLp, bkPS_eLpNorm_eq]

private theorem bkPSLinearIso_map_one (ν : ℝ) (f : Lp ℂ 2 bkCHHKHaar) : bkPSLinearIso ν 1 f = f := Lp.ext <| by
  filter_upwards [(bkPS_memLp ν 1 f).coeFn_toLp] with k hk
  have h1 := bkIwasawa_mul_upperP k zero_lt_one 0
  have hup1 : bkUpperP 1 0 = 1 := by ext i j; unfold bkUpperP; fin_cases i <;> fin_cases j <;> simp
  rw [hup1, mul_one] at h1
  change ((bkPS_memLp ν 1 f).toLp _ : bkRayleighCompactSubgroup → ℂ) k = f k
  rw [hk]; simp only [inv_one, one_mul, bkPSMult, h1.1, h1.2, Complex.ofReal_one, Complex.one_cpow, one_mul]

private theorem bkPSLinearIso_map_mul (ν : ℝ) (g h : BKSpinGroup) (f : Lp ℂ 2 bkCHHKHaar) :
    bkPSLinearIso ν (g * h) f = bkPSLinearIso ν g (bkPSLinearIso ν h f) := Lp.ext <| by
  filter_upwards [(bkPS_memLp ν (g * h) f).coeFn_toLp, (bkPS_memLp ν g (bkPSLinearIso ν h f)).coeFn_toLp,
    QuasiMeasurePreserving.ae (bkIwasawaK_qmp g) (bkPS_memLp ν h f).coeFn_toLp] with k h1 h2 h3
  change ((bkPS_memLp ν (g * h) f).toLp _ : _) k = ((bkPS_memLp ν g (bkPSLinearIso ν h f)).toLp _ : _) k
  rw [h1, h2]
  have h3' : (bkPSLinearIso ν h f : bkRayleighCompactSubgroup → ℂ) (bkIwasawaK (g⁻¹ * k.val)) =
      bkPSMult ν h (bkIwasawaK (g⁻¹ * k.val)) * f (bkIwasawaK (h⁻¹ * (bkIwasawaK (g⁻¹ * k.val)).val)) := h3
  rw [h3']; obtain ⟨hcK, hcA⟩ := bkIwasawa_cocycle g h k
  rw [hcK]; unfold bkPSMult; rw [hcA, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (bkIwasawaA_pos _).le (bkIwasawaA_pos _).le]; ring

private def bkPSOp (ν : ℝ) (g : BKSpinGroup) : Lp ℂ 2 bkCHHKHaar ≃ₗᵢ[ℂ] Lp ℂ 2 bkCHHKHaar where
  toLinearMap := (bkPSLinearIso ν g).toLinearMap
  invFun := bkPSLinearIso ν g⁻¹
  left_inv f := by change bkPSLinearIso ν g⁻¹ (bkPSLinearIso ν g f) = f; rw [← bkPSLinearIso_map_mul, inv_mul_cancel, bkPSLinearIso_map_one]
  right_inv f := by change bkPSLinearIso ν g (bkPSLinearIso ν g⁻¹ f) = f; rw [← bkPSLinearIso_map_mul, mul_inv_cancel, bkPSLinearIso_map_one]
  norm_map' f := (bkPSLinearIso ν g).norm_map f

private theorem bkPSOp_strong_continuous (ν : ℝ) (f : Lp ℂ 2 bkCHHKHaar) :
    Continuous (fun g : BKSpinGroup => bkPSOp ν g f) := by
  have hcont_c (φ : C(bkRayleighCompactSubgroup, ℂ)) :
      Continuous (fun g : BKSpinGroup => bkPSOp ν g (ContinuousMap.toLp 2 bkCHHKHaar ℂ φ)) := by
    let F : C(BKSpinGroup × bkRayleighCompactSubgroup, ℂ) :=
      ⟨fun p => bkPSMult ν p.1 p.2 * φ (bkIwasawaK (p.1⁻¹ * p.2.val)),
        (Continuous.cpow (Complex.continuous_ofReal.comp (bkIwasawaA_continuous.comp
          ((continuous_inv.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))))
          continuous_const fun p => Or.inl (by simp [bkIwasawaA_pos])).mul
          (φ.continuous.comp (bkIwasawaK_continuous.comp ((continuous_inv.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd))))⟩
    refine ((ContinuousMap.toLp 2 bkCHHKHaar ℂ).continuous.comp (ContinuousMap.curry F).continuous).congr fun g => Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) bkCHHKHaar (𝕜 := ℂ) (ContinuousMap.curry F g),
      (bkPS_memLp ν g (ContinuousMap.toLp 2 bkCHHKHaar ℂ φ)).coeFn_toLp,
      QuasiMeasurePreserving.ae (bkIwasawaK_qmp g) (ContinuousMap.coeFn_toLp (p := 2) bkCHHKHaar (𝕜 := ℂ) φ)] with k h1 h2 h3
    change ((ContinuousMap.toLp 2 bkCHHKHaar ℂ (ContinuousMap.curry F g) : _) k) =
      ((bkPS_memLp ν g (ContinuousMap.toLp 2 bkCHHKHaar ℂ φ)).toLp _ : _) k
    rw [h1, h2, h3]; rfl
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp
    (ContinuousMap.toLp_denseRange (p := 2) ℂ bkCHHKHaar ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f) (ε / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (hcont_c φ).continuousAt) (ε / 3) (by positivity)] with g hg
  have h1 : dist (bkPSOp ν g f) (bkPSOp ν g (ContinuousMap.toLp 2 bkCHHKHaar ℂ φ)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (bkPSOp ν g).norm_map]; simpa [dist_eq_norm] using hφ
  have h2 : dist (bkPSOp ν g₀ (ContinuousMap.toLp 2 bkCHHKHaar ℂ φ)) (bkPSOp ν g₀ f) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, (bkPSOp ν g₀).norm_map, norm_sub_rev]; simpa [dist_eq_norm] using hφ
  exact ((dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)).trans_lt (by linarith)

/-- Full unitary principal series `Π_ν = Ind_{AN}^G(χ_ν)` on `L²(SU(2), bkCHHKHaar)`. -/
def bkPrincipalSeries (ν : ℝ) : BKUnitaryAction (Lp ℂ 2 bkCHHKHaar) where
  operator := bkPSOp ν
  map_one := bkPSLinearIso_map_one ν
  map_mul := bkPSLinearIso_map_mul ν
  strong_continuous := bkPSOp_strong_continuous ν

private theorem bkPrincipalSeries_kTypeProj_coeFn (ν : ℝ) (m : ℕ) (f : Lp ℂ 2 bkCHHKHaar) :
    (bkKTypeProj (bkPrincipalSeries ν) m f : bkRayleighCompactSubgroup → ℂ) =ᵐ[bkCHHKHaar]
      fun k => ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * f (h⁻¹ * k) ∂bkCHHKHaar := by
  let g_m : bkRayleighCompactSubgroup → ℂ := fun k => ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * f (h⁻¹ * k) ∂bkCHHKHaar
  have hmp_r : MeasurePreserving (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.2⁻¹ * p.1)
      (bkCHHKHaar.prod bkCHHKHaar) bkCHHKHaar := by
    have hm : Measurable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.2⁻¹ * p.1) :=
      (continuous_snd.inv.mul continuous_fst).measurable
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
    have h1 (k₂ : bkRayleighCompactSubgroup) : bkCHHKHaar {k₁ | k₂⁻¹ * k₁ ∈ s} = bkCHHKHaar s := by
      have := congrArg (fun ν : Measure bkRayleighCompactSubgroup => ν s) (map_mul_left_eq_self bkCHHKHaar k₂⁻¹)
      rwa [Measure.map_apply (continuous_const_mul _).measurable hs] at this
    simp_rw [show ∀ k₂, (fun x => (x, k₂)) ⁻¹' ((fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.2⁻¹ * p.1) ⁻¹' s) =
      {k₁ | k₂⁻¹ * k₁ ∈ s} from fun _ => rfl, h1, lintegral_const, measure_univ, mul_one]
  have hgm_mem : MemLp g_m 2 bkCHHKHaar := MemLp.of_bound
    ((((bkCHHSU2Char_continuous m).comp continuous_snd).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_measurePreserving hmp_r)).integral_prod_right'.const_mul _)
    (((m : ℝ) + 1) * Real.sqrt (∫ u, ‖f u‖ ^ 2 ∂bkCHHKHaar))
    (Filter.Eventually.of_forall fun k => bkSU2_isotypic_linfty_bound m (Lp.memLp f) k)
  have heq : bkKTypeProj (bkPrincipalSeries ν) m f = hgm_mem.toLp g_m := by
    refine ext_inner_right ℂ fun w => ?_
    rw [bkKTypeProj_inner, L2.inner_def]
    have hinner_h (h : bkRayleighCompactSubgroup) :
        ⟪(bkPrincipalSeries ν).operator h.val f, w⟫_ℂ = ∫ k, starRingEnd ℂ (f (h⁻¹ * k)) * w k ∂bkCHHKHaar := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [(bkPS_memLp ν h.val f).coeFn_toLp] with k hk
      have hhk := bkIwasawa_mul_upperP (h⁻¹ * k) zero_lt_one 0
      have hup1 : bkUpperP 1 0 = 1 := by ext i j; unfold bkUpperP; fin_cases i <;> fin_cases j <;> simp
      rw [hup1, mul_one, Subgroup.coe_mul, Subgroup.coe_inv] at hhk
      change inner ℂ (((bkPS_memLp ν h.val f).toLp _ : _) k) (w k) = _
      rw [hk, bkPSMult, hhk.1, hhk.2, Complex.ofReal_one, Complex.one_cpow, one_mul, RCLike.inner_apply]; ring
    simp_rw [hinner_h]
    have hf_conj : MemLp (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => starRingEnd ℂ (f (p.1⁻¹ * p.2))) 2
        (bkCHHKHaar.prod bkCHHKHaar) :=
      by
        have hswap : MeasurePreserving (Prod.swap : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup → _) (bkCHHKHaar.prod bkCHHKHaar) (bkCHHKHaar.prod bkCHHKHaar) :=
          Measure.measurePreserving_swap
        have hmp : MeasurePreserving ((fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.2⁻¹ * p.1) ∘
            (Prod.swap : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup → bkRayleighCompactSubgroup × bkRayleighCompactSubgroup)) (bkCHHKHaar.prod bkCHHKHaar) _ :=
          hmp_r.comp hswap
        have hmem : MemLp (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => f (p.1⁻¹ * p.2)) 2 (bkCHHKHaar.prod bkCHHKHaar) :=
          (Lp.memLp f).comp_measurePreserving hmp
        refine hmem.congr_norm (Complex.conjCLE.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun p => (Complex.norm_conj _).symm
    have hw : MemLp (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => w p.2) 2 (bkCHHKHaar.prod bkCHHKHaar) :=
      (Lp.memLp w).comp_measurePreserving MeasureTheory.measurePreserving_snd
    have hprod_int : Integrable
        ((fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => starRingEnd ℂ (f (p.1⁻¹ * p.2))) * (fun p => w p.2))
        (bkCHHKHaar.prod bkCHHKHaar) :=
      hf_conj.integrable_mul hw
    have hF_int : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
        ((m : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (starRingEnd ℂ (f (p.1⁻¹ * p.2)) * w p.2)) (bkCHHKHaar.prod bkCHHKHaar) :=
      hprod_int.bdd_mul
        (continuous_const.mul ((bkCHHSU2Char_continuous m).comp continuous_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_nat_add_one_C]; exact mul_le_mul_of_nonneg_left (bkCHHSU2Char_abs_le m p.1) (by positivity))
    have hlhs : ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * ∫ k, starRingEnd ℂ (f (h⁻¹ * k)) * w k ∂bkCHHKHaar ∂bkCHHKHaar =
        ∫ h, ∫ k, ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) * (starRingEnd ℂ (f (h⁻¹ * k)) * w k) ∂bkCHHKHaar ∂bkCHHKHaar := by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
    rw [hlhs, integral_integral_swap hF_int]
    refine integral_congr_ae ?_
    filter_upwards [hgm_mem.coeFn_toLp] with k hk
    rw [hk, RCLike.inner_apply]; dsimp only [g_m]
    rw [map_mul, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, ← integral_conj, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by dsimp only; rw [map_mul, Complex.conj_ofReal]; ring)
  rw [heq]; exact hgm_mem.coeFn_toLp

/-- **Sharp tempered principal-series `K`-type `Ξ`-bound**:
`‖⟪Π_ν(g)(P_m f₁), P_n f₂⟫‖ ≤ (m + 1)(n + 1) ‖P_m f₁‖ ‖P_n f₂‖ Ξ(g)`. -/
theorem bkPrincipalSeries_ktype_xi_bound (ν : ℝ) (m n : ℕ)
    (f₁ f₂ : Lp ℂ 2 bkCHHKHaar) (g : BKSpinGroup) :
    ‖⟪(bkPrincipalSeries ν).operator g (bkKTypeProj (bkPrincipalSeries ν) m f₁),
      bkKTypeProj (bkPrincipalSeries ν) n f₂⟫_ℂ‖ ≤
    ((m : ℝ) + 1) * ((n : ℝ) + 1) *
      ‖bkKTypeProj (bkPrincipalSeries ν) m f₁‖ * ‖bkKTypeProj (bkPrincipalSeries ν) n f₂‖ * bkHarishChandraXi g := by
  set u₁ := bkKTypeProj (bkPrincipalSeries ν) m f₁; set u₂ := bkKTypeProj (bkPrincipalSeries ν) n f₂
  have hu₁_id : bkKTypeProj (bkPrincipalSeries ν) m u₁ = u₁ := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hu₂_id : bkKTypeProj (bkPrincipalSeries ν) n u₂ = u₂ := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hnorm_sq (u : Lp ℂ 2 bkCHHKHaar) : Real.sqrt (∫ k, ‖u k‖ ^ 2 ∂bkCHHKHaar) = ‖u‖ := by
    have h1 : ⟪u, u⟫_ℂ = ((∫ k, ‖u k‖ ^ 2 ∂bkCHHKHaar : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun k => by dsimp only; rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow])
    rw [show (∫ k, ‖u k‖ ^ 2 ∂bkCHHKHaar) = ‖u‖ ^ 2 from Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1.symm),
      Real.sqrt_sq (norm_nonneg u)]
  have hu₁_ae : ∀ᵐ k ∂bkCHHKHaar, ‖u₁ k‖ ≤ ((m : ℝ) + 1) * ‖u₁‖ := by
    have h1 := bkPrincipalSeries_kTypeProj_coeFn ν m u₁; rw [hu₁_id] at h1
    filter_upwards [h1] with k hk; rw [hk, ← hnorm_sq u₁]; exact bkSU2_isotypic_linfty_bound m (Lp.memLp u₁) k
  have hu₂_ae : ∀ᵐ k ∂bkCHHKHaar, ‖u₂ k‖ ≤ ((n : ℝ) + 1) * ‖u₂‖ := by
    have h2 := bkPrincipalSeries_kTypeProj_coeFn ν n u₂; rw [hu₂_id] at h2
    filter_upwards [h2] with k hk; rw [hk, ← hnorm_sq u₂]; exact bkSU2_isotypic_linfty_bound n (Lp.memLp u₂) k
  rw [L2.inner_def]
  have hint_rhs : Integrable (fun k : bkRayleighCompactSubgroup =>
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u₁‖ * ‖u₂‖ * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ)) bkCHHKHaar :=
    (((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).rpow_const
      fun _ => Or.inl (bkIwasawaA_pos _).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (((Lp.memLp ((bkPrincipalSeries ν).operator g u₁)).integrable_mul (Lp.memLp u₂)).norm.congr
      (Filter.Eventually.of_forall fun k => by simp [RCLike.inner_apply, mul_comm])) hint_rhs ?_).trans_eq ?_)
  · have hcoe : ((bkPrincipalSeries ν).operator g u₁ : bkRayleighCompactSubgroup → ℂ) =ᵐ[bkCHHKHaar]
        fun k => bkPSMult ν g k * u₁ (bkIwasawaK (g⁻¹ * k.val)) := (bkPS_memLp ν g u₁).coeFn_toLp
    filter_upwards [hcoe, QuasiMeasurePreserving.ae (bkIwasawaK_qmp g) hu₁_ae, hu₂_ae] with k hk h1 h2
    rw [hk, RCLike.inner_apply, norm_mul, Complex.norm_conj, norm_mul, bkPSMult_norm]
    have hA_nn : 0 ≤ bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := Real.rpow_nonneg (bkIwasawaA_pos _).le _
    calc ‖u₂ k‖ * (bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) * ‖u₁ (bkIwasawaK (g⁻¹ * k.val))‖)
        ≤ (((n : ℝ) + 1) * ‖u₂‖) * (bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) * (((m : ℝ) + 1) * ‖u₁‖)) := by gcongr
      _ = ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u₁‖ * ‖u₂‖ * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := by ring
  · rw [integral_const_mul, bkIwasawa_xi_integral g]

end PrincipalSeriesCHH

/-! ## Section 3: Iwasawa Haar Measure `G = K · P` and Herz Majorization on `λ_G` -/

section RegularHerzMajorization

/-- Right Haar measure `a da db` on `P = (0, ∞) × ℂ`. -/
def bkPMeas : Measure (ℝ × ℂ) :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun a => ENNReal.ofReal a)).prod volume

private instance bkPMeas_sigmaFinite : SigmaFinite bkPMeas := by
  unfold bkPMeas
  have : SigmaFinite ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun a => ENNReal.ofReal a)) :=
    SigmaFinite.withDensity_of_ne_top (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  infer_instance

/-- Upper-triangular group multiplication on `P = (0, ∞) × ℂ`. -/
def bkPMul (p₁ p₂ : ℝ × ℂ) : ℝ × ℂ :=
  (p₁.1 * p₂.1, (p₁.1 : ℂ) * p₂.2 + p₁.2 * ((p₂.1⁻¹ : ℝ) : ℂ))

private theorem bkPMul_measurable (p₀ : ℝ × ℂ) : Measurable (bkPMul p₀) :=
  (measurable_const.mul measurable_fst).prodMk
    ((measurable_const.mul measurable_snd).add (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst.inv)))

private theorem bkPMeas_ae_pos : ∀ᵐ p : ℝ × ℂ ∂bkPMeas, 0 < p.1 := by
  rw [ae_iff, bkPMeas]
  have hset : {p : ℝ × ℂ | ¬ 0 < p.1} = (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ := by ext ⟨a, b⟩; simp
  rw [hset, Measure.prod_prod, withDensity_apply _ measurableSet_Ioi.compl, Measure.restrict_restrict measurableSet_Ioi.compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure, zero_mul]

private theorem lintegral_Ioi_scale {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r in Set.Ioi (0 : ℝ), f r) = ENNReal.ofReal a * ∫⁻ x in Set.Ioi (0 : ℝ), f (a * x) := by
  have him : (fun x : ℝ => a * x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x; simp [Set.mem_Ioi, mul_pos_iff_of_pos_left ha]
  have hmp : Measure.map (fun x : ℝ => a * x) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Set.Ioi (0 : ℝ)) := by
    conv_lhs => rw [← him]
    rw [← Measure.restrict_map (measurable_const_mul a) measurableSet_Ioi,
      show (fun x : ℝ => a * x) = (fun x : ℝ => a • x) from rfl,
      Measure.map_addHaar_smul volume ha.ne', Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr ha), Measure.restrict_smul]
  rw [← lintegral_map hf (measurable_const_mul a), hmp, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

private theorem bkPMeas_lintegral_left_mul {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℂ)
    {F : ℝ × ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p, F (bkPMul (a₀, b₀) p) ∂bkPMeas) = ENNReal.ofReal (a₀ ^ (-4 : ℝ)) * ∫⁻ p, F p ∂bkPMeas := by
  have hcomp : Measurable (fun p : ℝ × ℂ => F (bkPMul (a₀, b₀) p)) := hF.comp (bkPMul_measurable _)
  rw [bkPMeas, lintegral_prod _ hcomp.aemeasurable, lintegral_prod _ hF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal (Measurable.lintegral_prod_right' hcomp),
    lintegral_withDensity_eq_lintegral_mul _ ENNReal.measurable_ofReal (Measurable.lintegral_prod_right' hF)]
  have hinner (a : ℝ) : (∫⁻ b : ℂ, F (a₀ * a, (a₀ : ℂ) * b + b₀ * ((a⁻¹ : ℝ) : ℂ))) =
      ENNReal.ofReal (a₀ ^ (-2 : ℝ)) * ∫⁻ b : ℂ, F (a₀ * a, b) := by
    have hfun : (fun b : ℂ => F (a₀ * a, (a₀ : ℂ) * b + b₀ * ((a⁻¹ : ℝ) : ℂ))) =
        fun b : ℂ => (fun w : ℂ => F (a₀ * a, w + b₀ * ((a⁻¹ : ℝ) : ℂ))) (a₀ • b) :=
      funext fun b => by simp [Complex.real_smul]
    have hm1 : Measurable (fun w : ℂ => F (a₀ * a, w + b₀ * ((a⁻¹ : ℝ) : ℂ))) :=
      hF.comp (measurable_const.prodMk (measurable_id.add measurable_const))
    rw [hfun, ← lintegral_map hm1 (measurable_const_smul a₀),
      Measure.map_addHaar_smul volume ha₀.ne', Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (pow_pos ha₀ 2)),
      lintegral_smul_measure, smul_eq_mul, lintegral_add_right_eq_self (μ := volume) (fun w => F (a₀ * a, w)) (b₀ * ((a⁻¹ : ℝ) : ℂ)),
      Real.rpow_neg ha₀.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [Pi.mul_apply, bkPMul, hinner]
  have hm_out : Measurable (fun u : ℝ => ENNReal.ofReal u * ∫⁻ b : ℂ, F (u, b)) :=
    ENNReal.measurable_ofReal.mul (Measurable.lintegral_prod_right' hF)
  have hm_out_sc : Measurable (fun a : ℝ => ENNReal.ofReal (a₀ * a) * ∫⁻ b : ℂ, F (a₀ * a, b)) :=
    hm_out.comp (measurable_const_mul a₀)
  have hout : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal a * (ENNReal.ofReal (a₀ ^ (-2 : ℝ)) * ∫⁻ b : ℂ, F (a₀ * a, b))) =
      ENNReal.ofReal (a₀ ^ (-3 : ℝ)) * ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a₀ * a) * ∫⁻ b : ℂ, F (a₀ * a, b) := by
    rw [← lintegral_const_mul _ hm_out_sc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    have hap : 0 < a := Set.mem_Ioi.mp ha
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hap.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; rw [Real.rpow_neg ha₀.le, Real.rpow_neg ha₀.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]; field_simp [ha₀.ne']
  rw [hout]
  have heq : (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal (a₀ * a) * ∫⁻ b : ℂ, F (a₀ * a, b)) =
      ENNReal.ofReal a₀⁻¹ * ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal u * ∫⁻ b : ℂ, F (u, b) := by
    have := congrArg (ENNReal.ofReal a₀⁻¹ * ·) (lintegral_Ioi_scale ha₀ hm_out)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha₀.le), inv_mul_cancel₀ ha₀.ne', ENNReal.ofReal_one, one_mul] at this
    exact this.symm
  rw [heq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; rw [Real.rpow_neg ha₀.le, Real.rpow_neg ha₀.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; field_simp [ha₀.ne']

/-- Iwasawa parameterization `(k, (a, b)) ↦ k * bkUpperP a b`. -/
def bkIwasawaMap (kp : bkRayleighCompactSubgroup × (ℝ × ℂ)) : BKSpinGroup := kp.1.val * bkUpperP kp.2.1 kp.2.2

/-- Pushforward Iwasawa Haar measure on `SL₂(ℂ)`. -/
def bkIwasawaHaar : Measure BKSpinGroup := Measure.map bkIwasawaMap (bkCHHKHaar.prod bkPMeas)

private theorem bkIwasawaMap_measurable : Measurable bkIwasawaMap := by
  let U : Set (ℝ × ℂ) := {p : ℝ × ℂ | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_fst continuous_const
  have hup_cont : ContinuousOn (fun p : ℝ × ℂ => bkUpperP p.1 p.2) U := by
    refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuousOn_iff.mpr ?_
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    refine ContinuousOn.congr (f := fun p : ℝ × ℂ => (!![(p.1 : ℂ), p.2; 0, ((p.1⁻¹ : ℝ) : ℂ)] : BisectorMatrix) i j) ?_
      (fun p hp => by
        have hne : p.1 ≠ 0 := hp
        change ((bkUpperP p.1 p.2 : BKSpinGroup) : BisectorMatrix) i j = _
        unfold bkUpperP
        rw [dite_eq_right hne]
        simp only [Matrix.SpecialLinearGroup.coe_mk])
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
    · exact Complex.continuous_ofReal.continuousOn.comp continuousOn_fst (Set.mapsTo_univ _ _)
    · exact continuousOn_snd
    · exact continuousOn_const
    · exact Complex.continuous_ofReal.continuousOn.comp (continuousOn_fst.inv₀ fun p hp => hp) (Set.mapsTo_univ _ _)
  have hup_meas : Measurable (fun p : ℝ × ℂ => bkUpperP p.1 p.2) := by
    refine measurable_of_isOpen fun s hs => ?_
    have hsplit : (fun p : ℝ × ℂ => bkUpperP p.1 p.2) ⁻¹' s =
        (U ∩ (fun p : ℝ × ℂ => bkUpperP p.1 p.2) ⁻¹' s) ∪ ((fun p : ℝ × ℂ => bkUpperP p.1 p.2) ⁻¹' s ∩ Uᶜ) := by
      ext p; by_cases hp : p ∈ U <;> simp [hp]
    rw [hsplit]; refine MeasurableSet.union (hup_cont.isOpen_inter_preimage hU hs).measurableSet ?_
    by_cases h1 : (1 : BKSpinGroup) ∈ s
    · have heq : (fun p : ℝ × ℂ => bkUpperP p.1 p.2) ⁻¹' s ∩ Uᶜ = Uᶜ := by
        ext p; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
        exact ⟨fun h => h.2, fun h => ⟨by simp [bkUpperP, h, h1], h⟩⟩
      rw [heq]; exact hU.measurableSet.compl
    · have heq : (fun p : ℝ × ℂ => bkUpperP p.1 p.2) ⁻¹' s ∩ Uᶜ = ∅ := by
        ext p; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_empty_iff_false, iff_false, not_and]
        intro hm hp0; apply h1; simpa [bkUpperP, hp0] using hm
      rw [heq]; exact MeasurableSet.empty
  exact (continuous_subtype_val.measurable.comp measurable_fst).mul (hup_meas.comp measurable_snd)

private theorem bkIwasawaHaar_isLeftInvariant : bkIwasawaHaar.IsMulLeftInvariant := ⟨fun g₀ => by
  refine Measure.ext fun s hs => ?_
  have h1 : MeasurableSet (bkIwasawaMap ⁻¹' ((g₀ * ·) ⁻¹' s)) := bkIwasawaMap_measurable ((continuous_const_mul g₀).measurable hs)
  have h2 : MeasurableSet (bkIwasawaMap ⁻¹' s) := bkIwasawaMap_measurable hs
  rw [Measure.map_apply (continuous_const_mul g₀).measurable hs, bkIwasawaHaar,
    Measure.map_apply bkIwasawaMap_measurable ((continuous_const_mul g₀).measurable hs),
    Measure.map_apply bkIwasawaMap_measurable hs, ← lintegral_indicator_one h1, ← lintegral_indicator_one h2]
  let F₁ := (bkIwasawaMap ⁻¹' ((g₀ * ·) ⁻¹' s)).indicator
    (1 : bkRayleighCompactSubgroup × (ℝ × ℂ) → ℝ≥0∞)
  let F₂ := (bkIwasawaMap ⁻¹' s).indicator (1 : bkRayleighCompactSubgroup × (ℝ × ℂ) → ℝ≥0∞)
  change (∫⁻ kp, F₁ kp ∂bkCHHKHaar.prod bkPMeas) = ∫⁻ kp, F₂ kp ∂bkCHHKHaar.prod bkPMeas
  have hm₁ : Measurable F₁ := measurable_const.indicator h1
  have hm₂ : Measurable F₂ := measurable_const.indicator h2
  rw [lintegral_prod F₁ hm₁.aemeasurable, lintegral_prod F₂ hm₂.aemeasurable]
  have hinner (k : bkRayleighCompactSubgroup) :
      (∫⁻ p, F₁ (k, p) ∂bkPMeas) =
      ENNReal.ofReal (bkIwasawaA (g₀ * k.val) ^ (-4 : ℝ)) *
        ∫⁻ p, F₂ (bkIwasawaK (g₀ * k.val), p) ∂bkPMeas := by
    have hpt : (fun p : ℝ × ℂ => F₁ (k, p)) =ᵐ[bkPMeas]
        fun p => F₂ (bkIwasawaK (g₀ * k.val),
          bkPMul (bkIwasawaA (g₀ * k.val), bkIwasawaB (g₀ * k.val)) p) := by
      filter_upwards [bkPMeas_ae_pos] with p hp
      have heq : g₀ * bkIwasawaMap (k, p) = bkIwasawaMap (bkIwasawaK (g₀ * k.val),
          bkPMul (bkIwasawaA (g₀ * k.val), bkIwasawaB (g₀ * k.val)) p) := by
        calc
          g₀ * bkIwasawaMap (k, p) = (g₀ * k.val) * bkUpperP p.1 p.2 := by simp [bkIwasawaMap, mul_assoc]
          _ = ((bkIwasawaK (g₀ * k.val)).val * bkUpperP (bkIwasawaA (g₀ * k.val)) (bkIwasawaB (g₀ * k.val))) *
              bkUpperP p.1 p.2 := congrArg (· * bkUpperP p.1 p.2) (bkIwasawa_decomp (g₀ * k.val))
          _ = _ := by
            rw [mul_assoc, bkUpperP_mul_raw (bkIwasawaA_pos _) hp]
            rfl
      by_cases hm : g₀ * bkIwasawaMap (k, p) ∈ s <;> simp [F₁, F₂, hm, ← heq]
    rw [lintegral_congr_ae hpt]
    exact bkPMeas_lintegral_left_mul (bkIwasawaA_pos _) (bkIwasawaB (g₀ * k.val))
      (F := fun p => F₂ (bkIwasawaK (g₀ * k.val), p))
      (hm₂.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g₀ * k.val) ^ (-4 : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable.pow_const _)
  have hκ_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g₀ * k.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  let Q := fun k : bkRayleighCompactSubgroup => ∫⁻ p, F₂ (k, p) ∂bkPMeas
  have hF_m : Measurable Q := hm₂.lintegral_prod_right'
  let a := fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g₀ * k.val) ^ (-4 : ℝ))
  let κ := fun k : bkRayleighCompactSubgroup => bkIwasawaK (g₀ * k.val)
  change (∫⁻ k, (a * (Q ∘ κ)) k ∂bkCHHKHaar) = ∫⁻ k, Q k ∂bkCHHKHaar
  rw [← lintegral_withDensity_eq_lintegral_mul _ hA_m (hF_m.comp hκ_m)]
  have hmap := bkIwasawa_map_eq g₀⁻¹; simp only [inv_inv] at hmap
  change (∫⁻ k, Q (κ k) ∂bkCHHKHaar.withDensity a) = _
  rw [← lintegral_map hF_m hκ_m, hmap]⟩

private theorem bkIwasawaHaar_isFiniteOnCompacts : IsFiniteMeasureOnCompacts bkIwasawaHaar := ⟨fun K hK => by
  rw [bkIwasawaHaar, Measure.map_apply bkIwasawaMap_measurable hK.measurableSet]
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn bkIwasawaA_continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn bkIwasawaB_continuous.continuousOn
  have hnull : (bkCHHKHaar.prod bkPMeas) {kp : bkRayleighCompactSubgroup × (ℝ × ℂ) | ¬ 0 < kp.2.1} = 0 := by
    have hset : {kp : bkRayleighCompactSubgroup × (ℝ × ℂ) | ¬ 0 < kp.2.1} = Set.univ ×ˢ ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ) := by
      ext ⟨k, a, b⟩; simp
    rw [hset, Measure.prod_prod, bkPMeas, Measure.prod_prod, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure, zero_mul, mul_zero]
  have hsub : bkIwasawaMap ⁻¹' K ⊆ {kp | ¬ 0 < kp.2.1} ∪
      ((Set.univ : Set bkRayleighCompactSubgroup) ×ˢ (Set.Ioc (0 : ℝ) (max M₁ 1) ×ˢ Metric.closedBall (0 : ℂ) (max M₂ 1))) := by
    rintro ⟨k, a, b⟩ hmem; by_cases ha : 0 < a
    · right; have hka := bkIwasawa_mul_upperP k ha b
      have hBe : bkIwasawaB (bkIwasawaMap (k, a, b)) = b := by
        unfold bkIwasawaB bkIwasawaMap; rw [hka.1, Subgroup.coe_inv, inv_mul_cancel_left]; unfold bkUpperP; simp [ha.ne']
      refine ⟨Set.mem_univ _, ⟨ha, ?_⟩, ?_⟩
      · have h1 := hM₁ (bkIwasawaMap (k, a, b)) hmem; dsimp only [bkIwasawaMap] at h1
        rw [hka.2, Real.norm_of_nonneg ha.le] at h1; exact h1.trans (le_max_left _ _)
      · have h2 := hM₂ (bkIwasawaMap (k, a, b)) hmem; rw [hBe] at h2
        simpa [Metric.mem_closedBall, dist_zero_right] using h2.trans (le_max_left _ _)
    · exact Or.inl ha
  have hfin : (bkCHHKHaar.prod bkPMeas) ((Set.univ : Set bkRayleighCompactSubgroup) ×ˢ
      (Set.Ioc (0 : ℝ) (max M₁ 1) ×ˢ Metric.closedBall (0 : ℂ) (max M₂ 1))) < ∞ := by
    rw [Measure.prod_prod, bkPMeas, Measure.prod_prod, measure_univ, one_mul]
    refine ENNReal.mul_lt_top ?_ (ProperSpace.isCompact_closedBall (0 : ℂ) _).measure_lt_top
    rw [withDensity_apply _ measurableSet_Ioc]
    have hle : (∫⁻ a in Set.Ioc (0 : ℝ) (max M₁ 1), ENNReal.ofReal a ∂volume.restrict (Set.Ioi (0 : ℝ))) ≤
        ENNReal.ofReal (max M₁ 1) * (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Ioc (0 : ℝ) (max M₁ 1)) :=
      (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha => ENNReal.ofReal_le_ofReal ha.2)).trans_eq
        (by rw [lintegral_const, Measure.restrict_apply_univ])
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [Measure.restrict_apply measurableSet_Ioc]; exact (measure_mono Set.inter_subset_left).trans_lt (by simp)))
  exact (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt (by rw [hnull, zero_add]; exact hfin))⟩

private theorem bkIwasawaHaar_isOpenPos : bkIwasawaHaar.IsOpenPosMeasure := ⟨fun U hU ⟨g₀, hg₀⟩ => by
  rw [bkIwasawaHaar, Measure.map_apply bkIwasawaMap_measurable hU.measurableSet]
  let p₀ : bkRayleighCompactSubgroup × (ℝ × ℂ) := (bkIwasawaK g₀, (bkIwasawaA g₀, bkIwasawaB g₀))
  have hp₀_a : 0 < p₀.2.1 := bkIwasawaA_pos g₀
  have hcont_at : ContinuousAt bkIwasawaMap p₀ := by
    unfold bkIwasawaMap
    have hup : ContinuousAt (fun p : ℝ × ℂ => bkUpperP p.1 p.2) p₀.2 := by
      refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuousAt_iff.mpr ?_
      have hev : (fun p : ℝ × ℂ => (bkUpperP p.1 p.2 : BisectorMatrix)) =ᶠ[𝓝 p₀.2]
          fun p : ℝ × ℂ => !![(p.1 : ℂ), p.2; 0, ((p.1⁻¹ : ℝ) : ℂ)] := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp₀_a] with p hp; unfold bkUpperP; simp [hp.ne']
      refine ContinuousAt.congr (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_) hev.symm
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
      · exact (Complex.continuous_ofReal.comp continuous_fst).continuousAt
      · exact continuous_snd.continuousAt
      · exact continuousAt_const
      · exact Complex.continuous_ofReal.continuousAt.comp (continuous_fst.continuousAt.inv₀ hp₀_a.ne')
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.mul (hup.comp continuous_snd.continuousAt)
  have hnhds : bkIwasawaMap ⁻¹' U ∈ 𝓝 p₀ := hcont_at.preimage_mem_nhds (by rw [show bkIwasawaMap p₀ = g₀ from (bkIwasawa_decomp g₀).symm]; exact hU.mem_nhds hg₀)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds; obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ := hnhds
  obtain ⟨O₁, hO₁s, hO₁o, hO₁m⟩ := mem_nhds_iff.mp hV₁
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hV₂; obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hV₂
  obtain ⟨O₂, hO₂s, hO₂o, hO₂m⟩ := mem_nhds_iff.mp hW₁; obtain ⟨O₃, hO₃s, hO₃o, hO₃m⟩ := mem_nhds_iff.mp hW₂
  have hpos2 : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun a => ENNReal.ofReal a)) (O₂ ∩ Set.Ioi 0) ≠ 0 := by
    rw [withDensity_apply _ (hO₂o.measurableSet.inter measurableSet_Ioi)]; intro h0
    have hopen : IsOpen (O₂ ∩ Set.Ioi (0 : ℝ)) := hO₂o.inter isOpen_Ioi
    have hnull : volume (O₂ ∩ Set.Ioi (0 : ℝ)) = 0 := by
      have h1 := (ae_restrict_iff' hopen.measurableSet).mp ((lintegral_eq_zero_iff ENNReal.measurable_ofReal).mp h0)
      rw [ae_restrict_iff' measurableSet_Ioi] at h1
      have h2 : ∀ᵐ a ∂volume, a ∉ O₂ ∩ Set.Ioi (0 : ℝ) := by
        filter_upwards [h1] with a ha hmem using (ENNReal.ofReal_pos.mpr hmem.2).ne' (ha hmem.2 hmem)
      have he := ae_iff.mp h2
      rwa [show {a | ¬ (a ∉ O₂ ∩ Ioi 0)} = O₂ ∩ Ioi 0 by ext a; simp] at he
    exact (hopen.measure_ne_zero volume ⟨p₀.2.1, hO₂m, hp₀_a⟩) hnull
  have hprod_pos : (bkCHHKHaar.prod bkPMeas) (O₁ ×ˢ ((O₂ ∩ Set.Ioi 0) ×ˢ O₃)) ≠ 0 := by
    rw [Measure.prod_prod, bkPMeas, Measure.prod_prod]
    exact mul_ne_zero (hO₁o.measure_ne_zero bkCHHKHaar ⟨_, hO₁m⟩) (mul_ne_zero hpos2 (hO₃o.measure_ne_zero volume ⟨_, hO₃m⟩))
  exact fun h0 => hprod_pos (le_antisymm ((measure_mono fun ⟨k, a, b⟩ ⟨hk, ha, hb⟩ => hsub ⟨hO₁s hk, hWsub ⟨hO₂s ha.1, hO₃s hb⟩⟩).trans h0.le) bot_le)⟩

private theorem bkCHHHaar_eq_smul_iwasawaHaar :
    ∃ c : ℝ≥0, 0 < c ∧ bkCHHHaar = c • bkIwasawaHaar := by
  have : bkIwasawaHaar.IsMulLeftInvariant := bkIwasawaHaar_isLeftInvariant
  have : IsFiniteMeasureOnCompacts bkIwasawaHaar := bkIwasawaHaar_isFiniteOnCompacts
  have : bkIwasawaHaar.IsOpenPosMeasure := bkIwasawaHaar_isOpenPos
  have : bkIwasawaHaar.IsHaarMeasure := {}
  exact ⟨Measure.haarScalarFactor bkCHHHaar bkIwasawaHaar,
    pos_iff_ne_zero.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure bkCHHHaar bkIwasawaHaar).ne',
    Measure.isMulLeftInvariant_eq_smul bkCHHHaar bkIwasawaHaar⟩

private instance bkCHHHaar_innerRegular : bkCHHHaar.InnerRegularCompactLTTop := by
  let _ : PolishSpace BisectorMatrix := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℂ))
  have : PolishSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).polishSpace
  infer_instance

/-- The left regular unitary representation `λ_G` of `SL₂(ℂ)` on `L²(SL₂(ℂ), bkCHHHaar)`. -/
def bkLeftReg : BKUnitaryAction (Lp ℂ 2 bkCHHHaar) where
  operator g :=
    { toLinearMap := (bkCHHHaar.leftRegular ℂ ℂ 2 g).toLinearMap
      invFun := bkCHHHaar.leftRegular ℂ ℂ 2 g⁻¹
      left_inv := fun f => by
        change (bkCHHHaar.leftRegular ℂ ℂ 2 g⁻¹) (bkCHHHaar.leftRegular ℂ ℂ 2 g f) = f
        have h := congrFun (congrArg DFunLike.coe (map_mul (bkCHHHaar.leftRegular ℂ ℂ 2) g⁻¹ g)) f
        rw [inv_mul_cancel, map_one] at h; exact h.symm
      right_inv := fun f => by
        change (bkCHHHaar.leftRegular ℂ ℂ 2 g) (bkCHHHaar.leftRegular ℂ ℂ 2 g⁻¹ f) = f
        have h := congrFun (congrArg DFunLike.coe (map_mul (bkCHHHaar.leftRegular ℂ ℂ 2) g g⁻¹)) f
        rw [mul_inv_cancel, map_one] at h; exact h.symm
      norm_map' := fun f => bkCHHHaar.norm_leftRegular_apply 2 g f }
  map_one f := by change bkCHHHaar.leftRegular ℂ ℂ 2 1 f = f; simp
  map_mul g h f := by
    change bkCHHHaar.leftRegular ℂ ℂ 2 (g * h) f = bkCHHHaar.leftRegular ℂ ℂ 2 g (bkCHHHaar.leftRegular ℂ ℂ 2 h f)
    rw [map_mul]; rfl
  strong_continuous f := bkCHHHaar.continuous_leftRegular_apply 2 (by simp) f

private theorem memLp_two_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun x => f x ^ 2) μ) : MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hfi := hsq.2; rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)] at hfi
  exact (lintegral_congr fun x => by
    rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]).symm.trans_lt hfi

private theorem integrable_of_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0} (hc : 0 < c) {f : α → ℝ} (hf : Integrable f (c • μ)) : Integrable f μ := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  change Integrable f ((c : ℝ≥0∞) • μ) at hf
  exact (integrable_smul_measure hc' ENNReal.coe_ne_top).mp hf

private theorem aestronglyMeasurable_prod_left_ae {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => f (x, y)) ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
  exact (hf.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr
    (by filter_upwards [hx] with y hy; exact hy.symm)

private theorem bkLeftReg_kTypeProj_coeFn (m : ℕ) (h : Lp ℂ 2 bkCHHHaar) :
    (bkKTypeProj bkLeftReg m h : BKSpinGroup → ℂ) =ᵐ[bkCHHHaar]
      fun x => ((m : ℂ) + 1) * ∫ u : bkRayleighCompactSubgroup, (bkSU2Char m u : ℂ) * h (u⁻¹.val * x) ∂bkCHHKHaar := by
  let g_m : BKSpinGroup → ℂ := fun x => ((m : ℂ) + 1) * ∫ u : bkRayleighCompactSubgroup, (bkSU2Char m u : ℂ) * h (u⁻¹.val * x) ∂bkCHHKHaar
  have hprod_mp : MeasurePreserving (fun p : BKSpinGroup × bkRayleighCompactSubgroup => p.2⁻¹.val * p.1)
      (bkCHHHaar.prod bkCHHKHaar) bkCHHHaar := by
    have hm : Measurable (fun p : BKSpinGroup × bkRayleighCompactSubgroup => p.2⁻¹.val * p.1) :=
      (continuous_subtype_val.comp (continuous_inv.comp continuous_snd)).measurable.mul measurable_fst
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hs.preimage hm)]
    have h1 (u : bkRayleighCompactSubgroup) : bkCHHHaar {x | u⁻¹.val * x ∈ s} = bkCHHHaar s := by
      have := congrArg (fun ν : Measure BKSpinGroup => ν s) (map_mul_left_eq_self bkCHHHaar u⁻¹.val)
      rwa [Measure.map_apply (continuous_const_mul _).measurable hs] at this
    simp_rw [show ∀ u, (fun x => (x, u)) ⁻¹' ((fun p : BKSpinGroup × bkRayleighCompactSubgroup => p.2⁻¹.val * p.1) ⁻¹' s) =
      {x | u⁻¹.val * x ∈ s} from fun _ => rfl, h1, lintegral_const, measure_univ, mul_one]
  have hmem_prod : MemLp (fun p : BKSpinGroup × bkRayleighCompactSubgroup => h (p.2⁻¹.val * p.1)) 2 (bkCHHHaar.prod bkCHHKHaar) :=
    (Lp.memLp h).comp_measurePreserving hprod_mp
  have hgm_mem : MemLp g_m 2 bkCHHHaar := by
    have hgm_aesm : AEStronglyMeasurable g_m bkCHHHaar :=
      ((((bkCHHSU2Char_continuous m).comp continuous_snd).aestronglyMeasurable.mul
        hmem_prod.aestronglyMeasurable).integral_prod_right').const_mul _
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hgm_aesm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have htot : ∫⁻ x, ∫⁻ u : bkRayleighCompactSubgroup, ‖h (u⁻¹.val * x)‖ₑ ^ (2 : ℝ) ∂bkCHHKHaar ∂bkCHHHaar < ∞ := by
      rw [← lintegral_prod _ (hmem_prod.aestronglyMeasurable.eNorm.pow_const _)]
      have he := hmem_prod.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmem_prod.aestronglyMeasurable] at he
      simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp he
    have hbd : ∀ᵐ x ∂bkCHHHaar, ‖g_m x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (((m : ℝ) + 1) ^ 2) * ∫⁻ u : bkRayleighCompactSubgroup, ‖h (u⁻¹.val * x)‖ₑ ^ (2 : ℝ) ∂bkCHHKHaar := by
      filter_upwards [hmem_prod.norm.integrable_sq.prod_right_ae, aestronglyMeasurable_prod_left_ae hmem_prod.aestronglyMeasurable] with x hx haesm
      have hmx : MemLp (fun u : bkRayleighCompactSubgroup => h (u.val * x)) 2 bkCHHKHaar := by
        have hinv := (memLp_two_of_integrable_sq haesm.norm hx).comp_measurePreserving (Measure.measurePreserving_inv bkCHHKHaar)
        have haesm_inv : AEStronglyMeasurable (fun u : bkRayleighCompactSubgroup => h (u.val * x)) bkCHHKHaar :=
          (haesm.comp_measurePreserving (Measure.measurePreserving_inv bkCHHKHaar)).congr (Filter.Eventually.of_forall fun _ => by simp)
        rw [memLp_iff, ← eLpNorm_norm]
        · simpa [Function.comp_def] using hinv.eLpNorm_lt_top
        · exact haesm_inv
      have h1 : ‖g_m x‖ ≤ ((m : ℝ) + 1) * Real.sqrt (∫ u, ‖h (u⁻¹.val * x)‖ ^ 2 ∂bkCHHKHaar) := by
        have hb := bkSU2_isotypic_linfty_bound m hmx 1
        simp only [mul_one] at hb
        have heq : (∫ u : bkRayleighCompactSubgroup, ‖h (u.val * x)‖ ^ 2 ∂bkCHHKHaar) = ∫ u, ‖h (u⁻¹.val * x)‖ ^ 2 ∂bkCHHKHaar :=
          (MeasureTheory.integral_inv_eq_self (μ := bkCHHKHaar) (fun u => ‖h (u.val * x)‖ ^ 2)).symm
        rwa [heq] at hb
      have hsq : ‖g_m x‖ ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * ∫ u, ‖h (u⁻¹.val * x)‖ ^ 2 ∂bkCHHKHaar :=
        (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)])
      have hpow (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ (2 : ℝ) := by
        simp [ofReal_norm]
      rw [← hpow]
      refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hx (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      simp_rw [hpow]
    simpa only [ENNReal.toReal_ofNat] using
      (lintegral_mono_ae hbd).trans_lt (by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htot)
  have heq : bkKTypeProj bkLeftReg m h = hgm_mem.toLp g_m := by
    refine ext_inner_right ℂ fun w => ?_
    rw [bkKTypeProj_inner, L2.inner_def]
    have hinner_u (u : bkRayleighCompactSubgroup) : ⟪bkLeftReg.operator u.val h, w⟫_ℂ = ∫ x, starRingEnd ℂ (h (u⁻¹.val * x)) * w x ∂bkCHHHaar := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      have hdef : bkLeftReg.operator u.val h = bkCHHHaar.leftRegular ℂ ℂ 2 u.val h := rfl
      filter_upwards [bkCHHHaar.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 2 u.val h] with x hx
      rw [hdef, hx, RCLike.inner_apply, Subgroup.coe_inv]; ring
    simp_rw [hinner_u]
    have hh_conj : MemLp (fun p : bkRayleighCompactSubgroup × BKSpinGroup => starRingEnd ℂ (h (p.1⁻¹.val * p.2))) 2
        (bkCHHKHaar.prod bkCHHHaar) :=
      by
        have hswap : MeasurePreserving (Prod.swap : bkRayleighCompactSubgroup × BKSpinGroup → _) (bkCHHKHaar.prod bkCHHHaar) (bkCHHHaar.prod bkCHHKHaar) :=
          Measure.measurePreserving_swap
        have hmp : MeasurePreserving ((fun p : BKSpinGroup × bkRayleighCompactSubgroup => p.2⁻¹.val * p.1) ∘
            (Prod.swap : bkRayleighCompactSubgroup × BKSpinGroup → BKSpinGroup × bkRayleighCompactSubgroup)) (bkCHHKHaar.prod bkCHHHaar) _ :=
          hprod_mp.comp hswap
        have hmem : MemLp (fun p : bkRayleighCompactSubgroup × BKSpinGroup => h (p.1⁻¹.val * p.2)) 2 (bkCHHKHaar.prod bkCHHHaar) :=
          (Lp.memLp h).comp_measurePreserving hmp
        refine hmem.congr_norm (Complex.conjCLE.continuous.comp_aestronglyMeasurable hmem.aestronglyMeasurable) ?_
        exact Filter.Eventually.of_forall fun p => (Complex.norm_conj _).symm
    have hw : MemLp (fun p : bkRayleighCompactSubgroup × BKSpinGroup => w p.2) 2 (bkCHHKHaar.prod bkCHHHaar) :=
      (Lp.memLp w).comp_measurePreserving MeasureTheory.measurePreserving_snd
    have hprod_int : Integrable
        ((fun p : bkRayleighCompactSubgroup × BKSpinGroup => starRingEnd ℂ (h (p.1⁻¹.val * p.2))) * (fun p => w p.2))
        (bkCHHKHaar.prod bkCHHHaar) :=
      hh_conj.integrable_mul hw
    have hF_int : Integrable (fun p : bkRayleighCompactSubgroup × BKSpinGroup =>
        ((m : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (starRingEnd ℂ (h (p.1⁻¹.val * p.2)) * w p.2)) (bkCHHKHaar.prod bkCHHHaar) :=
      hprod_int.bdd_mul
        (continuous_const.mul ((bkCHHSU2Char_continuous m).comp continuous_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_nat_add_one_C]; exact mul_le_mul_of_nonneg_left (bkCHHSU2Char_abs_le m p.1) (by positivity))
    have hlhs : ((m : ℂ) + 1) * ∫ u, (bkSU2Char m u : ℂ) * ∫ x, starRingEnd ℂ (h (u⁻¹.val * x)) * w x ∂bkCHHHaar ∂bkCHHKHaar =
        ∫ u, ∫ x, ((m : ℂ) + 1) * (bkSU2Char m u : ℂ) * (starRingEnd ℂ (h (u⁻¹.val * x)) * w x) ∂bkCHHHaar ∂bkCHHKHaar := by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only; rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
    rw [hlhs, integral_integral_swap hF_int]
    refine integral_congr_ae ?_
    filter_upwards [hgm_mem.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply]; dsimp only [g_m]
    rw [map_mul, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, ← integral_conj, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [map_mul, Complex.conj_ofReal]; ring)
  rw [heq]; exact hgm_mem.coeFn_toLp

private theorem bkPMul_qmp {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℂ) :
    QuasiMeasurePreserving (bkPMul (a₀, b₀)) bkPMeas bkPMeas := by
  refine ⟨(bkPMul_measurable _).aemeasurable, fun s hs => ?_⟩
  have hm := measurableSet_toMeasurable bkPMeas s
  have hts : bkPMeas (toMeasurable bkPMeas s) = 0 := by rwa [measure_toMeasurable]
  have h1 := bkPMeas_lintegral_left_mul ha₀ b₀ (F := (toMeasurable bkPMeas s).indicator 1) (measurable_const.indicator hm)
  rw [lintegral_indicator_one hm, hts, mul_zero] at h1
  have h2 : (∫⁻ p, (toMeasurable bkPMeas s).indicator (1 : ℝ × ℂ → ℝ≥0∞) (bkPMul (a₀, b₀) p) ∂bkPMeas) =
      bkPMeas (bkPMul (a₀, b₀) ⁻¹' toMeasurable bkPMeas s) := by
    rw [← lintegral_indicator_one (hm.preimage (bkPMul_measurable _))]; rfl
  rw [h2] at h1
  exact measure_mono_null (subset_toMeasurable bkPMeas s)
    (by rwa [Measure.map_apply (bkPMul_measurable _) hm])

private theorem bkPMeas_shift_sq {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℂ) {f : ℝ × ℂ → ℝ}
    (hf : AEStronglyMeasurable f bkPMeas) (hsq : Integrable (fun p => f p ^ 2) bkPMeas) :
    Integrable (fun p => f (bkPMul (a₀, b₀) p) ^ 2) bkPMeas ∧
      (∫ p, f (bkPMul (a₀, b₀) p) ^ 2 ∂bkPMeas) = a₀ ^ (-4 : ℝ) * ∫ p, f p ^ 2 ∂bkPMeas := by
  let f₀ := hf.mk f; have hf_ae : f =ᵐ[bkPMeas] f₀ := hf.ae_eq_mk
  have hf_shift_ae : (fun p => f (bkPMul (a₀, b₀) p) ^ 2) =ᵐ[bkPMeas] fun p => f₀ (bkPMul (a₀, b₀) p) ^ 2 := by
    filter_upwards [QuasiMeasurePreserving.ae (bkPMul_qmp ha₀ b₀) hf_ae] with p hp; rw [hp]
  have hlint := bkPMeas_lintegral_left_mul ha₀ b₀ (F := fun p => ENNReal.ofReal (f₀ p ^ 2))
    (ENNReal.measurable_ofReal.comp ((hf.stronglyMeasurable_mk.measurable).pow_const 2))
  have hsq0 : Integrable (fun p => f₀ p ^ 2) bkPMeas := hsq.congr (by filter_upwards [hf_ae] with p hp; rw [hp])
  have hfin : (∫⁻ p, ENNReal.ofReal (f₀ (bkPMul (a₀, b₀) p) ^ 2) ∂bkPMeas) < ∞ := by
    rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hsq0 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint0 : Integrable (fun p => f₀ (bkPMul (a₀, b₀) p) ^ 2) bkPMeas :=
    ⟨((hf.stronglyMeasurable_mk.comp_measurable (bkPMul_measurable _)).pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr hfin⟩
  refine ⟨hint0.congr hf_shift_ae.symm, ?_⟩
  have htoR : ENNReal.ofReal (∫ p, f₀ (bkPMul (a₀, b₀) p) ^ 2 ∂bkPMeas) =
      ENNReal.ofReal (a₀ ^ (-4 : ℝ) * ∫ p, f₀ p ^ 2 ∂bkPMeas) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint0 (Filter.Eventually.of_forall fun _ => sq_nonneg _), hlint,
      ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hsq0 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have heq0 := congrArg ENNReal.toReal htoR
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))] at heq0
  have hsq_eq : (∫ p, f₀ p ^ 2 ∂bkPMeas) = ∫ p, f p ^ 2 ∂bkPMeas :=
    integral_congr_ae (by filter_upwards [hf_ae] with p hp; rw [hp])
  rw [integral_congr_ae hf_shift_ae, heq0, hsq_eq]

private theorem bkIwasawaShift_mp (g : BKSpinGroup) :
    MeasurePreserving (fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) =>
      (bkIwasawaK (g⁻¹ * kp.1.val), bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2))
      (bkCHHKHaar.prod bkPMeas) (bkCHHKHaar.prod bkPMeas) := by
  have hκ_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)) :=
    (bkIwasawaK_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hA_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaA (g⁻¹ * k.val)) :=
    (bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hB_m : Measurable (fun k : bkRayleighCompactSubgroup => bkIwasawaB (g⁻¹ * k.val)) :=
    (bkIwasawaB_continuous.comp (continuous_const.mul continuous_subtype_val)).measurable
  have hφ_m : Measurable (fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) =>
      (bkIwasawaK (g⁻¹ * kp.1.val), bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2)) :=
    (hκ_m.comp measurable_fst).prodMk
      (((hA_m.comp measurable_fst).mul (measurable_fst.comp measurable_snd)).prodMk
        (((Complex.continuous_ofReal.measurable.comp (hA_m.comp measurable_fst)).mul (measurable_snd.comp measurable_snd)).add
          ((hB_m.comp measurable_fst).mul (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp measurable_snd).inv))))
  refine ⟨hφ_m, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hφ_m hs, ← lintegral_indicator_one (hs.preimage hφ_m), ← lintegral_indicator_one hs]
  let T := fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) =>
    (bkIwasawaK (g⁻¹ * kp.1.val), bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2)
  let F := s.indicator (1 : bkRayleighCompactSubgroup × (ℝ × ℂ) → ℝ≥0∞)
  have hF : Measurable F := measurable_const.indicator hs
  have hFT : Measurable (F ∘ T) := hF.comp hφ_m
  have hcomp : (T ⁻¹' s).indicator (1 : bkRayleighCompactSubgroup × (ℝ × ℂ) → ℝ≥0∞) = F ∘ T := by
    funext p
    by_cases hp : T p ∈ s <;> simp [F, Function.comp_apply, hp]
  change (∫⁻ p, ((T ⁻¹' s).indicator 1) p ∂bkCHHKHaar.prod bkPMeas) = ∫⁻ p, F p ∂bkCHHKHaar.prod bkPMeas
  rw [hcomp, lintegral_prod _ hFT.aemeasurable, lintegral_prod _ hF.aemeasurable]
  have hinner (k : bkRayleighCompactSubgroup) :
      (∫⁻ p, (F ∘ T) (k, p) ∂bkPMeas) = ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ)) *
        ∫⁻ p, F (bkIwasawaK (g⁻¹ * k.val), p) ∂bkPMeas :=
    bkPMeas_lintegral_left_mul (bkIwasawaA_pos (g⁻¹ * k.val)) (bkIwasawaB (g⁻¹ * k.val))
      (F := fun p => F (bkIwasawaK (g⁻¹ * k.val), p))
      (hF.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  let Q := fun k : bkRayleighCompactSubgroup => ∫⁻ p, F (k, p) ∂bkPMeas
  have hF_m : Measurable Q := hF.lintegral_prod_right'
  let a := fun k : bkRayleighCompactSubgroup => ENNReal.ofReal (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ))
  let κ := fun k : bkRayleighCompactSubgroup => bkIwasawaK (g⁻¹ * k.val)
  have ha_m : Measurable a := ENNReal.measurable_ofReal.comp (hA_m.pow_const _)
  change (∫⁻ k, (a * (Q ∘ κ)) k ∂bkCHHKHaar) = ∫⁻ k, Q k ∂bkCHHKHaar
  rw [← lintegral_withDensity_eq_lintegral_mul _ ha_m (hF_m.comp hκ_m)]
  change (∫⁻ k, Q (κ k) ∂bkCHHKHaar.withDensity a) = _
  rw [← lintegral_map hF_m hκ_m, bkIwasawa_map_eq g]

private theorem bkLeftReg_kTypeProj_slice_bound {c : ℝ≥0} (hc : 0 < c) (hhaar : bkCHHHaar = c • bkIwasawaHaar)
    (k₀ : ℕ) (u : Lp ℂ 2 bkCHHHaar) (hid : bkKTypeProj bkLeftReg k₀ u = u) :
    ∀ᵐ kp ∂(bkCHHKHaar.prod bkPMeas),
      ‖u (bkIwasawaMap kp)‖ ≤ ((k₀ : ℝ) + 1) * Real.sqrt (∫ k : bkRayleighCompactSubgroup, ‖u (bkIwasawaMap (k, kp.2))‖ ^ 2 ∂bkCHHKHaar) := by
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hmp_iw : MeasurePreserving bkIwasawaMap (bkCHHKHaar.prod bkPMeas) bkIwasawaHaar := ⟨bkIwasawaMap_measurable, rfl⟩
  let uf : BKSpinGroup → ℂ := u
  have hae_iw : ∀ᵐ kp ∂(bkCHHKHaar.prod bkPMeas), uf (bkIwasawaMap kp) = ((k₀ : ℂ) + 1) *
      ∫ w : bkRayleighCompactSubgroup, (bkSU2Char k₀ w : ℂ) * uf (w⁻¹.val * bkIwasawaMap kp) ∂bkCHHKHaar := by
    have hae0 : uf =ᵐ[bkCHHHaar] fun x => ((k₀ : ℂ) + 1) * ∫ w, (bkSU2Char k₀ w : ℂ) * uf (w⁻¹.val * x) ∂bkCHHKHaar := by
      have := bkLeftReg_kTypeProj_coeFn k₀ u; rwa [hid] at this
    have h_ac : bkIwasawaHaar ≪ bkCHHHaar := by
      rw [hhaar]
      exact Measure.absolutelyContinuous_smul hc_ne
    exact hmp_iw.quasiMeasurePreserving.ae (h_ac.ae_le hae0)
  have hmem_iw : MemLp (fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) => uf (bkIwasawaMap kp)) 2 (bkCHHKHaar.prod bkPMeas) := by
    have hm0 : MemLp uf 2 (c • bkIwasawaHaar) :=
      Eq.mp (congrArg (fun μ => MemLp uf 2 μ) hhaar) (Lp.memLp u)
    have hm : MemLp uf 2 bkIwasawaHaar := by
      have h2 := hm0.eLpNorm_lt_top
      change eLpNorm uf 2 ((c : ℝ≥0∞) • bkIwasawaHaar) < ∞ at h2
      rw [eLpNorm_smul_measure_of_ne_zero hc_ne, smul_eq_mul] at h2
      rw [memLp_iff]
      by_contra hn
      rw [not_lt, top_le_iff] at hn
      have hcp : (c : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0∞).toReal) ≠ 0 := by
        simp [ENNReal.rpow_eq_zero_iff, hc_ne]
      rw [hn, ENNReal.mul_top hcp] at h2
      exact (lt_irrefl ∞) h2
    exact hm.comp_measurePreserving hmp_iw
  have hslice : ∀ᵐ p ∂bkPMeas, MemLp (fun k : bkRayleighCompactSubgroup => uf (bkIwasawaMap (k, p))) 2 bkCHHKHaar := by
    filter_upwards [hmem_iw.norm.integrable_sq.swap.prod_right_ae,
      aestronglyMeasurable_prod_left_ae (hmem_iw.aestronglyMeasurable.comp_measurePreserving Measure.measurePreserving_swap)] with p hsq haesm
    rw [memLp_iff, ← eLpNorm_norm]
    · exact (memLp_two_of_integrable_sq haesm.norm hsq).eLpNorm_lt_top
    · exact haesm
  filter_upwards [hae_iw, QuasiMeasurePreserving.ae MeasureTheory.measurePreserving_snd.quasiMeasurePreserving hslice] with kp heq hmem
  change ‖uf (bkIwasawaMap kp)‖ ≤ ((k₀ : ℝ) + 1) * Real.sqrt (∫ k, ‖uf (bkIwasawaMap (k, kp.2))‖ ^ 2 ∂bkCHHKHaar)
  rw [heq, show (fun w : bkRayleighCompactSubgroup => (bkSU2Char k₀ w : ℂ) * uf (w⁻¹.val * bkIwasawaMap kp)) =
      fun w => (bkSU2Char k₀ w : ℂ) * uf (bkIwasawaMap (w⁻¹ * kp.1, kp.2)) from funext fun w => by simp [bkIwasawaMap, Subgroup.coe_mul, mul_assoc]]
  exact bkSU2_isotypic_linfty_bound k₀ hmem kp.1

private theorem bkIwasawa_integral_eq {c : ℝ≥0} (hc : 0 < c) (hhaar : bkCHHHaar = c • bkIwasawaHaar)
    {F : BKSpinGroup → ℝ} (hF : Integrable F bkCHHHaar) :
    (∫ x, F x ∂bkCHHHaar) = (c : ℝ) * ∫ k, ∫ p, F (bkIwasawaMap (k, p)) ∂bkPMeas ∂bkCHHKHaar := by
  have hmp_iw : MeasurePreserving bkIwasawaMap (bkCHHKHaar.prod bkPMeas) bkIwasawaHaar := ⟨bkIwasawaMap_measurable, rfl⟩
  have hFiw : Integrable F bkIwasawaHaar := integrable_of_smul_measure hc (by rwa [← hhaar])
  have hcomp : Integrable (fun kp => F (bkIwasawaMap kp)) (bkCHHKHaar.prod bkPMeas) := hmp_iw.integrable_comp_of_integrable hFiw
  rw [hhaar, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]; congr 1
  rw [bkIwasawaHaar, integral_map bkIwasawaMap_measurable.aemeasurable (by rw [← bkIwasawaHaar]; exact hFiw.aestronglyMeasurable),
    integral_prod _ hcomp]

private theorem bkLeftReg_norm_iw {c : ℝ≥0} (hc : 0 < c) (hhaar : bkCHHHaar = c • bkIwasawaHaar)
    (u : Lp ℂ 2 bkCHHHaar) :
    Integrable (fun p : ℝ × ℂ => ∫ k : bkRayleighCompactSubgroup, ‖u (bkIwasawaMap (k, p))‖ ^ 2 ∂bkCHHKHaar) bkPMeas ∧
    (c : ℝ) * ∫ p, (∫ k : bkRayleighCompactSubgroup, ‖u (bkIwasawaMap (k, p))‖ ^ 2 ∂bkCHHKHaar) ∂bkPMeas = ‖u‖ ^ 2 := by
  have hmp_iw : MeasurePreserving bkIwasawaMap (bkCHHKHaar.prod bkPMeas) bkIwasawaHaar := ⟨bkIwasawaMap_measurable, rfl⟩
  have hsq : Integrable (fun x : BKSpinGroup => ‖u x‖ ^ 2) bkCHHHaar := (Lp.memLp u).norm.integrable_sq
  have hsq_iw : Integrable (fun kp => ‖u (bkIwasawaMap kp)‖ ^ 2) (bkCHHKHaar.prod bkPMeas) :=
    hmp_iw.integrable_comp_of_integrable (integrable_of_smul_measure hc
      (show Integrable (fun x : BKSpinGroup => ‖u x‖ ^ 2) (c • bkIwasawaHaar) by rwa [← hhaar]))
  have hnorm_eq : (∫ x, ‖u x‖ ^ 2 ∂bkCHHHaar) = ‖u‖ ^ 2 := by
    have h1 : ⟪u, u⟫_ℂ = ((∫ x, ‖u x‖ ^ 2 ∂bkCHHHaar : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow])
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using h1.symm)
  exact ⟨hsq_iw.integral_prod_right, by rw [integral_integral_swap (f := fun p k => ‖u (bkIwasawaMap (k, p))‖ ^ 2) hsq_iw.swap, ← bkIwasawa_integral_eq hc hhaar hsq, hnorm_eq]⟩

private theorem bkLeftReg_inner_cs {c : ℝ≥0} (hc : 0 < c) (hhaar : bkCHHHaar = c • bkIwasawaHaar)
    (m n : ℕ) (u₁ u₂ : Lp ℂ 2 bkCHHHaar) (g : BKSpinGroup) (k : bkRayleighCompactSubgroup) :
    (c : ℝ) * ∫ p : ℝ × ℂ,
      (((m : ℝ) + 1) * Real.sqrt (∫ w : bkRayleighCompactSubgroup, ‖u₁ (bkIwasawaMap (w, bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p))‖ ^ 2 ∂bkCHHKHaar)) *
      (((n : ℝ) + 1) * Real.sqrt (∫ w : bkRayleighCompactSubgroup, ‖u₂ (bkIwasawaMap (w, p))‖ ^ 2 ∂bkCHHKHaar)) ∂bkPMeas ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u₁‖ * ‖u₂‖ * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := by
  have hcR : 0 < (c : ℝ) := hc
  let H₁ : ℝ × ℂ → ℝ := fun p => Real.sqrt (∫ w : bkRayleighCompactSubgroup, ‖u₁ (bkIwasawaMap (w, p))‖ ^ 2 ∂bkCHHKHaar)
  let H₂ : ℝ × ℂ → ℝ := fun p => Real.sqrt (∫ w : bkRayleighCompactSubgroup, ‖u₂ (bkIwasawaMap (w, p))‖ ^ 2 ∂bkCHHKHaar)
  have h1i := bkLeftReg_norm_iw hc hhaar u₁; have h2i := bkLeftReg_norm_iw hc hhaar u₂
  have hH1_sq : Integrable (fun p => H₁ p ^ 2) bkPMeas :=
    h1i.1.congr (Filter.Eventually.of_forall fun _ => (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm)
  have hH2_sq : Integrable (fun p => H₂ p ^ 2) bkPMeas :=
    h2i.1.congr (Filter.Eventually.of_forall fun _ => (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm)
  have hH1_mem : MemLp H₁ 2 bkPMeas := memLp_two_of_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable h1i.1.aestronglyMeasurable) hH1_sq
  have hH2_mem : MemLp H₂ 2 bkPMeas := memLp_two_of_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable h2i.1.aestronglyMeasurable) hH2_sq
  have hshift := bkPMeas_shift_sq (bkIwasawaA_pos (g⁻¹ * k.val)) (bkIwasawaB (g⁻¹ * k.val)) hH1_mem.aestronglyMeasurable hH1_sq
  have h1m : MemLp (fun p => H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p)) 2 bkPMeas :=
    memLp_two_of_integrable_sq (hH1_mem.aestronglyMeasurable.comp_quasiMeasurePreserving (bkPMul_qmp (bkIwasawaA_pos _) _)) hshift.1
  have hcs := integral_mul_le_sqrt_mul_sqrt hshift.1 hH2_sq (h1m.integrable_mul hH2_mem)
  rw [hshift.2, Real.sqrt_mul (Real.rpow_nonneg (bkIwasawaA_pos _).le _),
    show Real.sqrt (bkIwasawaA (g⁻¹ * k.val) ^ (-4 : ℝ)) = bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (bkIwasawaA_pos _).le]; norm_num] at hcs
  have hfac : ∫ p, (((m : ℝ) + 1) * H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p)) * (((n : ℝ) + 1) * H₂ p) ∂bkPMeas =
      (((m : ℝ) + 1) * ((n : ℝ) + 1)) * ∫ p, H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p) * H₂ p ∂bkPMeas := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  have h1n : Real.sqrt (c * ∫ p, H₁ p ^ 2 ∂bkPMeas) = ‖u₁‖ := by
    simpa only [H₁, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h1i.2
  have h2n : Real.sqrt (c * ∫ p, H₂ p ^ 2 ∂bkPMeas) = ‖u₂‖ := by
    simpa only [H₂, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h2i.2
  have hc_sqrt : (c : ℝ) * (Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas) * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas)) = ‖u₁‖ * ‖u₂‖ := by
    rw [← h1n, ← h2n, Real.sqrt_mul hcR.le, Real.sqrt_mul hcR.le]
    calc (c : ℝ) * (Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas) * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas))
        = (Real.sqrt c ^ 2) * (Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas) * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas)) := by rw [Real.sq_sqrt hcR.le]
      _ = (Real.sqrt c * Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas)) * (Real.sqrt c * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas)) := by ring
  change (c : ℝ) * ∫ p, (((m : ℝ) + 1) * H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p)) * (((n : ℝ) + 1) * H₂ p) ∂bkPMeas ≤ _
  rw [hfac]
  calc (c : ℝ) * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) * ∫ p, H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p) * H₂ p ∂bkPMeas)
      ≤ (c : ℝ) * ((((m : ℝ) + 1) * ((n : ℝ) + 1)) * (bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) * Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas) * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas))) := by gcongr
    _ = ((m : ℝ) + 1) * ((n : ℝ) + 1) * ((c : ℝ) * (Real.sqrt (∫ p, H₁ p ^ 2 ∂bkPMeas) * Real.sqrt (∫ p, H₂ p ^ 2 ∂bkPMeas))) * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := by ring
    _ = ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u₁‖ * ‖u₂‖ * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ) := by rw [hc_sqrt]; ring

/-- **Cowling–Haagerup–Howe [18, Theorem 1] / Herz Majorization on `L²(SL₂(ℂ), bkCHHHaar)`**:
`‖⟪λ_G(g)(P_m h₁), P_n h₂⟫‖ ≤ (m + 1)(n + 1) ‖P_m h₁‖ ‖P_n h₂‖ Ξ(g)`. -/
theorem bkLeftReg_ktype_xi_bound (m n : ℕ) (h₁ h₂ : Lp ℂ 2 bkCHHHaar) (g : BKSpinGroup) :
    ‖⟪bkLeftReg.operator g (bkKTypeProj bkLeftReg m h₁), bkKTypeProj bkLeftReg n h₂⟫_ℂ‖ ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj bkLeftReg m h₁‖ * ‖bkKTypeProj bkLeftReg n h₂‖ * bkHarishChandraXi g := by
  set u₁ := bkKTypeProj bkLeftReg m h₁; set u₂ := bkKTypeProj bkLeftReg n h₂
  have hu₁_id : bkKTypeProj bkLeftReg m u₁ = u₁ := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hu₂_id : bkKTypeProj bkLeftReg n u₂ = u₂ := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  obtain ⟨c, hc_pos, hhaar⟩ := bkCHHHaar_eq_smul_iwasawaHaar; have hcR : 0 < (c : ℝ) := hc_pos
  have hmp_iw : MeasurePreserving bkIwasawaMap (bkCHHKHaar.prod bkPMeas) bkIwasawaHaar := ⟨bkIwasawaMap_measurable, rfl⟩
  let H₁ : ℝ × ℂ → ℝ := fun p => Real.sqrt (∫ k : bkRayleighCompactSubgroup, ‖u₁ (bkIwasawaMap (k, p))‖ ^ 2 ∂bkCHHKHaar)
  let H₂ : ℝ × ℂ → ℝ := fun p => Real.sqrt (∫ k : bkRayleighCompactSubgroup, ‖u₂ (bkIwasawaMap (k, p))‖ ^ 2 ∂bkCHHKHaar)
  have h1i := bkLeftReg_norm_iw hc_pos hhaar u₁; have h2i := bkLeftReg_norm_iw hc_pos hhaar u₂
  have hH1_mem : MemLp H₁ 2 bkPMeas := memLp_two_of_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable h1i.1.aestronglyMeasurable)
    (h1i.1.congr (Filter.Eventually.of_forall fun _ => (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm))
  have hH2_mem : MemLp H₂ 2 bkPMeas := memLp_two_of_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable h2i.1.aestronglyMeasurable)
    (h2i.1.congr (Filter.Eventually.of_forall fun _ => (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm))
  have hH1_shift_prod : Integrable (fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) =>
      H₁ (bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2) * H₂ kp.2) (bkCHHKHaar.prod bkPMeas) :=
    ((hH1_mem.comp_measurePreserving MeasureTheory.measurePreserving_snd).comp_measurePreserving (bkIwasawaShift_mp g)).integrable_mul
      (hH2_mem.comp_measurePreserving MeasureTheory.measurePreserving_snd)
  have hL2_inner : ‖⟪bkLeftReg.operator g u₁, u₂⟫_ℂ‖ ≤
      (c : ℝ) * ∫ k : bkRayleighCompactSubgroup, ∫ p : ℝ × ℂ,
        (((m : ℝ) + 1) * H₁ (bkPMul (bkIwasawaA (g⁻¹ * k.val), bkIwasawaB (g⁻¹ * k.val)) p)) *
        (((n : ℝ) + 1) * H₂ p) ∂bkPMeas ∂bkCHHKHaar := by
    have hnorm_int : Integrable (fun x : BKSpinGroup => ‖inner ℂ (bkLeftReg.operator g u₁ x) (u₂ x)‖) bkCHHHaar :=
      ((Lp.memLp (bkLeftReg.operator g u₁)).integrable_mul (Lp.memLp u₂)).norm.congr
        (Filter.Eventually.of_forall fun x => by simp [RCLike.inner_apply, mul_comm])
    have hae_g : (fun x : BKSpinGroup => ‖inner ℂ (bkLeftReg.operator g u₁ x) (u₂ x)‖) =ᵐ[bkCHHHaar]
        fun x => ‖u₁ (g⁻¹ * x)‖ * ‖u₂ x‖ := by
      have hdef : bkLeftReg.operator g u₁ = bkCHHHaar.leftRegular ℂ ℂ 2 g u₁ := rfl
      filter_upwards [bkCHHHaar.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 2 g u₁] with x hx
      rw [hdef, hx, RCLike.inner_apply, norm_mul, Complex.norm_conj, mul_comm]
    have h1 : ‖⟪bkLeftReg.operator g u₁, u₂⟫_ℂ‖ ≤ (c : ℝ) * ∫ k, ∫ p, ‖u₁ (g⁻¹ * bkIwasawaMap (k, p))‖ * ‖u₂ (bkIwasawaMap (k, p))‖ ∂bkPMeas ∂bkCHHKHaar := by
      rw [L2.inner_def]; refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [integral_congr_ae hae_g, bkIwasawa_integral_eq hc_pos hhaar (hnorm_int.congr hae_g)]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hcR.le)
    have hLHS_iw : Integrable (fun x => ‖u₁ (g⁻¹ * x)‖ * ‖u₂ x‖) bkIwasawaHaar :=
      integrable_of_smul_measure hc_pos (by rw [← hhaar]; exact hnorm_int.congr hae_g)
    have hLHS_i : Integrable (fun kp => ‖u₁ (g⁻¹ * bkIwasawaMap kp)‖ * ‖u₂ (bkIwasawaMap kp)‖) (bkCHHKHaar.prod bkPMeas) :=
      hmp_iw.integrable_comp_of_integrable hLHS_iw
    have hRHS_i : Integrable (fun kp : bkRayleighCompactSubgroup × (ℝ × ℂ) =>
        (((m : ℝ) + 1) * H₁ (bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2)) * (((n : ℝ) + 1) * H₂ kp.2)) (bkCHHKHaar.prod bkPMeas) :=
      (hH1_shift_prod.const_mul (((m : ℝ) + 1) * ((n : ℝ) + 1))).congr (Filter.Eventually.of_forall fun _ => by ring)
    rw [← integral_prod _ hLHS_i, ← integral_prod _ hRHS_i]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hRHS_i ?_
    filter_upwards [QuasiMeasurePreserving.ae (bkIwasawaShift_mp g).quasiMeasurePreserving (bkLeftReg_kTypeProj_slice_bound hc_pos hhaar m u₁ hu₁_id),
      bkLeftReg_kTypeProj_slice_bound hc_pos hhaar n u₂ hu₂_id,
      QuasiMeasurePreserving.ae MeasureTheory.measurePreserving_snd.quasiMeasurePreserving bkPMeas_ae_pos] with kp h1' h2' hpos
    have hg_iw : g⁻¹ * bkIwasawaMap kp = bkIwasawaMap (bkIwasawaK (g⁻¹ * kp.1.val),
        bkPMul (bkIwasawaA (g⁻¹ * kp.1.val), bkIwasawaB (g⁻¹ * kp.1.val)) kp.2) := by
      unfold bkIwasawaMap bkPMul
      conv_lhs => rw [← mul_assoc, bkIwasawa_decomp (g⁻¹ * kp.1.val), mul_assoc, bkUpperP_mul_raw (bkIwasawaA_pos _) hpos]
    rw [hg_iw]; exact mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
  refine hL2_inner.trans ?_
  rw [← integral_const_mul]
  have hint_xi : Integrable (fun k : bkRayleighCompactSubgroup =>
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u₁‖ * ‖u₂‖ * bkIwasawaA (g⁻¹ * k.val) ^ (-2 : ℝ)) bkCHHKHaar :=
    (((bkIwasawaA_continuous.comp (continuous_const.mul continuous_subtype_val)).rpow_const
      fun _ => Or.inl (bkIwasawaA_pos _).ne').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun k =>
      mul_nonneg hcR.le (integral_nonneg fun _ => by positivity)) hint_xi
      (Filter.Eventually.of_forall fun k => bkLeftReg_inner_cs hc_pos hhaar m n u₁ u₂ g k)).trans_eq ?_
  rw [integral_const_mul, bkIwasawa_xi_integral g]

end RegularHerzMajorization

/-! ## Section 4: `C_c(SL₂(ℂ))` Integrated Representation and CHH Transfer Theorems -/

section CHHTransfer

/-- Continuous compactly supported complex test functions on `SL₂(ℂ)`. -/
structure BKTestFun where
  toFun : BKSpinGroup → ℂ
  continuous' : Continuous toFun
  compact' : HasCompactSupport toFun

instance : CoeFun BKTestFun (fun _ => BKSpinGroup → ℂ) := ⟨BKTestFun.toFun⟩

private theorem BKTestFun.integrable (f : BKTestFun) : Integrable f bkCHHHaar :=
  f.continuous'.integrable_of_hasCompactSupport f.compact'

private theorem bkIntRep_integrable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (f : BKTestFun) (v : V) :
    Integrable (fun g => f g • ρ.operator g v) bkCHHHaar :=
  (f.continuous'.smul (ρ.strong_continuous v)).integrable_of_hasCompactSupport f.compact'.smul_right

/-- Integrated representation `ρ(f) v = ∫_G f(g) ρ(g) v dμ_G` for `f ∈ C_c(SL₂(ℂ))`. -/
def bkIntRep {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (f : BKTestFun) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ g, f g • ρ.operator g v ∂bkCHHHaar
      map_add' := fun u w => by
        simp only [map_add, smul_add, integral_add (bkIntRep_integrable ρ f u) (bkIntRep_integrable ρ f w)]
      map_smul' := fun c u => by simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (∫ g, ‖f g‖ ∂bkCHHHaar) fun v => by
      change ‖∫ g, f g • ρ.operator g v ∂bkCHHHaar‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [show (fun g => ‖f g • ρ.operator g v‖) = fun g => ‖f g‖ * ‖v‖ from funext fun g => by rw [norm_smul, (ρ.operator g).norm_map],
        integral_mul_const]

/-- Bi-`K`-isotypic projection `f_{n, m}(x) = (n+1)(m+1) ∫_K ∫_K χ_n(k₁) χ_m(k₂) f(k₁⁻¹ x k₂⁻¹) dk₁ dk₂`. -/
def BKTestFun.kProj (n m : ℕ) (f : BKTestFun) : BKTestFun where
  toFun x := ((n : ℂ) + 1) * ((m : ℂ) + 1) *
    ∫ k₁ : bkRayleighCompactSubgroup, ∫ k₂ : bkRayleighCompactSubgroup,
      (bkSU2Char n k₁ : ℂ) * (bkSU2Char m k₂ : ℂ) * f (k₁⁻¹.val * x * k₂⁻¹.val) ∂bkCHHKHaar ∂bkCHHKHaar
  continuous' := by
    obtain ⟨M, hM⟩ := f.compact'.exists_bound_of_continuous f.continuous'
    have hinner : Continuous (fun p : BKSpinGroup × bkRayleighCompactSubgroup =>
        ∫ k₂ : bkRayleighCompactSubgroup, (bkSU2Char n p.2 : ℂ) * (bkSU2Char m k₂ : ℂ) * f (p.2⁻¹.val * p.1 * k₂⁻¹.val) ∂bkCHHKHaar) :=
      continuous_of_dominated (bound := fun _ => ((n : ℝ) + 1) * ((m : ℝ) + 1) * M)
        (fun p => ((((bkCHHSU2Char_continuous n).comp continuous_const).mul (bkCHHSU2Char_continuous m)).mul
          (f.continuous'.comp ((continuous_const.mul continuous_const).mul (continuous_subtype_val.comp continuous_inv)))).aestronglyMeasurable)
        (fun p => Filter.Eventually.of_forall fun k₂ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul (bkCHHSU2Char_abs_le n p.2) (bkCHHSU2Char_abs_le m k₂) (abs_nonneg _) (by positivity)) (hM _) (norm_nonneg _) (by positivity))
        (integrable_const _) (Filter.Eventually.of_forall fun k₂ =>
          (((bkCHHSU2Char_continuous n).comp continuous_snd).mul continuous_const).mul
            (f.continuous'.comp (((continuous_subtype_val.comp (continuous_inv.comp continuous_snd)).mul continuous_fst).mul continuous_const)))
    refine continuous_const.mul (continuous_of_dominated (bound := fun _ => ((n : ℝ) + 1) * ((m : ℝ) + 1) * M)
      (fun x => (hinner.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun k₁ =>
        (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun k₂ => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (mul_le_mul (bkCHHSU2Char_abs_le n k₁) (bkCHHSU2Char_abs_le m k₂) (abs_nonneg _) (by positivity)) (hM _) (norm_nonneg _) (by positivity))).trans_eq
          (by simp [Measure.real, measure_univ]))
      (integrable_const _) (Filter.Eventually.of_forall fun k₁ => hinner.comp (continuous_id.prodMk continuous_const)))
  compact' := by
    let S : Set BKSpinGroup := (fun q : bkRayleighCompactSubgroup × BKSpinGroup × bkRayleighCompactSubgroup =>
      q.1.val * q.2.1 * q.2.2.val) '' (Set.univ ×ˢ (tsupport f ×ˢ Set.univ))
    have hSc : IsCompact S := (isCompact_univ.prod (f.compact'.prod isCompact_univ)).image
      (((continuous_subtype_val.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    refine HasCompactSupport.of_support_subset_isCompact hSc fun x hx => ?_
    by_contra hnot; apply hx
    have hz : ∀ k₁ k₂ : bkRayleighCompactSubgroup, f (k₁⁻¹.val * x * k₂⁻¹.val) = 0 := fun k₁ k₂ =>
      image_eq_zero_of_notMem_tsupport fun hm =>
        hnot ⟨(k₁, k₁⁻¹.val * x * k₂⁻¹.val, k₂), ⟨Set.mem_univ _, hm, Set.mem_univ _⟩, by dsimp only; simp [mul_assoc]⟩
    simp only [hz, mul_zero, integral_zero]

private theorem bkIntRep_kProj_inner {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n m : ℕ) (f : BKTestFun) (v w : V) :
    ⟪bkIntRep ρ (f.kProj n m) v, w⟫_ℂ = ∫ g, (starRingEnd ℂ) (f g) * ⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ n w⟫_ℂ ∂bkCHHHaar := by
  have h1 : ⟪bkIntRep ρ (f.kProj n m) v, w⟫_ℂ = ∫ x, (starRingEnd ℂ) (f.kProj n m x) * ⟪ρ.operator x v, w⟫_ℂ ∂bkCHHHaar := by
    change ⟪∫ x, f.kProj n m x • ρ.operator x v ∂bkCHHHaar, w⟫_ℂ = _
    rw [← inner_conj_symm, ← integral_inner (bkIntRep_integrable ρ (f.kProj n m) v) w, ← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [inner_conj_symm, inner_smul_left])
  rw [h1]
  let S : Set BKSpinGroup := (fun q : bkRayleighCompactSubgroup × BKSpinGroup × bkRayleighCompactSubgroup =>
    q.1.val * q.2.1 * q.2.2.val) '' (Set.univ ×ˢ (tsupport f ×ˢ Set.univ))
  have hSc : IsCompact S := (isCompact_univ.prod (f.compact'.prod isCompact_univ)).image
    (((continuous_subtype_val.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hF_int : Integrable (fun q : BKSpinGroup × (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) =>
      ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n q.2.1 : ℂ) * (bkSU2Char m q.2.2 : ℂ) *
        (starRingEnd ℂ) (f (q.2.1⁻¹.val * q.1 * q.2.2⁻¹.val)) * ⟪ρ.operator q.1 v, w⟫_ℂ) (bkCHHHaar.prod (bkCHHKHaar.prod bkCHHKHaar)) :=
    (((((continuous_const.mul ((bkCHHSU2Char_continuous n).comp (continuous_fst.comp continuous_snd))).mul
      ((bkCHHSU2Char_continuous m).comp (continuous_snd.comp continuous_snd))).mul
      ((Complex.conjCLE.continuous.comp f.continuous').comp (((continuous_subtype_val.comp (continuous_inv.comp (continuous_fst.comp continuous_snd))).mul
        continuous_fst).mul (continuous_subtype_val.comp (continuous_inv.comp (continuous_snd.comp continuous_snd)))))).mul
      (((ρ.strong_continuous v).comp continuous_fst).inner continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hSc.prod (isCompact_univ.prod isCompact_univ)) fun q hq => ⟨by
        by_contra hn; apply hq
        have h0 : f (q.2.1⁻¹.val * q.1 * q.2.2⁻¹.val) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
          hn ⟨(q.2.1, q.2.1⁻¹.val * q.1 * q.2.2⁻¹.val, q.2.2), ⟨Set.mem_univ _, hm, Set.mem_univ _⟩, by dsimp only; simp [mul_assoc]⟩
        simp at h0; simp [h0], Set.mem_univ _, Set.mem_univ _⟩)
  have hlhs : (∫ x, (starRingEnd ℂ) (f.kProj n m x) * ⟪ρ.operator x v, w⟫_ℂ ∂bkCHHHaar) =
      ∫ x, ∫ k : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
        ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k.1 : ℂ) * (bkSU2Char m k.2 : ℂ) *
          (starRingEnd ℂ) (f (k.1⁻¹.val * x * k.2⁻¹.val)) * ⟪ρ.operator x v, w⟫_ℂ ∂(bkCHHKHaar.prod bkCHHKHaar) ∂bkCHHHaar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [BKTestFun.kProj]
    have hi : Integrable (fun k : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
        ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k.1 : ℂ) * (bkSU2Char m k.2 : ℂ) *
          (starRingEnd ℂ) (f (k.1⁻¹.val * x * k.2⁻¹.val)) * ⟪ρ.operator x v, w⟫_ℂ) (bkCHHKHaar.prod bkCHHKHaar) :=
      (((((continuous_const.mul ((bkCHHSU2Char_continuous n).comp continuous_fst)).mul ((bkCHHSU2Char_continuous m).comp continuous_snd)).mul
        ((Complex.conjCLE.continuous.comp f.continuous').comp (((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).mul continuous_const).mul
          (continuous_subtype_val.comp (continuous_inv.comp continuous_snd)))))).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [map_mul, map_add, map_natCast, map_one, ← integral_conj, Complex.conj_ofReal]
    rw [integral_prod _ hi, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k₂ => by dsimp only; ring)
  rw [hlhs, integral_integral_swap hF_int]
  have hshift (k : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) :
      (∫ x, ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k.1 : ℂ) * (bkSU2Char m k.2 : ℂ) *
        (starRingEnd ℂ) (f (k.1⁻¹.val * x * k.2⁻¹.val)) * ⟪ρ.operator x v, w⟫_ℂ ∂bkCHHHaar) =
      ∫ g, ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k.1 : ℂ) * (bkSU2Char m k.2 : ℂ) *
        (starRingEnd ℂ) (f g) * ⟪ρ.operator (k.1.val * g * k.2.val) v, w⟫_ℂ ∂bkCHHHaar := by
    rw [← MeasureTheory.integral_mul_left_eq_self (μ := bkCHHHaar) _ k.1.val,
      ← MeasureTheory.integral_mul_right_eq_self (μ := bkCHHHaar) _ k.2.val]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; simp [mul_assoc])
  simp_rw [hshift]
  have hF2 : Integrable (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × BKSpinGroup =>
      ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n q.1.1 : ℂ) * (bkSU2Char m q.1.2 : ℂ) *
        (starRingEnd ℂ) (f q.2) * ⟪ρ.operator (q.1.1.val * q.2 * q.1.2.val) v, w⟫_ℂ) ((bkCHHKHaar.prod bkCHHKHaar).prod bkCHHHaar) :=
    (((((continuous_const.mul ((bkCHHSU2Char_continuous n).comp (continuous_fst.comp continuous_fst))).mul
      ((bkCHHSU2Char_continuous m).comp (continuous_snd.comp continuous_fst))).mul ((Complex.conjCLE.continuous.comp f.continuous').comp continuous_snd)).mul
      (((ρ.strong_continuous v).comp (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul continuous_snd).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).inner continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ((isCompact_univ.prod isCompact_univ).prod f.compact') fun q hq =>
        ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, by by_contra hn; apply hq; simp [image_eq_zero_of_notMem_tsupport hn]⟩)
  rw [integral_integral_swap hF2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only
  have hi2 : Integrable (fun k : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k.1 : ℂ) * (bkSU2Char m k.2 : ℂ) *
        (starRingEnd ℂ) (f g) * ⟪ρ.operator (k.1.val * g * k.2.val) v, w⟫_ℂ) (bkCHHKHaar.prod bkCHHKHaar) :=
    (((((continuous_const.mul ((bkCHHSU2Char_continuous n).comp continuous_fst)).mul ((bkCHHSU2Char_continuous m).comp continuous_snd)).mul
      continuous_const).mul (((ρ.strong_continuous v).comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd))).inner continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi2]
  have hinner_k (k₁ : bkRayleighCompactSubgroup) :
      (∫ k₂, ((n : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char n k₁ : ℂ) * (bkSU2Char m k₂ : ℂ) *
        (starRingEnd ℂ) (f g) * ⟪ρ.operator (k₁.val * g * k₂.val) v, w⟫_ℂ ∂bkCHHKHaar) =
      (starRingEnd ℂ) (f g) * (((n : ℂ) + 1) * (bkSU2Char n k₁ : ℂ) * ⟪ρ.operator (k₁.val * g) (bkKTypeProj ρ m v), w⟫_ℂ) := by
    rw [bkUnitaryAction_inner_inv, bkKTypeProj_inner, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k₂ => by dsimp only; rw [ρ.map_mul, bkUnitaryAction_inner_inv]; ring)
  simp_rw [hinner_k, integral_const_mul]; congr 1
  rw [← bkKTypeProj_selfAdjoint, bkKTypeProj_inner, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k₁ => by
    dsimp only
    rw [ρ.map_mul]
    ring)

private theorem bkHarishChandraXi_continuous : Continuous bkHarishChandraXi := by
  have hT : Continuous bkCartanT := by
    have hf : Continuous bkFrobenius := by
      unfold bkFrobenius; apply Continuous.sqrt
      have hsum : ∀ (i j : Fin 2), Continuous (fun g : BKSpinGroup => ‖(g : BisectorMatrix) i j‖ ^ 2) := fun i j =>
        (((continuous_apply_apply i j).comp (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous).norm).pow 2
      simp only [Fin.sum_univ_two]; exact ((hsum 0 0).add (hsum 0 1)).add ((hsum 1 0).add (hsum 1 1))
    have hz : Continuous bkCartanZ := (hf.pow 2).div_const 2
    exact Continuous.log (hz.add ((hz.pow 2).sub continuous_const).sqrt) fun g => by
      linarith [one_le_bkCartanZ g, Real.sqrt_nonneg (bkCartanZ g ^ 2 - 1)]
  have h1d : Continuous (fun t : ℝ => if t = 0 then (1 : ℝ) else t / Real.sinh t) := by
    rw [continuous_iff_continuousAt]; intro t₀
    by_cases ht₀ : t₀ = 0
    · subst ht₀
      have hslope : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        simpa [Real.sinh_zero, slope_def_field, Real.cosh_zero, div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      have hinv : Tendsto (fun t : ℝ => t / Real.sinh t) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
        have := hslope.inv₀ one_ne_zero; simp only [inv_one] at this; exact this.congr fun t => by rw [inv_div]
      rw [continuousAt_iff_punctured_nhds, ite_eq_left rfl]
      exact hinv.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        exact (ite_eq_right ht').symm)
    · have hne : Real.sinh t₀ ≠ 0 := fun h0 => ht₀ (Real.sinh_strictMono.injective (by simpa [Real.sinh_zero] using h0))
      exact (continuousAt_id.div Real.continuous_sinh.continuousAt hne).congr
        (by filter_upwards [isOpen_ne.mem_nhds ht₀] with t ht; simp [ht])
  exact h1d.comp hT

private theorem bkIntRep_leftReg_kProj_norm_le (n m : ℕ) (f : BKTestFun) :
    ‖bkIntRep bkLeftReg (f.kProj n m)‖ ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ∫ g, ‖f g‖ * bkHarishChandraXi g ∂bkCHHHaar := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    (integral_nonneg fun g => mul_nonneg (norm_nonneg _) (bkHarishChandraXi_pos g).le)) fun h₁ => ?_
  by_cases h0 : bkIntRep bkLeftReg (f.kProj n m) h₁ = 0
  · simp [h0]; exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun g => mul_nonneg (norm_nonneg _) (bkHarishChandraXi_pos g).le)) (norm_nonneg h₁)
  have hpos : 0 < ‖bkIntRep bkLeftReg (f.kProj n m) h₁‖ := norm_pos_iff.mpr h0
  let h₂ := bkIntRep bkLeftReg (f.kProj n m) h₁
  have hsq : ‖h₂‖ ^ 2 ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1) * ∫ g, ‖f g‖ * bkHarishChandraXi g ∂bkCHHHaar) * ‖h₁‖ * ‖h₂‖ := by
    have hin : ‖⟪h₂, h₂⟫_ℂ‖ = ‖h₂‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖((‖h₂‖ : ℝ) : ℂ) ^ 2‖ = _
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [← hin, bkIntRep_kProj_inner]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (((f.continuous'.norm.mul bkHarishChandraXi_continuous).integrable_of_hasCompactSupport
        ((f.compact'.comp_left norm_zero).mul_right)).const_mul (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖h₁‖ * ‖h₂‖))
      (Filter.Eventually.of_forall fun g => ?_)).trans_eq ?_)
    · dsimp only
      rw [norm_mul, Complex.norm_conj]
      calc ‖f g‖ * ‖⟪bkLeftReg.operator g (bkKTypeProj bkLeftReg m h₁), bkKTypeProj bkLeftReg n h₂⟫_ℂ‖
          ≤ ‖f g‖ * (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj bkLeftReg m h₁‖ * ‖bkKTypeProj bkLeftReg n h₂‖ * bkHarishChandraXi g) :=
            mul_le_mul_of_nonneg_left (bkLeftReg_ktype_xi_bound m n h₁ h₂ g) (norm_nonneg _)
        _ ≤ ‖f g‖ * (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖h₁‖ * ‖h₂‖ * bkHarishChandraXi g) := by
            gcongr
            · exact (bkHarishChandraXi_pos g).le
            · exact bkKTypeProj_norm_le bkLeftReg m h₁
            · exact bkKTypeProj_norm_le bkLeftReg n h₂
        _ = (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖h₁‖ * ‖h₂‖) * (‖f g‖ * bkHarishChandraXi g) := by ring
    · rw [integral_const_mul]; simp only [Pi.mul_apply]; ring
  nlinarith

open scoped Matrix.Norms.Elementwise in
private theorem bk_pointwise_le_of_testFun_integral_le {φ : BKSpinGroup → ℂ} {ψ : BKSpinGroup → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hbd : ∀ f : BKTestFun, (∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) →
      ‖∫ g, f g * φ g ∂bkCHHHaar‖ ≤ ∫ g, ‖f g‖ * ψ g ∂bkCHHHaar) (g₀ : BKSpinGroup) :
    ‖φ g₀‖ ≤ ψ g₀ := by
  by_contra hlt; push Not at hlt
  set ε := (‖φ g₀‖ - ψ g₀) / 3; have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds g₀
  have hφ_near : {g | ‖φ g - φ g₀‖ < ε} ∈ 𝓝 g₀ := by
    change ∀ᶠ g in 𝓝 g₀, ‖φ g - φ g₀‖ < ε
    simpa only [Metric.ball, dist_eq_norm, Set.preimage_ofPred_eq]
      using hφ.continuousAt.eventually (Metric.ball_mem_nhds (φ g₀) hε)
  have hψ_near : {g | |ψ g - ψ g₀| < ε} ∈ 𝓝 g₀ := by
    change ∀ᶠ g in 𝓝 g₀, |ψ g - ψ g₀| < ε
    simpa only [Metric.ball, Real.dist_eq, Set.preimage_ofPred_eq]
      using hψ.continuousAt.eventually (Metric.ball_mem_nhds (ψ g₀) hε)
  obtain ⟨U, hUsub, hUo, hg₀U⟩ := mem_nhds_iff.mp (Filter.inter_mem hKnhds (Filter.inter_mem hφ_near hψ_near))
  have hmet : Continuous (fun g : BKSpinGroup => ‖(g : BisectorMatrix) - (g₀ : BisectorMatrix)‖) :=
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.sub continuous_const).norm
  have hball : ∃ δ > 0, {g : BKSpinGroup | ‖(g : BisectorMatrix) - (g₀ : BisectorMatrix)‖ < δ} ⊆ U := by
    obtain ⟨V, hVo, hVpre⟩ := (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.isInducing.isOpen_iff.mp hUo
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hVo (g₀ : BisectorMatrix) (by change g₀ ∈ Subtype.val ⁻¹' V; rwa [hVpre])
    exact ⟨δ, hδ, fun g hg => by rw [← hVpre]; exact hsub (by simpa [Metric.mem_ball, dist_eq_norm] using hg)⟩
  obtain ⟨δ, hδ, hδsub⟩ := hball
  let raw : BKSpinGroup → ℝ := fun g => max 0 (1 - ‖(g : BisectorMatrix) - (g₀ : BisectorMatrix)‖ / δ)
  have hraw_c : Continuous raw := continuous_const.max (continuous_const.sub (hmet.div_const δ))
  have hraw_supp : Function.support raw ⊆ U := fun g hg => hδsub (by
    by_contra hge; apply hg; dsimp only [raw]; rw [max_eq_left]; have := (one_le_div hδ).mpr (not_lt.mp hge); linarith)
  have hraw_comp : HasCompactSupport raw := HasCompactSupport.of_support_subset_isCompact hKcomp (hraw_supp.trans fun g hg => (hUsub hg).1)
  have hraw_pos : 0 < ∫ g, raw g ∂bkCHHHaar := by
    have hraw_nn (g : BKSpinGroup) : 0 ≤ raw g := le_max_left _ _
    exact (integral_pos_iff_support_of_nonneg hraw_nn (hraw_c.integrable_of_hasCompactSupport hraw_comp)).mpr
      ((isOpen_ne_fun hraw_c continuous_const).measure_pos bkCHHHaar ⟨g₀, by simp [raw]⟩)
  let f : BKTestFun :=
    { toFun := fun g => (((∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g : ℝ) : ℂ)
      continuous' := Complex.continuous_ofReal.comp (continuous_const.mul hraw_c)
      compact' := (hraw_comp.mul_left).comp_left Complex.ofReal_zero }
  have hf_int : (∫ g, f g ∂bkCHHHaar) = 1 := by
    change (∫ g, (((∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g : ℝ) : ℂ) ∂bkCHHHaar) = 1
    rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hraw_pos.ne', Complex.ofReal_one]
  have hf_nn (g : BKSpinGroup) : 0 ≤ (f g).re ∧ (f g).im = 0 := ⟨mul_nonneg (inv_nonneg.mpr hraw_pos.le) (le_max_left _ _), rfl⟩
  have hf_norm (g : BKSpinGroup) : ‖f g‖ = (∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g := by
    change ‖(((∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g : ℝ) : ℂ)‖ = _
    have hnn : 0 ≤ (∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g := (hf_nn g).1
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  have hf_nint : (∫ g, ‖f g‖ ∂bkCHHHaar) = 1 := by simp_rw [hf_norm, integral_const_mul, inv_mul_cancel₀ hraw_pos.ne']
  have h1 := hbd f hf_nn
  have hφ_err : ‖∫ g, f g * φ g ∂bkCHHHaar - φ g₀‖ ≤ ε := by
    have heq : (∫ g, f g * φ g ∂bkCHHHaar) - φ g₀ = ∫ g, f g * (φ g - φ g₀) ∂bkCHHHaar := by
      have hfi : Integrable (fun g => f g * φ g) bkCHHHaar :=
        (f.continuous'.mul hφ).integrable_of_hasCompactSupport f.compact'.mul_right
      simp only [mul_sub]
      rw [integral_sub hfi (f.integrable.mul_const (φ g₀)), integral_mul_const, hf_int, one_mul]
    rw [heq]; refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (f.integrable.norm.mul_const ε) (Filter.Eventually.of_forall fun g => ?_)).trans_eq (by rw [integral_mul_const, hf_nint, one_mul]))
    dsimp only
    rw [norm_mul]; by_cases hrg : raw g = 0
    · have hf0 : f g = 0 := by change (((∫ x, raw x ∂bkCHHHaar)⁻¹ * raw g : ℝ) : ℂ) = 0; simp [hrg]
      simp [hf0]
    · have hlt : ‖φ g - φ g₀‖ < ε := (hUsub (hraw_supp hrg)).2.1
      exact mul_le_mul_of_nonneg_left hlt.le (norm_nonneg _)
  have hψ_err : (∫ g, ‖f g‖ * ψ g ∂bkCHHHaar) ≤ ψ g₀ + ε := by
    refine (integral_mono ((f.continuous'.norm.mul hψ).integrable_of_hasCompactSupport ((f.compact'.comp_left norm_zero).mul_right))
      (f.integrable.norm.mul_const (ψ g₀ + ε)) fun g => ?_).trans_eq (by rw [integral_mul_const, hf_nint, one_mul])
    by_cases hrg : raw g = 0
    · simp [hf_norm, hrg]
    · have habs : |ψ g - ψ g₀| < ε := (hUsub (hraw_supp hrg)).2.2
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_sub_lt_iff.mp habs).1]) (norm_nonneg _)
  have htri := norm_sub_norm_le (φ g₀) (∫ g, f g * φ g ∂bkCHHHaar); rw [norm_sub_rev] at htri; dsimp [ε] at hφ_err hψ_err; linarith

/-- **Cowling–Haagerup–Howe [18, Theorem 1] (`C*`-norm transfer)**:
if `‖ρ(f)‖ ≤ ‖λ_G(f)‖` for every `f ∈ C_c(SL₂(ℂ))`, then every `K`-isotypic matrix coefficient
of `ρ` satisfies the sharp `Ξ`-bound with constant `1`. -/
theorem bk_ktype_xi_bound_of_cstar_le_reg {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (htemp : ∀ f : BKTestFun, ‖bkIntRep ρ f‖ ≤ ‖bkIntRep bkLeftReg f‖)
    (m n : ℕ) (v w : V) (g : BKSpinGroup) :
    ‖⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ n w⟫_ℂ‖ ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ n w‖ * bkHarishChandraXi g := by
  set u := bkKTypeProj ρ m v; set y := bkKTypeProj ρ n w
  have hu : bkKTypeProj ρ m u = u := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hy : bkKTypeProj ρ n y = y := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  refine bk_pointwise_le_of_testFun_integral_le ((ρ.strong_continuous u).inner continuous_const)
    (continuous_const.mul bkHarishChandraXi_continuous) (fun f hf => ?_) g
  rw [show (∫ x, f x * ⟪ρ.operator x u, y⟫_ℂ ∂bkCHHHaar) = ⟪bkIntRep ρ (f.kProj n m) u, y⟫_ℂ by
    rw [bkIntRep_kProj_inner, hu, hy]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : (starRingEnd ℂ) (f x) = f x := by
      apply Complex.ext <;> simp [(hf x).2]
    simp [hx]]
  calc ‖⟪bkIntRep ρ (f.kProj n m) u, y⟫_ℂ‖ ≤ ‖bkIntRep ρ (f.kProj n m) u‖ * ‖y‖ := norm_inner_le_norm _ _
    _ ≤ (‖bkIntRep ρ (f.kProj n m)‖ * ‖u‖) * ‖y‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (‖bkIntRep bkLeftReg (f.kProj n m)‖ * ‖u‖) * ‖y‖ := by gcongr; exact htemp _
    _ ≤ ((((m : ℝ) + 1) * ((n : ℝ) + 1) * ∫ x, ‖f x‖ * bkHarishChandraXi x ∂bkCHHHaar) * ‖u‖) * ‖y‖ := by gcongr; exact bkIntRep_leftReg_kProj_norm_le n m f
    _ = ∫ x, ‖f x‖ * (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u‖ * ‖y‖ * bkHarishChandraXi x) ∂bkCHHHaar := by
        rw [show ((((m : ℝ) + 1) * ((n : ℝ) + 1) * ∫ x, ‖f x‖ * bkHarishChandraXi x ∂bkCHHHaar) * ‖u‖) * ‖y‖ =
          (((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖u‖ * ‖y‖) * ∫ x, ‖f x‖ * bkHarishChandraXi x ∂bkCHHHaar by ring, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

/-- Fell weak containment `ρ ≺ λ_G`. -/
def BKWeaklyContainedInReg {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) : Prop :=
  ∀ (v : V) (K : Set BKSpinGroup), IsCompact K → ∀ ε > 0,
    ∃ (N : ℕ) (h : Fin N → Lp ℂ 2 bkCHHHaar),
      ∀ g ∈ K, ‖⟪ρ.operator g v, v⟫_ℂ - ∑ i, ⟪bkLeftReg.operator g (h i), h i⟫_ℂ‖ < ε

/-- Fell weak containment in tempered principal series `{bkPrincipalSeries ν : ν ∈ ℝ}`. -/
def BKWeaklyContainedInPrincipalSeries {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) : Prop :=
  ∀ (v : V) (K : Set BKSpinGroup), IsCompact K → ∀ ε > 0,
    ∃ (N : ℕ) (ν : Fin N → ℝ) (h : Fin N → Lp ℂ 2 bkCHHKHaar),
      ∀ g ∈ K, ‖⟪ρ.operator g v, v⟫_ℂ - ∑ i, ⟪(bkPrincipalSeries (ν i)).operator g (h i), h i⟫_ℂ‖ < ε

private def bkDoubleKAvg (p q : ℕ) (F : BKSpinGroup → ℂ) (y : BKSpinGroup) : ℂ :=
  ((p : ℂ) + 1) * ((q : ℂ) + 1) * ∫ k₁ : bkRayleighCompactSubgroup, ∫ k₂ : bkRayleighCompactSubgroup,
    (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * F (k₁.val * y * k₂.val) ∂bkCHHKHaar ∂bkCHHKHaar

private theorem bkDoubleKAvg_inner {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (σ : BKUnitaryAction V) (m n : ℕ) (x : V) (g : BKSpinGroup) :
    bkDoubleKAvg m n (fun y => ⟪σ.operator y x, x⟫_ℂ) g = ⟪σ.operator g (bkKTypeProj σ m x), bkKTypeProj σ n x⟫_ℂ := by
  unfold bkDoubleKAvg
  have hinner (k₁ : bkRayleighCompactSubgroup) :
      ((m : ℂ) + 1) * ∫ k₂, (bkSU2Char m k₂ : ℂ) * ⟪σ.operator (k₁.val * g * k₂.val) x, x⟫_ℂ ∂bkCHHKHaar =
        ⟪σ.operator (k₁.val * g) (bkKTypeProj σ m x), x⟫_ℂ := by
    rw [bkUnitaryAction_inner_inv, bkKTypeProj_inner]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun k₂ => by dsimp only; rw [σ.map_mul, bkUnitaryAction_inner_inv])
  have hstep : ((m : ℂ) + 1) * ((n : ℂ) + 1) * ∫ k₁, ∫ k₂, (bkSU2Char n k₁ : ℂ) * (bkSU2Char m k₂ : ℂ) *
      ⟪σ.operator (k₁.val * g * k₂.val) x, x⟫_ℂ ∂bkCHHKHaar ∂bkCHHKHaar =
      ((n : ℂ) + 1) * ∫ k₁, (bkSU2Char n k₁ : ℂ) * ⟪σ.operator (k₁.val * g) (bkKTypeProj σ m x), x⟫_ℂ ∂bkCHHKHaar := by
    rw [mul_comm ((m : ℂ) + 1), mul_assoc, ← integral_const_mul]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
    dsimp only
    rw [← hinner k₁, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hstep, ← bkKTypeProj_selfAdjoint, bkKTypeProj_inner]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun k₁ => by
    dsimp only
    rw [σ.map_mul])

private theorem bkDoubleKAvg_sub_norm_le (p q : ℕ) {F G : BKSpinGroup → ℂ} (hFc : Continuous F) (hGc : Continuous G)
    (y : BKSpinGroup) (η : ℝ) (hclose : ∀ k₁ k₂ : bkRayleighCompactSubgroup, ‖F (k₁.val * y * k₂.val) - G (k₁.val * y * k₂.val)‖ ≤ η) :
    ‖bkDoubleKAvg p q F y - bkDoubleKAvg p q G y‖ ≤ ((p : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ^ 2 * η := by
  have hi (H : BKSpinGroup → ℂ) (hHc : Continuous H) (k₁ : bkRayleighCompactSubgroup) :
      Integrable (fun k₂ : bkRayleighCompactSubgroup => (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * H (k₁.val * y * k₂.val)) bkCHHKHaar :=
    ((continuous_const.mul (bkCHHSU2Char_continuous p)).mul (hHc.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ho (H : BKSpinGroup → ℂ) (hHc : Continuous H) :
      Integrable (fun k₁ : bkRayleighCompactSubgroup => ∫ k₂, (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * H (k₁.val * y * k₂.val) ∂bkCHHKHaar) bkCHHKHaar :=
    ((((bkCHHSU2Char_continuous q).comp continuous_fst).mul ((bkCHHSU2Char_continuous p).comp continuous_snd)).mul
      (hHc.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (continuous_subtype_val.comp continuous_snd)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integral_prod_left
  have hsub : bkDoubleKAvg p q F y - bkDoubleKAvg p q G y = ((p : ℂ) + 1) * ((q : ℂ) + 1) *
      ∫ k₁, ∫ k₂, (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * (F (k₁.val * y * k₂.val) - G (k₁.val * y * k₂.val)) ∂bkCHHKHaar ∂bkCHHKHaar := by
    unfold bkDoubleKAvg; rw [← mul_sub]; congr 1; rw [← integral_sub (ho F hFc) (ho G hGc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
    dsimp only
    rw [← integral_sub (hi F hFc k₁) (hi G hGc k₁)]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hsub, norm_mul, norm_mul, norm_nat_add_one_C, norm_nat_add_one_C]
  have hint_le : ‖∫ k₁, ∫ k₂, (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * (F (k₁.val * y * k₂.val) - G (k₁.val * y * k₂.val)) ∂bkCHHKHaar ∂bkCHHKHaar‖ ≤
      ((q : ℝ) + 1) * ((p : ℝ) + 1) * η :=
    (norm_integral_le_of_norm_le_const (C := ((q : ℝ) + 1) * ((p : ℝ) + 1) * η) (Filter.Eventually.of_forall fun k₁ =>
      (norm_integral_le_of_norm_le_const (C := ((q : ℝ) + 1) * ((p : ℝ) + 1) * η) (Filter.Eventually.of_forall fun k₂ => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (mul_le_mul (bkCHHSU2Char_abs_le q k₁) (bkCHHSU2Char_abs_le p k₂) (abs_nonneg _) (by positivity))
          (hclose k₁ k₂) (norm_nonneg _) (by positivity))).trans_eq (by simp [Measure.real, measure_univ]))).trans_eq (by simp [Measure.real, measure_univ])
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)

private theorem bkDoubleKAvg_sum {N : ℕ} (p q : ℕ) {φ : Fin N → BKSpinGroup → ℂ} (hφc : ∀ i, Continuous (φ i)) (y : BKSpinGroup) :
    bkDoubleKAvg p q (fun z => ∑ i : Fin N, φ i z) y = ∑ i : Fin N, bkDoubleKAvg p q (φ i) y := by
  unfold bkDoubleKAvg; rw [← Finset.mul_sum]; congr 1
  have hi (i : Fin N) (k₁ : bkRayleighCompactSubgroup) :
      Integrable (fun k₂ : bkRayleighCompactSubgroup => (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * φ i (k₁.val * y * k₂.val)) bkCHHKHaar :=
    ((continuous_const.mul (bkCHHSU2Char_continuous p)).mul ((hφc i).comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ho (i : Fin N) : Integrable (fun k₁ : bkRayleighCompactSubgroup =>
      ∫ k₂, (bkSU2Char q k₁ : ℂ) * (bkSU2Char p k₂ : ℂ) * φ i (k₁.val * y * k₂.val) ∂bkCHHKHaar) bkCHHKHaar :=
    ((((bkCHHSU2Char_continuous q).comp continuous_fst).mul ((bkCHHSU2Char_continuous p).comp continuous_snd)).mul
      ((hφc i).comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (continuous_subtype_val.comp continuous_snd)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.integral_prod_left
  rw [← integral_finsetSum _ fun i _ => ho i]; refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
  dsimp only
  simp_rw [Finset.mul_sum]; exact integral_finsetSum _ fun i _ => hi i k₁

private theorem norm_polarize_ktype {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (g : BKSpinGroup)
    (hdiag : ∀ u : V, bkKTypeProj ρ m u = u → ‖⟪ρ.operator g u, u⟫_ℂ‖ ≤ ((m : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 * bkHarishChandraXi g)
    (v w : V) :
    ‖⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ m w⟫_ℂ‖ ≤
      2 * ((m : ℝ) + 1) * ((m : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ m w‖ * bkHarishChandraXi g := by
  set u := bkKTypeProj ρ m v; set y := bkKTypeProj ρ m w
  have hu : bkKTypeProj ρ m u = u := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  have hy : bkKTypeProj ρ m y = y := by rw [bkKTypeProj_comp, ite_eq_left rfl]
  by_cases hu0 : u = 0; · simp [hu0]
  by_cases hy0 : y = 0; · simp [hy0]
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let u' : V := (‖u‖⁻¹ : ℂ) • u; let y' : V := (‖y‖⁻¹ : ℂ) • y
  have hnu' : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hun.ne']
  have hny' : ‖y'‖ = 1 := by simp [y', norm_smul, inv_mul_cancel₀ hyn.ne']
  have hbd (a b : V) (ha : bkKTypeProj ρ m a = a) (hb : bkKTypeProj ρ m b = b) :
      ‖⟪ρ.operator g (a + b), a + b⟫_ℂ‖ + ‖⟪ρ.operator g (a - b), a - b⟫_ℂ‖ ≤
        2 * ((m : ℝ) + 1) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * bkHarishChandraXi g := by
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by linarith [parallelogram_law_with_norm (𝕜 := ℂ) a b]
    have h1 := hdiag (a + b) (by rw [map_add, ha, hb]); have h2 := hdiag (a - b) (by rw [map_sub, ha, hb])
    calc ‖⟪ρ.operator g (a + b), a + b⟫_ℂ‖ + ‖⟪ρ.operator g (a - b), a - b⟫_ℂ‖
        ≤ ((m : ℝ) + 1) ^ 2 * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) * bkHarishChandraXi g := by linarith
      _ = 2 * ((m : ℝ) + 1) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * bkHarishChandraXi g := by rw [hpar]; ring
  have hunit : ‖⟪ρ.operator g u', y'⟫_ℂ‖ ≤ 2 * ((m : ℝ) + 1) ^ 2 * bkHarishChandraXi g := by
    have hpol : (4 : ℂ) * ⟪ρ.operator g u', y'⟫_ℂ =
        ⟪ρ.operator g (u' + y'), u' + y'⟫_ℂ - ⟪ρ.operator g (u' - y'), u' - y'⟫_ℂ -
        Complex.I * ⟪ρ.operator g (u' + Complex.I • y'), u' + Complex.I • y'⟫_ℂ +
        Complex.I * ⟪ρ.operator g (u' - Complex.I • y'), u' - Complex.I • y'⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_I]; ring_nf; simp only [Complex.I_sq]; ring
    have h4 : 4 * ‖⟪ρ.operator g u', y'⟫_ℂ‖ = ‖(4 : ℂ) * ⟪ρ.operator g u', y'⟫_ℂ‖ := by simp
    have htri : ‖(4 : ℂ) * ⟪ρ.operator g u', y'⟫_ℂ‖ ≤
        (‖⟪ρ.operator g (u' + y'), u' + y'⟫_ℂ‖ + ‖⟪ρ.operator g (u' - y'), u' - y'⟫_ℂ‖) +
        (‖⟪ρ.operator g (u' + Complex.I • y'), u' + Complex.I • y'⟫_ℂ‖ + ‖⟪ρ.operator g (u' - Complex.I • y'), u' - Complex.I • y'⟫_ℂ‖) := by
      rw [hpol]
      have t1 := norm_add_le (⟪ρ.operator g (u' + y'), u' + y'⟫_ℂ - ⟪ρ.operator g (u' - y'), u' - y'⟫_ℂ -
        Complex.I * ⟪ρ.operator g (u' + Complex.I • y'), u' + Complex.I • y'⟫_ℂ)
        (Complex.I * ⟪ρ.operator g (u' - Complex.I • y'), u' - Complex.I • y'⟫_ℂ)
      have t2 := norm_sub_le (⟪ρ.operator g (u' + y'), u' + y'⟫_ℂ - ⟪ρ.operator g (u' - y'), u' - y'⟫_ℂ)
        (Complex.I * ⟪ρ.operator g (u' + Complex.I • y'), u' + Complex.I • y'⟫_ℂ)
      have t3 := norm_sub_le ⟪ρ.operator g (u' + y'), u' + y'⟫_ℂ ⟪ρ.operator g (u' - y'), u' - y'⟫_ℂ
      simp only [norm_mul, Complex.norm_I, one_mul] at t1 t2; linarith
    have b1 := hbd u' y' (by simp [u', map_smul, hu]) (by simp [y', map_smul, hy]); rw [hnu', hny'] at b1
    have b2 := hbd u' (Complex.I • y') (by simp [u', map_smul, hu]) (by simp [y', map_smul, hy])
    rw [hnu', show ‖Complex.I • y'‖ = 1 by simp [norm_smul, hny']] at b2; linarith
  have hscale : ⟪ρ.operator g u, y⟫_ℂ = (‖u‖ : ℂ) * (‖y‖ : ℂ) * ⟪ρ.operator g u', y'⟫_ℂ := by
    simp only [u', y', map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    have := Complex.ofReal_ne_zero.mpr hun.ne'; have := Complex.ofReal_ne_zero.mpr hyn.ne'; field_simp
  rw [hscale, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hun.le, Real.norm_of_nonneg hyn.le]
  exact (mul_le_mul_of_nonneg_left hunit (by positivity)).trans_eq (by ring)

private theorem bk_ktype_xi_bound_of_fell_family {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (happrox : ∀ (v : V) (K : Set BKSpinGroup), IsCompact K → ∀ ε > 0,
      ∃ (N : ℕ) (φ : Fin N → BKSpinGroup → ℂ),
        (∀ i, Continuous (φ i)) ∧
        (∀ i p, 0 ≤ (bkDoubleKAvg p p (φ i) 1).re) ∧
        (∀ i m n g, ‖bkDoubleKAvg m n (φ i) g‖ ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) *
            Real.sqrt (bkDoubleKAvg m m (φ i) 1).re * Real.sqrt (bkDoubleKAvg n n (φ i) 1).re * bkHarishChandraXi g) ∧
        (∀ g ∈ K, ‖⟪ρ.operator g v, v⟫_ℂ - ∑ i, φ i g‖ < ε))
    (m n : ℕ) (v w : V) (g : BKSpinGroup) :
    ‖⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ n w⟫_ℂ‖ ≤
      2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ n w‖ * bkHarishChandraXi g := by
  have hsingle (a b : ℕ) (x : V) :
      ‖⟪ρ.operator g (bkKTypeProj ρ a x), bkKTypeProj ρ b x⟫_ℂ‖ ≤
        ((a : ℝ) + 1) * ((b : ℝ) + 1) * ‖bkKTypeProj ρ a x‖ * ‖bkKTypeProj ρ b x‖ * bkHarishChandraXi g := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let K₀ : Set BKSpinGroup :=
      ((fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.1.val * g * p.2.val) '' Set.univ) ∪
      ((fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup => p.1.val * 1 * p.2.val) '' Set.univ)
    have hK₀ : IsCompact K₀ :=
      (isCompact_univ.image (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (continuous_subtype_val.comp continuous_snd))).union
      (isCompact_univ.image (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (continuous_subtype_val.comp continuous_snd)))
    let Ck : ℝ := max (((a : ℝ) + 1) ^ 2) (((b : ℝ) + 1) ^ 2)
    have hCk : 1 ≤ Ck := le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) a]) (le_max_left _ _)
    let M : ℝ := ((a : ℝ) + 1) * ((b : ℝ) + 1) * (‖bkKTypeProj ρ a x‖ + ‖bkKTypeProj ρ b x‖ + 1) * bkHarishChandraXi g + 1
    have hMpos : 0 < M := by have := bkHarishChandraXi_pos g; positivity
    let r := min 1 (δ / (2 * M)); have hr : 0 < r := lt_min zero_lt_one (div_pos hδ (by positivity))
    let ε := r ^ 2; have hε : 0 < ε := sq_pos_of_pos hr
    obtain ⟨N, φ, hφc, hφnn, hφbd, hφap⟩ := happrox x K₀ hK₀ (ε / (Ck ^ 2)) (by positivity)
    have hsum_c : Continuous (fun y => ∑ i : Fin N, φ i y) := continuous_finsetSum _ fun i _ => hφc i
    have herr_g := bkDoubleKAvg_sub_norm_le a b ((ρ.strong_continuous x).inner continuous_const) hsum_c g (ε / Ck ^ 2)
      (fun k₁ k₂ => (hφap _ (Or.inl ⟨(k₁, k₂), Set.mem_univ _, rfl⟩)).le)
    have hsum_bd (p : ℕ) (hp : ((p : ℝ) + 1) ^ 2 ≤ Ck) : ∑ i : Fin N, (bkDoubleKAvg p p (φ i) 1).re ≤ ‖bkKTypeProj ρ p x‖ ^ 2 + ε := by
      have herr := bkDoubleKAvg_sub_norm_le p p ((ρ.strong_continuous x).inner continuous_const) hsum_c 1 (ε / Ck ^ 2)
        (fun k₁ k₂ => (hφap _ (Or.inr ⟨(k₁, k₂), Set.mem_univ _, rfl⟩)).le)
      have hρ_p : bkDoubleKAvg p p (fun y => ⟪ρ.operator y x, x⟫_ℂ) 1 = ((‖bkKTypeProj ρ p x‖ ^ 2 : ℝ) : ℂ) := by
        rw [bkDoubleKAvg_inner, ρ.map_one, inner_self_eq_norm_sq_to_K]; exact (Complex.ofReal_pow _ _).symm
      rw [hρ_p, bkDoubleKAvg_sum p p hφc] at herr
      have h3 : ((p : ℝ) + 1) ^ 2 * ((p : ℝ) + 1) ^ 2 * (ε / Ck ^ 2) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < Ck ^ 2), sq Ck, mul_comm ε]
        gcongr
      have hre_sub : (((‖bkKTypeProj ρ p x‖ ^ 2 : ℝ) : ℂ) - ∑ i, bkDoubleKAvg p p (φ i) 1).re = ‖bkKTypeProj ρ p x‖ ^ 2 - ∑ i, (bkDoubleKAvg p p (φ i) 1).re := by rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      linarith [(abs_le.mp (show |‖bkKTypeProj ρ p x‖ ^ 2 - ∑ i, (bkDoubleKAvg p p (φ i) 1).re| ≤ ε by rw [← hre_sub]; exact (Complex.abs_re_le_norm _).trans (herr.trans h3))).1]
    have hcs_fin : ∑ i : Fin N, Real.sqrt (bkDoubleKAvg a a (φ i) 1).re * Real.sqrt (bkDoubleKAvg b b (φ i) 1).re ≤
        Real.sqrt (∑ i : Fin N, (bkDoubleKAvg a a (φ i) 1).re) * Real.sqrt (∑ i : Fin N, (bkDoubleKAvg b b (φ i) 1).re) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun i => Real.sqrt (bkDoubleKAvg a a (φ i) 1).re) (fun i => Real.sqrt (bkDoubleKAvg b b (φ i) 1).re)
      rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hφnn i a), Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hφnn i b)] at hsq
      have hnn1 : 0 ≤ ∑ i : Fin N, (bkDoubleKAvg a a (φ i) 1).re := Finset.sum_nonneg fun i _ => hφnn i a
      have hnn2 : 0 ≤ ∑ i : Fin N, (bkDoubleKAvg b b (φ i) 1).re := Finset.sum_nonneg fun i _ => hφnn i b
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin N => Real.sqrt (bkDoubleKAvg a a (φ i) 1).re * Real.sqrt (bkDoubleKAvg b b (φ i) 1).re) fun _ _ => by positivity,
        mul_nonneg (Real.sqrt_nonneg (∑ i, (bkDoubleKAvg a a (φ i) 1).re)) (Real.sqrt_nonneg (∑ i, (bkDoubleKAvg b b (φ i) 1).re)),
        show (Real.sqrt (∑ i, (bkDoubleKAvg a a (φ i) 1).re) * Real.sqrt (∑ i, (bkDoubleKAvg b b (φ i) 1).re)) ^ 2 = (∑ i, (bkDoubleKAvg a a (φ i) 1).re) * (∑ i, (bkDoubleKAvg b b (φ i) 1).re) by
          rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]]
    have hsqrt_le (s : ℝ) (hs : 0 ≤ s) : Real.sqrt (s ^ 2 + ε) ≤ s + r := Real.sqrt_le_iff.mpr ⟨by positivity, by dsimp only [ε]; nlinarith⟩
    have hsum_norm : ‖∑ i : Fin N, bkDoubleKAvg a b (φ i) g‖ ≤
        ((a : ℝ) + 1) * ((b : ℝ) + 1) * (‖bkKTypeProj ρ a x‖ + r) * (‖bkKTypeProj ρ b x‖ + r) * bkHarishChandraXi g := by
      calc ‖∑ i : Fin N, bkDoubleKAvg a b (φ i) g‖ ≤ ∑ i : Fin N, ‖bkDoubleKAvg a b (φ i) g‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin N, ((a : ℝ) + 1) * ((b : ℝ) + 1) * Real.sqrt (bkDoubleKAvg a a (φ i) 1).re * Real.sqrt (bkDoubleKAvg b b (φ i) 1).re * bkHarishChandraXi g :=
            Finset.sum_le_sum fun i _ => hφbd i a b g
        _ = ((a : ℝ) + 1) * ((b : ℝ) + 1) * (∑ i : Fin N, Real.sqrt (bkDoubleKAvg a a (φ i) 1).re * Real.sqrt (bkDoubleKAvg b b (φ i) 1).re) * bkHarishChandraXi g := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Real.sqrt (∑ i, (bkDoubleKAvg a a (φ i) 1).re) * Real.sqrt (∑ i, (bkDoubleKAvg b b (φ i) 1).re)) * bkHarishChandraXi g := by
            gcongr; exact (bkHarishChandraXi_pos g).le
        _ ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Real.sqrt (‖bkKTypeProj ρ a x‖ ^ 2 + ε) * Real.sqrt (‖bkKTypeProj ρ b x‖ ^ 2 + ε)) * bkHarishChandraXi g := by
            gcongr
            · exact (bkHarishChandraXi_pos g).le
            · exact hsum_bd a (le_max_left _ _)
            · exact hsum_bd b (le_max_right _ _)
        _ ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((‖bkKTypeProj ρ a x‖ + r) * (‖bkKTypeProj ρ b x‖ + r)) * bkHarishChandraXi g := by
            gcongr
            · exact (bkHarishChandraXi_pos g).le
            · exact hsqrt_le _ (norm_nonneg _)
            · exact hsqrt_le _ (norm_nonneg _)
        _ = _ := by ring
    rw [bkDoubleKAvg_inner, bkDoubleKAvg_sum a b hφc] at herr_g
    have htri := norm_sub_norm_le ⟪ρ.operator g (bkKTypeProj ρ a x), bkKTypeProj ρ b x⟫_ℂ (∑ i, bkDoubleKAvg a b (φ i) g)
    have hgab : ((a : ℝ) + 1) ^ 2 * ((b : ℝ) + 1) ^ 2 * (ε / Ck ^ 2) ≤ ε := by
      have ha_le : ((a : ℝ) + 1) ^ 2 ≤ Ck := le_max_left _ _; have hb_le : ((b : ℝ) + 1) ^ 2 ≤ Ck := le_max_right _ _
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < Ck ^ 2), sq Ck, mul_comm ε]
      gcongr
    have hr1 : r ≤ 1 := min_le_left _ _; have hr2 : r ≤ δ / (2 * M) := min_le_right _ _
    have hε_le_r : ε ≤ r := by dsimp only [ε]; nlinarith
    have hrM : M * r ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left hr2 hMpos.le; rwa [show M * (δ / (2 * M)) = δ / 2 by field_simp [hMpos.ne']] at this
    have hexp : ((a : ℝ) + 1) * ((b : ℝ) + 1) * (‖bkKTypeProj ρ a x‖ + r) * (‖bkKTypeProj ρ b x‖ + r) * bkHarishChandraXi g ≤
        ((a : ℝ) + 1) * ((b : ℝ) + 1) * ‖bkKTypeProj ρ a x‖ * ‖bkKTypeProj ρ b x‖ * bkHarishChandraXi g + M * r := by
      have h1 : (‖bkKTypeProj ρ a x‖ + r) * (‖bkKTypeProj ρ b x‖ + r) ≤
          ‖bkKTypeProj ρ a x‖ * ‖bkKTypeProj ρ b x‖ + (‖bkKTypeProj ρ a x‖ + ‖bkKTypeProj ρ b x‖ + 1) * r := by nlinarith
      dsimp only [M]; nlinarith [mul_nonneg (show 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) by positivity) (bkHarishChandraXi_pos g).le]
    have herr_le := herr_g.trans hgab
    have hrδ : r ≤ δ / 2 := by
      have hM1 : 1 ≤ M := by
        dsimp only [M]
        have := (bkHarishChandraXi_pos g).le
        linarith [show 0 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) *
          (‖bkKTypeProj ρ a x‖ + ‖bkKTypeProj ρ b x‖ + 1) * bkHarishChandraXi g by positivity]
      have hrMr := mul_le_mul_of_nonneg_right hM1 hr.le
      linarith
    linarith
  by_cases hmn : m = n
  · subst hmn; exact norm_polarize_ktype ρ m g (fun u hu => by have h1 := hsingle m m u; rw [hu] at h1; exact h1.trans_eq (by ring)) v w
  · have hm_eq : bkKTypeProj ρ m (bkKTypeProj ρ m v + bkKTypeProj ρ n w) = bkKTypeProj ρ m v := by
      rw [map_add, bkKTypeProj_comp, ite_eq_left rfl, bkKTypeProj_comp, ite_eq_right hmn, add_zero]
    have hn_eq : bkKTypeProj ρ n (bkKTypeProj ρ m v + bkKTypeProj ρ n w) = bkKTypeProj ρ n w := by
      rw [map_add, bkKTypeProj_comp, ite_eq_right (Ne.symm hmn), bkKTypeProj_comp, ite_eq_left rfl, zero_add]
    have h1 := hsingle m n (bkKTypeProj ρ m v + bkKTypeProj ρ n w); rw [hm_eq, hn_eq] at h1
    linarith [show 0 ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ n w‖ * bkHarishChandraXi g by
      have := bkHarishChandraXi_pos g; positivity]

/-- **CHH Fell weak-containment transfer from `bkLeftReg`**:
any unitary representation `ρ` weakly contained in `λ_G` satisfies the `K`-type `Ξ`-bound. -/
theorem bk_ktype_xi_bound_of_weaklyContainedInReg {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (hweak : BKWeaklyContainedInReg ρ) (m n : ℕ) (v w : V) (g : BKSpinGroup) :
    ‖⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ n w⟫_ℂ‖ ≤
      2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ n w‖ * bkHarishChandraXi g := by
  refine bk_ktype_xi_bound_of_fell_family ρ (fun u K hK ε hε => ?_) m n v w g
  obtain ⟨N, h, hap⟩ := hweak u K hK ε hε
  refine ⟨N, fun i y => ⟪bkLeftReg.operator y (h i), h i⟫_ℂ,
    fun i => (bkLeftReg.strong_continuous (h i)).inner continuous_const,
    fun i p => by
      rw [bkDoubleKAvg_inner, bkLeftReg.map_one, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow],
    fun i p q y => ?_, hap⟩
  simp only [bkDoubleKAvg_inner, bkLeftReg.map_one, inner_self_eq_norm_sq_to_K]
  have hre (u : Lp ℂ 2 bkCHHHaar) : Real.sqrt (((RCLike.ofReal (K := ℂ) ‖u‖) ^ 2).re) = ‖u‖ := by
    simp [← Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg u)]
  rw [hre, hre]
  exact bkLeftReg_ktype_xi_bound p q (h i) (h i) y

/-- **CHH Fell weak-containment transfer from tempered principal series**:
any unitary representation `ρ` weakly contained in `{bkPrincipalSeries ν : ν ∈ ℝ}` satisfies
the `K`-type `Ξ`-bound. -/
theorem bk_ktype_xi_bound_of_weaklyContainedInPrincipalSeries {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (hweak : BKWeaklyContainedInPrincipalSeries ρ) (m n : ℕ) (v w : V) (g : BKSpinGroup) :
    ‖⟪ρ.operator g (bkKTypeProj ρ m v), bkKTypeProj ρ n w⟫_ℂ‖ ≤
      2 * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖bkKTypeProj ρ m v‖ * ‖bkKTypeProj ρ n w‖ * bkHarishChandraXi g := by
  refine bk_ktype_xi_bound_of_fell_family ρ (fun u K hK ε hε => ?_) m n v w g
  obtain ⟨N, ν, h, hap⟩ := hweak u K hK ε hε
  refine ⟨N, fun i y => ⟪(bkPrincipalSeries (ν i)).operator y (h i), h i⟫_ℂ,
    fun i => ((bkPrincipalSeries (ν i)).strong_continuous (h i)).inner continuous_const,
    fun i p => by
      rw [bkDoubleKAvg_inner, (bkPrincipalSeries (ν i)).map_one, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow],
    fun i p q y => ?_, hap⟩
  simp only [bkDoubleKAvg_inner, (bkPrincipalSeries (ν i)).map_one, inner_self_eq_norm_sq_to_K]
  have hre (u : Lp ℂ 2 bkCHHKHaar) : Real.sqrt (((RCLike.ofReal (K := ℂ) ‖u‖) ^ 2).re) = ‖u‖ := by
    simp [← Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg u)]
  rw [hre, hre]
  exact bkPrincipalSeries_ktype_xi_bound (ν i) p q (h i) (h i) y

end CHHTransfer

end Kontorovich.ApollonianLocalGlobal
