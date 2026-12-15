module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSphericalSpec
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.Vendored.DZ.HarmonicAnalysis.Fourier.Sphere.PolynomialFunkHecke
import Kontorovich.Vendored.DZ.HarmonicAnalysis.Fourier.SphericalHarmonics.LegendreBeta
import PaperLib.RepresentationTheory.Compact.PeterWeylCharInterop.IsotypicProjectionSchurBridge
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RepresentationTheory.SU2.Exhaustion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting Bochner–Godement Spherical Decay from `V^K` to Smooth Vectors in `bkSphericalSubspace`

Lifts `bk_spherical_spectral_rep_exists` (`MixingRepSphericalSpec.lean`) from `K`-fixed vectors
`V^K` to all smooth vectors in `bkSphericalSubspace ρ = closure (span (G · V^K))`, proving
`bk_spherical_subspace_mixing_bound`:
1. Compact `S²` principal series `π_z`, conformal cocycle `sphCocycle`, Jacobian change of
   variables, and complementary-series Knapp–Stein intertwiner `compIntertwiner`.
2. Identification of `SU(2)` isotypic projections on `S²` with Legendre reproducing kernels `Q_ℓ`,
   positive intertwiner eigenvalues `c_ℓ(s) > 0` via Funk–Hecke, and exact model `K`-type bounds
   (geometric-mean cancellation of `c_ℓ(s)` for complementary series `1 < s < 2`).
3. `SU(2)` isotypic projections `sphProj ρ m` on general `BKUnitaryAction V` (orthogonality,
   completeness, Casimir eigenvalue).
4. Cyclic transfer from `BKSphericalSpectralRep` via Fubini + Cauchy–Schwarz, Zorn orthogonal
   decomposition of `bkSphericalSubspace ρ`, and Sobolev `K`-type summation via
   `bk_ktype_sum_mixing_bound`.
-/

noncomputable section
section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology
open Filter MeasureTheory Set
open Kontorovich.Vendored.DZ.ComplexFractionalInverse.RawSphereProjection
open Kontorovich.Vendored.DZ.ComplexFractionalInverse.HarmonicIdentity
open Kontorovich.Vendored.DZ.KPCplxHarmonicIntertwinerSpectrum
open Kontorovich.Vendored.DZ.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral

universe u

local instance (priority := low) mixingLiftRealNormedSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val
    (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-! ## Section 1: Compact Haar, Sphere Probability, Cocycle, and Jacobian -/

section SphereGeometry

def liftKHaar : Measure bkRayleighCompactSubgroup :=
  TauCeti.haarProb bkRayleighCompactSubgroup

instance : IsProbabilityMeasure liftKHaar := TauCeti.isProbabilityMeasure_haarProb _
instance : liftKHaar.IsHaarMeasure := TauCeti.isHaarMeasure_haarProb _
instance : liftKHaar.IsMulRightInvariant := TauCeti.isMulRightInvariant_haarProb _
instance : liftKHaar.IsInvInvariant := TauCeti.isInvInvariant_haarProb _

theorem liftSphere_measurable_eq :
    (inferInstance : MeasurableSpace BisectorSphere) = Subtype.instMeasurableSpace := by
  have h1 : (inferInstance : MeasurableSpace BisectorSphere) = borel BisectorSphere := rfl
  have h2 : (Subtype.instMeasurableSpace : MeasurableSpace rawSphere) = borel rawSphere :=
    @BorelSpace.measurable_eq rawSphere _ Subtype.instMeasurableSpace (Subtype.borelSpace _)
  exact h1.trans h2.symm

def liftCastMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) : @Measure α m₂ := by
  subst h; exact μ

def liftSphereProb : Measure BisectorSphere :=
  liftCastMeasure liftSphere_measurable_eq.symm rawSphereArea

instance : IsProbabilityMeasure liftSphereProb := by
  have aux {m₁ m₂ : MeasurableSpace rawSphere} (e : m₁ = m₂)
      (μ : @Measure rawSphere m₁) (h : @IsProbabilityMeasure rawSphere m₁ μ) :
      @IsProbabilityMeasure rawSphere m₂ (liftCastMeasure e μ) := by
    subst m₂
    exact h
  exact aux liftSphere_measurable_eq.symm rawSphereArea rawSphereArea_isProbabilityMeasure

theorem liftSphereProb_integral_eq_raw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : BisectorSphere → E) :
    (∫ x, f x ∂liftSphereProb) =
      @MeasureTheory.integral rawSphere E _ _ Subtype.instMeasurableSpace rawSphereArea f := by
  have aux {m₁ m₂ : MeasurableSpace rawSphere} (e : m₁ = m₂)
      (μ : @Measure rawSphere m₁) :
      @MeasureTheory.integral rawSphere E _ _ m₂ (liftCastMeasure e μ) f =
        @MeasureTheory.integral rawSphere E _ _ m₁ μ f := by
    subst m₂
    rfl
  exact aux liftSphere_measurable_eq.symm rawSphereArea

theorem liftSphereProb_rotation_mp (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) :
    MeasurePreserving (rotation R) liftSphereProb liftSphereProb := by
  have hraw : @MeasurePreserving rawSphere rawSphere Subtype.instMeasurableSpace
      Subtype.instMeasurableSpace (rotation R) rawSphereArea rawSphereArea := by
    let _ : MeasurableSpace rawSphere := Subtype.instMeasurableSpace
    have h := rotation_preserving R
    exact ⟨h.measurable, by rw [rawSphereArea, Measure.map_smul _ h.measurable.aemeasurable, h.map_eq]⟩
  have aux {m₁ m₂ : MeasurableSpace rawSphere} (e : m₁ = m₂)
      (μ : @Measure rawSphere m₁) (h : @MeasurePreserving _ _ m₁ m₁ (rotation R) μ μ) :
      @MeasurePreserving _ _ m₂ m₂ (rotation R) (liftCastMeasure e μ) (liftCastMeasure e μ) := by
    subst m₂
    exact h
  exact aux liftSphere_measurable_eq.symm rawSphereArea hraw

theorem liftSphereProb_rotation_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) (f : BisectorSphere → E) :
    (∫ x, f (rotation R x) ∂liftSphereProb) = ∫ x, f x ∂liftSphereProb := by
  have hmp := liftSphereProb_rotation_mp R
  have heq : (∫ x, f (rotation R x) ∂liftSphereProb) =
      ∫ y, f y ∂Measure.map (rotation R) liftSphereProb := by
    let e : BisectorSphere ≃ₜ BisectorSphere :=
      { toFun := rotation R, invFun := rotation R.symm
        left_inv := fun x => Subtype.ext (R.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (R.apply_symm_apply x.val)
        continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact (e.measurableEmbedding.integral_map f).symm
  rw [heq, hmp.map_eq]

def liftPauli (v : rawAmbient) : BisectorMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) + Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) - Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

def liftSU2AdVec (k : bkRayleighCompactSubgroup) (v : rawAmbient) : rawAmbient :=
  let M : BisectorMatrix := (k.val : BisectorMatrix) * liftPauli v * (k.val : BisectorMatrix)ᴴ
  WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]

theorem liftPauli_ad_eq (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    (k.val : BisectorMatrix) * liftPauli v * (k.val : BisectorMatrix)ᴴ =
      liftPauli (liftSU2AdVec k v) := by
  set M : BisectorMatrix := (k.val : BisectorMatrix) * liftPauli v * (k.val : BisectorMatrix)ᴴ
  have hP : (liftPauli v)ᴴ = liftPauli v ∧ (liftPauli v).trace = 0 := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [liftPauli, Matrix.conjTranspose_apply]; ring
    · simp [liftPauli, Matrix.trace_fin_two]
  have hH : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.1, Matrix.mul_assoc]
  have hT : M.trace = 0 := by
    dsimp [M]; rw [Matrix.trace_mul_cycle, k.property, one_mul, hP.2]
  have h00im : (M 0 0).im = 0 := by
    have := congrArg (fun X : BisectorMatrix => (X 0 0).im) hH; simp at this; linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have := congrArg (fun X : BisectorMatrix => X 1 0) hH; simpa [Matrix.conjTranspose_apply] using this.symm
  have h11 : M 1 1 = -(M 0 0) := by
    rw [Matrix.trace_fin_two] at hT; linear_combination hT
  change M = liftPauli (liftSU2AdVec k v)
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals simp [liftPauli, liftSU2AdVec, h00im, h10, h11]
  all_goals rfl

theorem liftSU2AdVec_add (k : bkRayleighCompactSubgroup) (a b : rawAmbient) :
    liftSU2AdVec k (a + b) = liftSU2AdVec k a + liftSU2AdVec k b := by
  have hadd (x y : rawAmbient) : liftPauli (x + y) = liftPauli x + liftPauli y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [liftPauli] <;> ring
  have h : liftPauli (liftSU2AdVec k (a + b)) = liftPauli (liftSU2AdVec k a + liftSU2AdVec k b) := by
    rw [hadd, ← liftPauli_ad_eq, ← liftPauli_ad_eq, ← liftPauli_ad_eq, hadd, Matrix.mul_add, Matrix.add_mul]
  ext i; fin_cases i
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h

theorem liftSU2AdVec_smul (k : bkRayleighCompactSubgroup) (c : ℝ) (v : rawAmbient) :
    liftSU2AdVec k (c • v) = c • liftSU2AdVec k v := by
  have hsm (r : ℝ) (x : rawAmbient) : liftPauli (r • x) = (r : ℂ) • liftPauli x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [liftPauli] <;> ring
  have h : liftPauli (liftSU2AdVec k (c • v)) = liftPauli (c • liftSU2AdVec k v) := by
    rw [hsm, ← liftPauli_ad_eq, ← liftPauli_ad_eq, hsm, Matrix.mul_smul, Matrix.smul_mul]
  ext i; fin_cases i
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h

theorem liftSU2AdVec_norm (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    ‖liftSU2AdVec k v‖ = ‖v‖ := by
  have htr (x : rawAmbient) : ((liftPauli x * liftPauli x).trace).re = 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [liftPauli, Matrix.trace_fin_two, Fin.sum_univ_three]; ring
  have hsq : 2 * ‖liftSU2AdVec k v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    rw [← htr, ← htr, ← liftPauli_ad_eq]
    have hmul : ((k.val : BisectorMatrix) * liftPauli v * (k.val : BisectorMatrix)ᴴ) *
        ((k.val : BisectorMatrix) * liftPauli v * (k.val : BisectorMatrix)ᴴ) =
        (k.val : BisectorMatrix) * (liftPauli v * liftPauli v) * (k.val : BisectorMatrix)ᴴ := by
      calc _ = (k.val : BisectorMatrix) * liftPauli v * ((k.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix)) *
            liftPauli v * (k.val : BisectorMatrix)ᴴ := by simp [Matrix.mul_assoc]
        _ = _ := by rw [k.property, mul_one]; simp [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, k.property, one_mul]
  nlinarith [norm_nonneg (liftSU2AdVec k v), norm_nonneg v]

theorem liftSU2AdVec_inv (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    liftSU2AdVec k (liftSU2AdVec k⁻¹ v) = v := by
  have hk_inv : ((k⁻¹ : bkRayleighCompactSubgroup).val : BisectorMatrix) = (k.val : BisectorMatrix)ᴴ :=
    (bk_rayleigh_adjoint_eq_inv k.val k.property).symm
  have h : liftPauli (liftSU2AdVec k (liftSU2AdVec k⁻¹ v)) = liftPauli v := by
    rw [← liftPauli_ad_eq, ← liftPauli_ad_eq, hk_inv, Matrix.conjTranspose_conjTranspose]
    calc (k.val : BisectorMatrix) * ((k.val : BisectorMatrix)ᴴ * liftPauli v * (k.val : BisectorMatrix)) *
          (k.val : BisectorMatrix)ᴴ
        = ((k.val : BisectorMatrix) * (k.val : BisectorMatrix)ᴴ) * liftPauli v *
          ((k.val : BisectorMatrix) * (k.val : BisectorMatrix)ᴴ) := by simp [Matrix.mul_assoc]
      _ = liftPauli v := by rw [bk_rayleigh_compact_mul_adjoint k, one_mul, mul_one]
  ext i; fin_cases i
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
  · simpa [liftPauli] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h

def liftSU2SphereIso (k : bkRayleighCompactSubgroup) : rawAmbient ≃ₗᵢ[ℝ] rawAmbient where
  toFun := liftSU2AdVec k
  invFun := liftSU2AdVec k⁻¹
  left_inv v := by simpa using liftSU2AdVec_inv k⁻¹ v
  right_inv v := liftSU2AdVec_inv k v
  map_add' := liftSU2AdVec_add k
  map_smul' := liftSU2AdVec_smul k
  norm_map' := liftSU2AdVec_norm k

theorem liftBoundaryAction_su2_eq_rotation (k : bkRayleighCompactSubgroup) (v : BisectorSphere) :
    boundarySphereAction k.val v = rotation (liftSU2SphereIso k) v := by
  apply spinLine_injective
  have hps (u : BisectorSphere) : spinLine u = ((1 / 2 : ℝ) : ℂ) • (1 + liftPauli u.val) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, liftPauli] <;> ring
  rw [spinLine_boundarySphereAction, boundaryProjectorAction]
  have htr : (bisectorHyperbolicAction k.val (spinLine v)).trace = 1 := by
    unfold bisectorHyperbolicAction
    rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]
  rw [htr, inv_one, one_smul, hps, hps]
  change (k.val : BisectorMatrix) * (((1 / 2 : ℝ) : ℂ) • (1 + liftPauli v.val)) * (k.val : BisectorMatrix)ᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    bk_rayleigh_compact_mul_adjoint k, liftPauli_ad_eq]; rfl

def liftNorthPole : BisectorSphere :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : rawAmbient)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : rawAmbient)]⟩

theorem liftExists_su2_map_northPole (x : BisectorSphere) :
    ∃ k : bkRayleighCompactSubgroup, boundarySphereAction k.val liftNorthPole = x := by
  let U := bisectorEulerSection x
  have hU := bisectorEulerSection_unitary x
  have hdet_norm : ‖U.det‖ = 1 := by
    have h1 : U.det * star U.det = 1 := by
      rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU.1, Matrix.det_one]
    have h2 : (‖U.det‖ ^ 2 : ℂ) = 1 := by
      simpa [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow] using h1
    have h3 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg U.det]
  let c : ℂ := Complex.exp ((-(Complex.arg U.det / 2) : ℝ) * Complex.I)
  have hc_star : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; norm_num
  have hc_det : (c • U).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have hc2 : c ^ 2 = Complex.exp (-(Complex.arg U.det : ℂ) * Complex.I) := by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
    have hUexp := Complex.norm_mul_exp_arg_mul_I U.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at hUexp
    calc c ^ 2 * U.det = Complex.exp (-(Complex.arg U.det : ℂ) * Complex.I) *
            Complex.exp ((Complex.arg U.det : ℂ) * Complex.I) := by rw [hc2, hUexp]
      _ = Complex.exp (-(Complex.arg U.det : ℂ) * Complex.I + (Complex.arg U.det : ℂ) * Complex.I) :=
            (Complex.exp_add _ _).symm
      _ = 1 := by simp
  have hc_unit : (c • U)ᴴ * (c • U) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star c) c, hc_star, one_smul, hU.2]
  let k : bkRayleighCompactSubgroup := ⟨Matrix.SpecialLinearGroup.mk (c • U) hc_det, hc_unit⟩
  refine ⟨k, spinLine_injective ?_⟩
  rw [spinLine_boundarySphereAction, boundaryProjectorAction]
  have hnp : spinLine liftNorthPole = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, liftNorthPole]
  have hact : bisectorHyperbolicAction k.val (spinLine liftNorthPole) = spinLine x := by
    change (c • U) * spinLine liftNorthPole * (c • U)ᴴ = spinLine x
    rw [hnp, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_comm (star c) c, hc_star, one_smul, bisectorEulerSection_projector x]
  rw [hact, spinLine_trace, inv_one, one_smul]

theorem liftSU2_action_norm_sq_00 (k : bkRayleighCompactSubgroup) :
    ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 = (1 + (boundarySphereAction k.val liftNorthPole).val 2) / 2 := by
  have hsp := spinLine_boundarySphereAction k.val liftNorthPole
  have htr : (bisectorHyperbolicAction k.val (spinLine liftNorthPole)).trace = 1 := by
    unfold bisectorHyperbolicAction
    rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]
  rw [boundaryProjectorAction, htr, inv_one, one_smul] at hsp
  have h00 := congrArg (fun M : BisectorMatrix => (M 0 0).re) hsp
  have hnp : spinLine liftNorthPole = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, liftNorthPole]
  rw [bisectorHyperbolicAction, hnp] at h00
  have hnorm : ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 =
      ((k.val : BisectorMatrix) 0 0 * star ((k.val : BisectorMatrix) 0 0)).re := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hnorm]
  simp only [spinLine, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_mul, Complex.div_ofNat_re, Complex.add_re,
    Complex.one_re, Complex.ofReal_re] at h00
  exact h00.symm

theorem liftKHaar_pushforward_sphere (k₀ : bkRayleighCompactSubgroup)
    {F : BisectorSphere → ℂ} (hF : Continuous F) :
    (∫ k : bkRayleighCompactSubgroup, F (boundarySphereAction (k₀ * k⁻¹).val liftNorthPole) ∂liftKHaar) =
      ∫ y : BisectorSphere, F y ∂liftSphereProb := by
  have hrot (k : bkRayleighCompactSubgroup) :
      (∫ v : BisectorSphere, F (boundarySphereAction k.val v) ∂liftSphereProb) =
        ∫ v : BisectorSphere, F v ∂liftSphereProb := by
    simp_rw [liftBoundaryAction_su2_eq_rotation]
    exact liftSphereProb_rotation_integral (liftSU2SphereIso k) F
  have hjoint : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      F (boundarySphereAction p.1.val p.2)) := by
    have hact : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
        boundarySphereAction p.1.val p.2) := by
      simp_rw [liftBoundaryAction_su2_eq_rotation]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => liftSU2AdVec p.1 p.2.val)
      have hM : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
          (p.1.val : BisectorMatrix) * liftPauli p.2.val * (p.1.val : BisectorMatrix)ᴴ) := by
        have hk : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
          (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val
        have hP : Continuous (fun v : BisectorSphere => liftPauli v.val) := by
          refine continuous_matrix fun i j => ?_
          fin_cases i <;> fin_cases j <;> simp only [liftPauli, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_fin_one] <;> fun_prop
        exact ((hk.comp continuous_fst).mul (hP.comp continuous_snd)).mul
          ((hk.comp continuous_fst).matrix_conjTranspose)
      exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i <;> simp only <;> fun_prop)
    exact hF.comp hact
  have hswap : Integrable (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      F (boundarySphereAction p.1.val p.2)) (liftKHaar.prod liftSphereProb) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconst (v : BisectorSphere) :
      (∫ k : bkRayleighCompactSubgroup, F (boundarySphereAction k.val v) ∂liftKHaar) =
        ∫ k : bkRayleighCompactSubgroup, F (boundarySphereAction k.val liftNorthPole) ∂liftKHaar := by
    obtain ⟨kv, rfl⟩ := liftExists_su2_map_northPole v
    simp_rw [← boundarySphereAction_mul]
    exact integral_mul_right_eq_self (fun k : bkRayleighCompactSubgroup =>
      F (boundarySphereAction k.val liftNorthPole)) kv
  have hstep : (∫ k : bkRayleighCompactSubgroup, F (boundarySphereAction k.val liftNorthPole) ∂liftKHaar) =
      ∫ y : BisectorSphere, F y ∂liftSphereProb := by
    calc (∫ k, F (boundarySphereAction k.val liftNorthPole) ∂liftKHaar)
        = ∫ v, (∫ k, F (boundarySphereAction k.val liftNorthPole) ∂liftKHaar) ∂liftSphereProb := by
            simp [integral_const]
      _ = ∫ v, (∫ k, F (boundarySphereAction k.val v) ∂liftKHaar) ∂liftSphereProb :=
            integral_congr_ae (Filter.Eventually.of_forall fun v => (hconst v).symm)
      _ = ∫ k, (∫ v, F (boundarySphereAction k.val v) ∂liftSphereProb) ∂liftKHaar :=
            (integral_integral_swap hswap).symm
      _ = ∫ k, (∫ v, F v ∂liftSphereProb) ∂liftKHaar :=
            integral_congr_ae (Filter.Eventually.of_forall hrot)
      _ = ∫ y, F y ∂liftSphereProb := by simp [integral_const]
  rw [← hstep, ← MeasureTheory.integral_inv_eq_self (μ := liftKHaar)
    (fun k => F (boundarySphereAction (k₀ * k⁻¹).val liftNorthPole))]
  simp only [inv_inv]
  exact integral_mul_left_eq_self (fun k : bkRayleighCompactSubgroup =>
    F (boundarySphereAction k.val liftNorthPole)) k₀

/-- The conformal cocycle `j(g, x) = Re(tr(g P_x gᴴ)) > 0` for `g ∈ SL₂(ℂ)` and `x ∈ S²`. -/
def sphCocycle (g : BKSpinGroup) (x : BisectorSphere) : ℝ :=
  ((bisectorHyperbolicAction g (spinLine x)).trace).re

theorem sphCocycle_continuous (g : BKSpinGroup) : Continuous (sphCocycle g) := by
  unfold sphCocycle bisectorHyperbolicAction
  have hcont : Continuous (fun x : BisectorSphere => (g : BisectorMatrix) * spinLine x * (g : BisectorMatrix)ᴴ) :=
    (continuous_const.mul boundary_spinLine_continuous).mul continuous_const
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hcont))

theorem sphCocycle_one (x : BisectorSphere) : sphCocycle 1 x = 1 := by simp [sphCocycle, bisectorHyperbolicAction, spinLine_trace]

theorem sphCocycle_k (k : bkRayleighCompactSubgroup) (x : BisectorSphere) :
    sphCocycle k.val x = 1 := by
  unfold sphCocycle bisectorHyperbolicAction
  rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]; simp

theorem sphCocycle_cartanA (t : ℝ) (x : BisectorSphere) :
    sphCocycle (bkCartanA t) x = Real.cosh t + x.val 2 * Real.sinh t := by
  unfold sphCocycle bisectorHyperbolicAction
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  simp only [bkCartanA, spinLine, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_mk]
  norm_num [Complex.add_re, Complex.mul_re, Real.cosh_eq, Real.sinh_eq, -Complex.ofReal_exp]
  (expose_names; grind only)

theorem sphCocycle_mul (g h : BKSpinGroup) (x : BisectorSphere) :
    sphCocycle (g * h) x = sphCocycle g (boundarySphereAction h x) * sphCocycle h x := by
  have hH (a : BKSpinGroup) (y : BisectorSphere) :
      (bisectorHyperbolicAction a (spinLine y))ᴴ = bisectorHyperbolicAction a (spinLine y) := by
    simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
  have htr_re (a : BKSpinGroup) (y : BisectorSphere) :
      (bisectorHyperbolicAction a (spinLine y)).trace = ((sphCocycle a y : ℝ) : ℂ) := by
    apply Complex.ext
    · rfl
    · simp only [Matrix.trace_fin_two, Complex.add_im, Complex.ofReal_im]
      have h0 : ((bisectorHyperbolicAction a (spinLine y)) 0 0).im = 0 := by
        have := congrArg (fun M : BisectorMatrix => (M 0 0).im) (hH a y); simp at this; linarith
      have h1 : ((bisectorHyperbolicAction a (spinLine y)) 1 1).im = 0 := by
        have := congrArg (fun M : BisectorMatrix => (M 1 1).im) (hH a y); simp at this; linarith
      linarith
  have hne : (bisectorHyperbolicAction h (spinLine x)).trace ≠ 0 := by
    obtain ⟨k₁, k₂, hh⟩ := bkCartanKAK h
    have hrot : bisectorHyperbolicAction k₂.val (spinLine x) = spinLine (boundarySphereAction k₂.val x) := by
      rw [spinLine_boundarySphereAction, boundaryProjectorAction, htr_re, sphCocycle_k]; simp
    have htr_eq : (bisectorHyperbolicAction h (spinLine x)).trace =
        (bisectorHyperbolicAction (bkCartanA (bkCartanT h)) (spinLine (boundarySphereAction k₂.val x))).trace := by
      conv_lhs => rw [hh]
      have hmul : bisectorHyperbolicAction (k₁.val * bkCartanA (bkCartanT h) * k₂.val) (spinLine x) =
          (k₁.val : BisectorMatrix) * bisectorHyperbolicAction (bkCartanA (bkCartanT h))
            (bisectorHyperbolicAction k₂.val (spinLine x)) * (k₁.val : BisectorMatrix)ᴴ := by
        simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmul, hrot, Matrix.trace_mul_cycle, k₁.property, one_mul]
    rw [htr_eq, htr_re, sphCocycle_cartanA]
    have hcoord : |(boundarySphereAction k₂.val x).val 2| ≤ 1 := by
      have hn : ‖(boundarySphereAction k₂.val x).val‖ = 1 :=
        (dist_zero_right _).symm.trans (boundarySphereAction k₂.val x).property
      have h := PiLp.norm_apply_le (boundarySphereAction k₂.val x).val 2
      simpa [hn, Real.norm_eq_abs] using h
    have hsinh : 0 ≤ Real.sinh (bkCartanT h) := Real.sinh_nonneg_iff.mpr (bkCartanT_nonneg h)
    have hpos : 0 < Real.cosh (bkCartanT h) + (boundarySphereAction k₂.val x).val 2 * Real.sinh (bkCartanT h) := by
      have hexp : 0 < Real.exp (-bkCartanT h) := Real.exp_pos _
      have hcs : Real.cosh (bkCartanT h) - Real.sinh (bkCartanT h) = Real.exp (-bkCartanT h) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      nlinarith [(abs_le.mp hcoord).1]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hsp : bisectorHyperbolicAction h (spinLine x) =
      ((sphCocycle h x : ℝ) : ℂ) • spinLine (boundarySphereAction h x) := by
    rw [spinLine_boundarySphereAction, boundaryProjectorAction, htr_re]
    rw [smul_smul, mul_inv_cancel₀ (by rwa [← htr_re]), one_smul]
  have hact : bisectorHyperbolicAction (g * h) (spinLine x) =
      ((sphCocycle h x : ℝ) : ℂ) • bisectorHyperbolicAction g (spinLine (boundarySphereAction h x)) := by
    calc bisectorHyperbolicAction (g * h) (spinLine x)
        = bisectorHyperbolicAction g (bisectorHyperbolicAction h (spinLine x)) := by
            simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hsp]; simp [bisectorHyperbolicAction]
  unfold sphCocycle
  (rw [hact, Matrix.trace_smul, smul_eq_mul, htr_re, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); simp only [htr_re, Complex.ofReal_re])

theorem sphCocycle_pos (g : BKSpinGroup) (x : BisectorSphere) :
    0 < sphCocycle g x := by
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g
  rw [hg, sphCocycle_mul, sphCocycle_mul, sphCocycle_k, sphCocycle_k, one_mul, mul_one, sphCocycle_cartanA]
  have hcoord : |(boundarySphereAction k₂.val x).val 2| ≤ 1 := by
    have hn : ‖(boundarySphereAction k₂.val x).val‖ = 1 :=
      (dist_zero_right _).symm.trans (boundarySphereAction k₂.val x).property
    simpa [hn, Real.norm_eq_abs] using PiLp.norm_apply_le (boundarySphereAction k₂.val x).val 2
  have hsinh : 0 ≤ Real.sinh (bkCartanT g) := Real.sinh_nonneg_iff.mpr (bkCartanT_nonneg g)
  have hcs : Real.cosh (bkCartanT g) - Real.sinh (bkCartanT g) = Real.exp (-bkCartanT g) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hexp : 0 < Real.exp (-bkCartanT g) := Real.exp_pos _
  nlinarith [(abs_le.mp hcoord).1]

theorem sphCocycle_inv_apply (g : BKSpinGroup) (x : BisectorSphere) :
    sphCocycle g⁻¹ (boundarySphereAction g x) = (sphCocycle g x)⁻¹ := by
  have h := sphCocycle_mul g⁻¹ g x
  rw [inv_mul_cancel, sphCocycle_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem sph_conformal_dist (g : BKSpinGroup) (x y : BisectorSphere) :
    (1 - inner ℝ (boundarySphereAction g x : rawAmbient) (boundarySphereAction g y : rawAmbient)) / 2 =
      ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) / (sphCocycle g x * sphCocycle g y) := by
  have hdist (u v : BisectorSphere) :
      (1 - inner ℝ (u : rawAmbient) (v : rawAmbient)) / 2 =
        1 - (spinLine u * spinLine v).trace.re := by
    rw [spinLine_mul_trace_re]
    have hu : ‖(u : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans u.property
    have hv : ‖(v : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans v.property
    have hd : dist u v ^ 2 = 2 - 2 * inner ℝ (u : rawAmbient) (v : rawAmbient) := by
      change dist (u : rawAmbient) (v : rawAmbient) ^ 2 = _
      rw [dist_eq_norm, norm_sub_sq_real, hu, hv]; ring
    linarith
  have hdet_sum (A B : BisectorMatrix) :
      (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have htr_eq (a : BKSpinGroup) (u : BisectorSphere) :
      (bisectorHyperbolicAction a (spinLine u)).trace = ((sphCocycle a u : ℝ) : ℂ) := by
    have hH : (bisectorHyperbolicAction a (spinLine u))ᴴ = bisectorHyperbolicAction a (spinLine u) := by
      simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
    apply Complex.ext
    · rfl
    · simp only [Matrix.trace_fin_two, Complex.add_im, Complex.ofReal_im]
      have h0 : ((bisectorHyperbolicAction a (spinLine u)) 0 0).im = 0 := by
        have := congrArg (fun M : BisectorMatrix => (M 0 0).im) hH; simp at this; linarith
      have h1 : ((bisectorHyperbolicAction a (spinLine u)) 1 1).im = 0 := by
        have := congrArg (fun M : BisectorMatrix => (M 1 1).im) hH; simp at this; linarith
      linarith
  have hsp (u : BisectorSphere) : spinLine (boundarySphereAction g u) =
      (((sphCocycle g u)⁻¹ : ℝ) : ℂ) • ((g : BisectorMatrix) * spinLine u * (g : BisectorMatrix)ᴴ) := by
    rw [spinLine_boundarySphereAction, boundaryProjectorAction, htr_eq, Complex.ofReal_inv]; rfl
  set c₁ : ℝ := (sphCocycle g x)⁻¹; set c₂ : ℝ := (sphCocycle g y)⁻¹
  have hsum : spinLine (boundarySphereAction g x) + spinLine (boundarySphereAction g y) =
      (g : BisectorMatrix) * ((c₁ : ℂ) • spinLine x + (c₂ : ℂ) • spinLine y) * (g : BisectorMatrix)ᴴ := by
    rw [hsp x, hsp y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdet1 : (spinLine (boundarySphereAction g x) + spinLine (boundarySphereAction g y)).det =
      1 - (spinLine (boundarySphereAction g x) * spinLine (boundarySphereAction g y)).trace := by
    rw [hdet_sum, spinLine_det, spinLine_det, spinLine_trace, spinLine_trace]; ring
  have hdet2 : (spinLine (boundarySphereAction g x) + spinLine (boundarySphereAction g y)).det =
      ((c₁ * c₂ : ℝ) : ℂ) * (1 - (spinLine x * spinLine y).trace) := by
    rw [hsum, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.det_coe, star_one, one_mul, mul_one,
      hdet_sum, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, spinLine_det, spinLine_det,
      Matrix.trace_smul, Matrix.trace_smul, spinLine_trace, spinLine_trace,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [mul_zero, zero_add, smul_eq_mul, mul_one, Complex.ofReal_mul]; ring
  have hre := congrArg Complex.re (hdet1.symm.trans hdet2)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  rw [hdist, hdist, hre]; dsimp [c₁, c₂]; field_simp [(sphCocycle_pos g x).ne', (sphCocycle_pos g y).ne']

def liftZAxisPerm : rawAmbient ≃ₗᵢ[ℝ] rawAmbient where
  toFun v := WithLp.toLp 2 ![v 2, v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 2, v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient)‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]; simp; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient), norm_nonneg v]

theorem sph_cartanA_change_of_variables (t : ℝ) {F : BisectorSphere → ℂ} (hF : Continuous F) :
    (∫ x, F (boundarySphereAction (bkCartanA t) x) *
        ((sphCocycle (bkCartanA t) x ^ (-2 : ℝ) : ℝ) : ℂ) ∂liftSphereProb) =
      ∫ y, F y ∂liftSphereProb := by
  have hlat_eq (G : BisectorSphere → ℂ) (hGc : Continuous G) :
      (∫ x, G x ∂liftSphereProb) =
        ∫ θ, (∫ u in (0 : ℝ)..1, G (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ))
          ∂RawFiniteFunkHecke.angleMeasure := by
    rw [liftSphereProb_integral_eq_raw]
    let _ : MeasurableSpace rawSphere := Subtype.instMeasurableSpace
    have : IsProbabilityMeasure rawSphereArea := rawSphereArea_isProbabilityMeasure
    have : BorelSpace rawSphere := Subtype.borelSpace _
    have hdis := RawFiniteFunkHecke.latitude_disintegration liftZAxisPerm
    have hGint : Integrable G rawSphereArea :=
      hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmap := integral_map hdis.measurable.aemeasurable
      (show AEStronglyMeasurable G (Measure.map
          (fun z : ℝ × ℝ => RawFiniteFunkHecke.latitudePoint liftZAxisPerm z.1 z.2)
          ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod RawFiniteFunkHecke.angleMeasure)) by
        rw [hdis.map_eq]; exact hGint.aestronglyMeasurable)
    rw [hdis.map_eq] at hmap
    change (∫ y : RawFiniteFunkHecke.Sphere, G y ∂RawFiniteFunkHecke.sphereArea) = _
    rw [hmap, integral_prod_symm (f := fun z : ℝ × ℝ => G (RawFiniteFunkHecke.latitudePoint liftZAxisPerm z.1 z.2))
      (hdis.integrable_comp_of_integrable hGint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let D (u : ℝ) : ℝ := Real.exp t * (1 - u) + Real.exp (-t) * u
  let φ (u : ℝ) : ℝ := Real.exp (-t) * u / D u
  have hD_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < D u := by
    dsimp [D]
    by_cases hu0 : u = 0
    · subst hu0; simp [Real.exp_pos]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h1 : 0 ≤ Real.exp t * (1 - u) := mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hu.2)
      have h2 : 0 < Real.exp (-t) * u := mul_pos (Real.exp_pos (-t)) hu_pos
      linarith
  have hφ_mem {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : φ u ∈ Set.Icc (0 : ℝ) 1 := by
    have hDp := hD_pos hu
    refine ⟨div_nonneg (mul_nonneg (Real.exp_pos _).le hu.1) hDp.le, (div_le_one hDp).mpr ?_⟩
    dsimp [D]
    have h1 : 0 ≤ Real.exp t * (1 - u) := mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hu.2)
    linarith
  have hφ_deriv {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ (D u ^ (-2 : ℝ)) u := by
    have hDp := hD_pos hu
    have hnum : HasDerivAt (fun x => Real.exp (-t) * x) (Real.exp (-t)) u := by
      simpa using (hasDerivAt_id u).const_mul (Real.exp (-t))
    have hden : HasDerivAt D (Real.exp (-t) - Real.exp t) u := by
      have h1 : HasDerivAt (fun x => Real.exp t * (1 - x)) (-Real.exp t) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (Real.exp t)
      convert h1.add hnum using 1; ring
    convert hnum.div hden hDp.ne' using 1
    rw [Real.rpow_neg hDp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hDp.ne']; dsimp [D]; linear_combination -hexp
  have hdiag (M : BisectorMatrix) :
      ((bkCartanA t : BisectorMatrix) * M * (bkCartanA t : BisectorMatrix)ᴴ) 0 0 = (Real.exp t : ℂ) * M 0 0 ∧
      ((bkCartanA t : BisectorMatrix) * M * (bkCartanA t : BisectorMatrix)ᴴ) 0 1 = M 0 1 := by
    have he1 : ((Real.exp (t / 2) : ℝ) : ℂ) * ((Real.exp (t / 2) : ℝ) : ℂ) = (Real.exp t : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have he3 : ((Real.exp (t / 2) : ℝ) : ℂ) * ((Real.exp (-(t / 2)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    constructor <;>
      simp only [bkCartanA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.SpecialLinearGroup.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero, zero_mul, mul_zero, add_zero,
        zero_add, Complex.star_def, Complex.conj_ofReal, map_zero]
    · linear_combination M 0 0 * he1
    · linear_combination M 0 1 * he3
  have hact_lat {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
      boundarySphereAction (bkCartanA t) (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ) =
        RawFiniteFunkHecke.latitudePoint liftZAxisPerm (φ u) θ ∧
      sphCocycle (bkCartanA t) (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ) = D u := by
    set p := RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ
    have hp_val : (p : rawAmbient) = RawFiniteFunkHecke.latitudeAmbient liftZAxisPerm u θ :=
      RawFiniteFunkHecke.latitudePoint_val liftZAxisPerm u θ hu
    have hcoc : sphCocycle (bkCartanA t) p = D u := by
      rw [sphCocycle_cartanA, hp_val]
      simp [RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm, Real.cosh_eq, Real.sinh_eq, D]; ring
    refine ⟨Subtype.ext (PiLp.ext fun i => ?_), hcoc⟩
    have hDp := hD_pos hu
    have hq_val : (RawFiniteFunkHecke.latitudePoint liftZAxisPerm (φ u) θ : rawAmbient) =
        RawFiniteFunkHecke.latitudeAmbient liftZAxisPerm (φ u) θ :=
      RawFiniteFunkHecke.latitudePoint_val liftZAxisPerm (φ u) θ (hφ_mem hu)
    have hsp := spinLine_boundarySphereAction (bkCartanA t) p
    have htr : (bisectorHyperbolicAction (bkCartanA t) (spinLine p)).trace = (D u : ℂ) := by
      have hH : (bisectorHyperbolicAction (bkCartanA t) (spinLine p))ᴴ =
          bisectorHyperbolicAction (bkCartanA t) (spinLine p) := by
        simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
      apply Complex.ext
      · exact hcoc
      · simp only [Matrix.trace_fin_two, Complex.add_im, Complex.ofReal_im]
        have h0 : ((bisectorHyperbolicAction (bkCartanA t) (spinLine p)) 0 0).im = 0 := by
          have := congrArg (fun M : BisectorMatrix => (M 0 0).im) hH; simp at this; linarith
        have h1 : ((bisectorHyperbolicAction (bkCartanA t) (spinLine p)) 1 1).im = 0 := by
          have := congrArg (fun M : BisectorMatrix => (M 1 1).im) hH; simp at this; linarith
        linarith
    rw [boundaryProjectorAction, htr] at hsp
    have h1φ : 1 - φ u = Real.exp t * (1 - u) / D u := by
      dsimp [φ]; field_simp [hDp.ne']; dsimp [D]; ring
    have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : Real.sqrt (4 * φ u * (1 - φ u)) = Real.sqrt (4 * u * (1 - u)) / D u := by
      have hprod : 4 * φ u * (1 - φ u) = 4 * u * (1 - u) / D u ^ 2 := by
        rw [h1φ]; dsimp [φ]
        calc 4 * (Real.exp (-t) * u / D u) * (Real.exp t * (1 - u) / D u)
            = 4 * (Real.exp (-t) * Real.exp t) * u * (1 - u) / D u ^ 2 := by ring
          _ = 4 * u * (1 - u) / D u ^ 2 := by rw [hexp]; ring
      rw [hprod, Real.sqrt_div (by nlinarith [hu.1, hu.2]), Real.sqrt_sq hDp.le]
    have h01 := congrArg (fun M : BisectorMatrix => M 0 1) hsp
    have h00 := congrArg (fun M : BisectorMatrix => M 0 0) hsp
    simp only [Matrix.smul_apply, smul_eq_mul, bisectorHyperbolicAction, (hdiag (spinLine p)).1,
      (hdiag (spinLine p)).2] at h01 h00
    have h01re := congrArg Complex.re h01
    have h01im := congrArg Complex.im h01
    have h00re := congrArg Complex.re h00
    simp only [spinLine, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply, hp_val,
      RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, ← Complex.ofReal_inv] at h01re h01im h00re
    rw [hq_val]
    match i with
    | 0 =>
      simp only [RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, hsq]
      change (boundarySphereAction (bkCartanA t) p : rawAmbient) 0 = _
      have h0' : (boundarySphereAction (bkCartanA t) p : rawAmbient) 0 =
          (D u)⁻¹ * (Real.sqrt (4 * u * (1 - u)) * Real.sin θ) := by linarith
      rw [h0']; ring
    | 1 =>
      simp only [RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one, hsq]
      change (boundarySphereAction (bkCartanA t) p : rawAmbient) 1 = _
      have h1' : (boundarySphereAction (bkCartanA t) p : rawAmbient) 1 =
          (D u)⁻¹ * (Real.sqrt (4 * u * (1 - u)) * Real.cos θ) := by linarith
      rw [h1']; ring
    | 2 =>
      simp only [RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.succ_zero_eq_one]
      change (boundarySphereAction (bkCartanA t) p : rawAmbient) 2 = 1 - 2 * φ u
      have h00' : (1 + (boundarySphereAction (bkCartanA t) p : rawAmbient) 2) / 2 =
          (D u)⁻¹ * (Real.exp t * (1 - u)) := by linarith
      linarith [h1φ, show (D u)⁻¹ * (Real.exp t * (1 - u)) = Real.exp t * (1 - u) / D u by ring]
  have hGcont : Continuous (fun x => F (boundarySphereAction (bkCartanA t) x) *
      ((sphCocycle (bkCartanA t) x ^ (-2 : ℝ) : ℝ) : ℂ)) :=
    (hF.comp (boundarySphereAction_continuous _)).mul (Complex.continuous_ofReal.comp
      ((sphCocycle_continuous _).rpow continuous_const fun x => Or.inl (sphCocycle_pos _ x).ne'))
  rw [hlat_eq _ hGcont, hlat_eq _ hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  dsimp only
  have hcongr : (∫ u in (0 : ℝ)..1,
        F (boundarySphereAction (bkCartanA t) (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ)) *
          ((sphCocycle (bkCartanA t) (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ) ^ (-2 : ℝ) : ℝ) : ℂ)) =
      ∫ u in (0 : ℝ)..1, F (RawFiniteFunkHecke.latitudePoint liftZAxisPerm (φ u) θ) *
        ((D u ^ (-2 : ℝ) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
    rw [(hact_lat hu' θ).1, (hact_lat hu' θ).2]
  rw [hcongr]
  have hF_lat : ContinuousOn (fun v => F (RawFiniteFunkHecke.latitudePoint liftZAxisPerm v θ)) (Set.Icc 0 1) := by
    have hlat : ContinuousOn (fun v => RawFiniteFunkHecke.latitudePoint liftZAxisPerm v θ) (Set.Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval_cont : Continuous (fun v : Set.Icc (0 : ℝ) 1 =>
          (RawFiniteFunkHecke.latitudePoint liftZAxisPerm v.1 θ : rawAmbient)) := by
        have heq : (fun v : Set.Icc (0 : ℝ) 1 =>
            (RawFiniteFunkHecke.latitudePoint liftZAxisPerm v.1 θ : rawAmbient)) =
            fun v : Set.Icc (0 : ℝ) 1 => RawFiniteFunkHecke.latitudeAmbient liftZAxisPerm v.1 θ :=
          funext fun v => RawFiniteFunkHecke.latitudePoint_val liftZAxisPerm v.1 θ v.2
        rw [heq]
        unfold RawFiniteFunkHecke.latitudeAmbient
        fun_prop
      exact continuous_induced_rng.mpr hval_cont
    exact hF.comp_continuousOn hlat
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 1 := by
    dsimp [φ, D]; simp only [sub_self, mul_zero, zero_add, mul_one]; exact div_self (Real.exp_pos _).ne'
  have hD_cont_real : ContinuousOn D (Set.Icc 0 1) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).add
      (continuousOn_const.mul continuousOn_id)
  have hφ_cont' : ContinuousOn φ (Set.Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).div hD_cont_real fun x hx => (hD_pos hx).ne'
  have hφ_cont : ContinuousOn φ (Set.uIcc 0 1) := by
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hφ_cont'
  have hDpow_cont : ContinuousOn (fun u => D u ^ (-2 : ℝ)) (Set.Icc 0 1) :=
    hD_cont_real.rpow_const fun x hx => Or.inl (hD_pos hx).ne'
  have hcov_real (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1)) :
      (∫ u in (0 : ℝ)..1, g (φ u) * D u ^ (-2 : ℝ)) = ∫ v in (0 : ℝ)..1, g v := by
    have h := intervalIntegral.integral_comp_mul_deriv''
      (a := (0 : ℝ)) (b := 1) (f := φ) (f' := fun u => D u ^ (-2 : ℝ)) (g := g)
      hφ_cont
      (fun x hx => (hφ_deriv (by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt)
      (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hDpow_cont)
      (hg.mono fun y hy => by
        rcases hy with ⟨x, hx, rfl⟩
        exact hφ_mem (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hx))
    simpa [hφ0, hφ1, mul_comm] using h
  have hD_cont : ContinuousOn (fun u => ((D u ^ (-2 : ℝ) : ℝ) : ℂ)) (Set.Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn hDpow_cont
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← Complex.reCLM.intervalIntegral_comp_comm, ← Complex.reCLM.intervalIntegral_comp_comm]
    · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hcov_real _ (Complex.continuous_re.comp_continuousOn hF_lat)
    · exact hF_lat.intervalIntegrable_of_Icc (by norm_num)
    · exact ((hF_lat.comp hφ_cont' fun x hx => hφ_mem hx).mul hD_cont).intervalIntegrable_of_Icc (by norm_num)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
      ← Complex.imCLM.intervalIntegral_comp_comm, ← Complex.imCLM.intervalIntegral_comp_comm]
    · simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      exact hcov_real _ (Complex.continuous_im.comp_continuousOn hF_lat)
    · exact hF_lat.intervalIntegrable_of_Icc (by norm_num)
    · exact ((hF_lat.comp hφ_cont' fun x hx => hφ_mem hx).mul hD_cont).intervalIntegrable_of_Icc (by norm_num)

theorem sph_change_of_variables (g : BKSpinGroup) {F : BisectorSphere → ℂ} (hF : Continuous F) :
    (∫ x, F (boundarySphereAction g x) * ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ) ∂liftSphereProb) =
      ∫ y, F y ∂liftSphereProb := by
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g
  rw [hg]
  have h1 (x : BisectorSphere) :
      F (boundarySphereAction (k₁.val * bkCartanA (bkCartanT g) * k₂.val) x) *
        ((sphCocycle (k₁.val * bkCartanA (bkCartanT g) * k₂.val) x ^ (-2 : ℝ) : ℝ) : ℂ) =
      (F ∘ boundarySphereAction k₁.val) (boundarySphereAction (bkCartanA (bkCartanT g)) (boundarySphereAction k₂.val x)) *
        ((sphCocycle (bkCartanA (bkCartanT g)) (boundarySphereAction k₂.val x) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    simp only [Function.comp_apply, boundarySphereAction_mul, sphCocycle_mul, sphCocycle_k, one_mul, mul_one]
  simp_rw [h1, liftBoundaryAction_su2_eq_rotation k₂]
  rw [liftSphereProb_rotation_integral (liftSU2SphereIso k₂) (fun y =>
    (F ∘ boundarySphereAction k₁.val) (boundarySphereAction (bkCartanA (bkCartanT g)) y) *
      ((sphCocycle (bkCartanA (bkCartanT g)) y ^ (-2 : ℝ) : ℝ) : ℂ)),
    sph_cartanA_change_of_variables (bkCartanT g) (hF.comp (boundarySphereAction_continuous k₁.val))]
  simp only [Function.comp_apply, liftBoundaryAction_su2_eq_rotation k₁]
  exact liftSphereProb_rotation_integral (liftSU2SphereIso k₁) F

theorem sph_map_eq_withDensity (g : BKSpinGroup) :
    Measure.map (boundarySphereAction g) liftSphereProb =
      liftSphereProb.withDensity (fun y => ENNReal.ofReal (sphCocycle g⁻¹ y ^ (-2 : ℝ))) := by
  have hd_cont : Continuous (fun y : BisectorSphere => sphCocycle g⁻¹ y ^ (-2 : ℝ)) :=
    (sphCocycle_continuous g⁻¹).rpow continuous_const fun y => Or.inl (sphCocycle_pos g⁻¹ y).ne'
  have hd_meas : Measurable (fun y : BisectorSphere => ENNReal.ofReal (sphCocycle g⁻¹ y ^ (-2 : ℝ))) :=
    hd_cont.measurable.ennreal_ofReal
  have : IsFiniteMeasure (Measure.map (boundarySphereAction g) liftSphereProb) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (liftSphereProb.withDensity (fun y => ENNReal.ofReal (sphCocycle g⁻¹ y ^ (-2 : ℝ)))) :=
    isFiniteMeasure_withDensity_ofReal (hd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (boundarySphereAction_continuous g).measurable.aemeasurable
    f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd_meas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 := congrArg Complex.re (sph_change_of_variables g⁻¹
    (F := fun x => (f (boundarySphereAction g x) : ℂ))
    (Complex.continuous_ofReal.comp (f.continuous.comp (boundarySphereAction_continuous g))))
  have hcancel (y : BisectorSphere) : boundarySphereAction g (boundarySphereAction g⁻¹ y) = y := by
    rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
  simp_rw [hcancel] at h1
  rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm, ← Complex.reCLM.integral_comp_comm] at h1
  · simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (sphCocycle_pos g⁻¹ y).le _), smul_eq_mul, mul_comm]
  · exact (Complex.continuous_ofReal.comp (f.continuous.comp (boundarySphereAction_continuous g))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((Complex.continuous_ofReal.comp f.continuous).mul (Complex.continuous_ofReal.comp hd_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem sph_change_of_variables_any (g : BKSpinGroup) (F : BisectorSphere → ℂ) :
    (∫ x, F (boundarySphereAction g x) * ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ) ∂liftSphereProb) =
      ∫ y, F y ∂liftSphereProb := by
  let e : BisectorSphere ≃ₜ BisectorSphere :=
    { toFun := boundarySphereAction g, invFun := boundarySphereAction g⁻¹
      left_inv := fun x => by rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]
      right_inv := fun x => by rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
      continuous_toFun := boundarySphereAction_continuous g
      continuous_invFun := boundarySphereAction_continuous g⁻¹ }
  have he (x : BisectorSphere) : e x = boundarySphereAction g x := rfl
  have hG : (fun x => F (boundarySphereAction g x) * ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ)) =
      fun x => (fun y => F y * ((sphCocycle g⁻¹ y ^ (2 : ℝ) : ℝ) : ℂ)) (e x) := funext fun x => by
    dsimp only
    rw [he x, sphCocycle_inv_apply, Real.inv_rpow (sphCocycle_pos g x).le,
      ← Real.rpow_neg (sphCocycle_pos g x).le]
  have hmap := e.measurableEmbedding.integral_map (μ := liftSphereProb)
    (g := fun y => F y * ((sphCocycle g⁻¹ y ^ (2 : ℝ) : ℝ) : ℂ))
  rw [hG, ← hmap, show Measure.map e liftSphereProb =
      Measure.map (boundarySphereAction g) liftSphereProb from rfl, sph_map_eq_withDensity g]
  have hd_meas : Measurable (fun y : BisectorSphere => ENNReal.ofReal (sphCocycle g⁻¹ y ^ (-2 : ℝ))) :=
    ((sphCocycle_continuous g⁻¹).rpow continuous_const fun y => Or.inl (sphCocycle_pos g⁻¹ y).ne').measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (sphCocycle_pos g⁻¹ y).le _), Complex.real_smul]
  have hpow : sphCocycle g⁻¹ y ^ (-2 : ℝ) * sphCocycle g⁻¹ y ^ (2 : ℝ) = 1 := by
    rw [← Real.rpow_add (sphCocycle_pos g⁻¹ y)]; norm_num
  calc ((sphCocycle g⁻¹ y ^ (-2 : ℝ) : ℝ) : ℂ) * (F y * ((sphCocycle g⁻¹ y ^ (2 : ℝ) : ℝ) : ℂ))
      = F y * (((sphCocycle g⁻¹ y ^ (-2 : ℝ) * sphCocycle g⁻¹ y ^ (2 : ℝ) : ℝ) : ℂ)) := by push_cast; ring
    _ = F y := by rw [hpow]; simp

theorem sph_coord2_integral {F : ℝ → ℂ} (hF : Continuous F) :
    (∫ x : BisectorSphere, F ((1 - x.val 2) / 2) ∂liftSphereProb) = ∫ u in (0 : ℝ)..1, F u := by
  rw [liftSphereProb_integral_eq_raw]
  let _ : MeasurableSpace rawSphere := Subtype.instMeasurableSpace
  have : IsProbabilityMeasure rawSphereArea := rawSphereArea_isProbabilityMeasure
  have : BorelSpace rawSphere := Subtype.borelSpace _
  have hdis := RawFiniteFunkHecke.latitude_disintegration liftZAxisPerm
  have hcont : Continuous (fun x : rawSphere => F ((1 - (x : rawAmbient) 2) / 2)) :=
    hF.comp (by fun_prop)
  have hint : Integrable (fun x : rawSphere => F ((1 - (x : rawAmbient) 2) / 2)) rawSphereArea :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmap := integral_map hdis.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : rawSphere => F ((1 - (x : rawAmbient) 2) / 2))
      (Measure.map (fun z : ℝ × ℝ => RawFiniteFunkHecke.latitudePoint liftZAxisPerm z.1 z.2)
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod RawFiniteFunkHecke.angleMeasure)) by
      rw [hdis.map_eq]; exact hint.aestronglyMeasurable)
  rw [hdis.map_eq] at hmap
  change (∫ y : RawFiniteFunkHecke.Sphere, F ((1 - (y : rawAmbient) 2) / 2) ∂RawFiniteFunkHecke.sphereArea) = _
  rw [hmap, integral_prod (f := fun z : ℝ × ℝ => F ((1 - (RawFiniteFunkHecke.latitudePoint liftZAxisPerm z.1 z.2 : rawAmbient) 2) / 2))
    (hdis.integrable_comp_of_integrable hint)]
  have hpt : (∫ u in Set.Icc (0 : ℝ) 1,
        ∫ θ, F ((1 - (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ : rawAmbient) 2) / 2)
          ∂RawFiniteFunkHecke.angleMeasure) =
      ∫ u in Set.Icc (0 : ℝ) 1, F u := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    have hval (θ : ℝ) : (1 - (RawFiniteFunkHecke.latitudePoint liftZAxisPerm u θ : rawAmbient) 2) / 2 = u := by
      rw [RawFiniteFunkHecke.latitudePoint_val liftZAxisPerm u θ hu]
      simp [RawFiniteFunkHecke.latitudeAmbient, liftZAxisPerm]
    simp_rw [hval]
    have hmass : RawFiniteFunkHecke.angleMeasure.real Set.univ = 1 := by
      rw [Measure.real_def, RawFiniteFunkHecke.angleMeasure]
      simp [Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_mul, Real.pi_pos.le]
      field_simp [Real.pi_ne_zero]
    simp [integral_const, hmass]
  rw [hpt, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

end SphereGeometry

/-! ## Section 2: Compact-Picture Principal Series `π_z` and Knapp–Stein Intertwiner `I_s` -/

section PrincipalSeriesModel

/-- Compact-picture principal series action `(π_z(g) f)(x) = j(g⁻¹, x)^{-z} f(g⁻¹ · x)`. -/
def psActSph (z : ℂ) (g : BKSpinGroup) (f : BisectorSphere → ℂ) (x : BisectorSphere) : ℂ :=
  ((sphCocycle g⁻¹ x : ℂ) ^ (-z)) * f (boundarySphereAction g⁻¹ x)

theorem psActSph_continuous (z : ℂ) (g : BKSpinGroup) {f : BisectorSphere → ℂ}
    (hf : Continuous f) : Continuous (psActSph z g f) := by
  unfold psActSph
  refine (Continuous.cpow (Complex.continuous_ofReal.comp (sphCocycle_continuous g⁻¹)) continuous_const
    fun x => Or.inl (by simp [(sphCocycle_pos g⁻¹ x)])).mul (hf.comp (boundarySphereAction_continuous g⁻¹))

theorem psActSph_one (z : ℂ) (f : BisectorSphere → ℂ) (x : BisectorSphere) :
    psActSph z 1 f x = f x := by
  simp [psActSph, sphCocycle_one, boundarySphereAction_one]

theorem psActSph_mul (z : ℂ) (g h : BKSpinGroup) (f : BisectorSphere → ℂ) (x : BisectorSphere) :
    psActSph z (g * h) f x = psActSph z g (psActSph z h f) x := by
  unfold psActSph
  rw [mul_inv_rev, sphCocycle_mul, boundarySphereAction_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (sphCocycle_pos _ _).le (sphCocycle_pos _ _).le]
  ring

theorem psActSph_k (z : ℂ) (k : bkRayleighCompactSubgroup) (f : BisectorSphere → ℂ)
    (x : BisectorSphere) :
    psActSph z k.val f x = f (boundarySphereAction k.val⁻¹ x) := by
  unfold psActSph
  have h1 : sphCocycle k.val⁻¹ x = 1 := by simpa [Subgroup.coe_inv] using sphCocycle_k k⁻¹ x
  rw [h1, Complex.ofReal_one, Complex.one_cpow, one_mul]

def sphInner (f h : BisectorSphere → ℂ) : ℂ :=
  ∫ x, star (f x) * h x ∂liftSphereProb

theorem psActSph_inner_adjoint (z : ℂ) (g : BKSpinGroup) {f h : BisectorSphere → ℂ}
    (hf : Continuous f) (hh : Continuous h) :
    sphInner (psActSph z g f) h = sphInner f (psActSph (2 - star z) g⁻¹ h) := by
  have hcov := sph_change_of_variables g (F := fun y => star (psActSph z g f y) * h y)
    (((psActSph_continuous z g hf).star).mul hh)
  rw [sphInner, ← hcov, sphInner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hc : boundarySphereAction g⁻¹ (boundarySphereAction g x) = x := by
    rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]
  have hpos : 0 < sphCocycle g x := sphCocycle_pos g x
  have hstar : star (((sphCocycle g x : ℂ)⁻¹) ^ (-z)) = (sphCocycle g x : ℂ) ^ (star z) := by
    rw [← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.star_def,
      ← Complex.exp_conj, map_mul, map_neg, ← Complex.ofReal_log (inv_pos.mpr hpos).le,
      ← Complex.ofReal_log hpos.le, Complex.conj_ofReal, Real.log_inv, Complex.ofReal_neg]
    congr 1; ring
  have hpow : (sphCocycle g x : ℂ) ^ (star z) * ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ) =
      (sphCocycle g x : ℂ) ^ (-(2 - star z)) := by
    rw [Complex.ofReal_cpow hpos.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    congr 1; push_cast; ring
  change star (((sphCocycle g⁻¹ (boundarySphereAction g x) : ℂ) ^ (-z)) *
      f (boundarySphereAction g⁻¹ (boundarySphereAction g x))) * h (boundarySphereAction g x) *
      ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ) =
    star (f x) * (((sphCocycle g⁻¹⁻¹ x : ℂ) ^ (-(2 - star z))) * h (boundarySphereAction g⁻¹⁻¹ x))
  rw [hc, inv_inv, sphCocycle_inv_apply, Complex.ofReal_inv, star_mul]
  calc star (f x) * star (((sphCocycle g x : ℂ)⁻¹) ^ (-z)) * h (boundarySphereAction g x) *
          ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ)
      = star (f x) * ((star (((sphCocycle g x : ℂ)⁻¹) ^ (-z)) * ((sphCocycle g x ^ (-2 : ℝ) : ℝ) : ℂ)) *
          h (boundarySphereAction g x)) := by ring
    _ = star (f x) * ((sphCocycle g x : ℂ) ^ (-(2 - star z)) * h (boundarySphereAction g x)) := by
          rw [hstar, hpow]

theorem sph_cocycle_cpow_integral (z : ℂ) (g : BKSpinGroup) :
    (∫ x, ((sphCocycle g⁻¹ x : ℂ) ^ (-z)) ∂liftSphereProb) =
      if bkCartanT g = 0 then 1
      else if z = 1 then ((bkCartanT g / Real.sinh (bkCartanT g) : ℝ) : ℂ)
      else (Complex.exp ((z - 1) * (bkCartanT g : ℂ)) - Complex.exp (-(z - 1) * (bkCartanT g : ℂ))) /
        (2 * (z - 1) * (Real.sinh (bkCartanT g) : ℂ)) := by
  have hinv_t : bkCartanT g⁻¹ = bkCartanT g := by
    have hf : bkFrobenius g⁻¹ ^ 2 = bkFrobenius g ^ 2 := by
      rw [bkFrobenius_sq_eq, bkFrobenius_sq_eq]
      have hinv : ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      simp only [hinv, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg]
      ring
    unfold bkCartanT bkCartanZ; rw [hf]
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g⁻¹
  rw [hinv_t] at hg
  have hrot : (∫ x, ((sphCocycle g⁻¹ x : ℂ) ^ (-z)) ∂liftSphereProb) =
      ∫ x, ((sphCocycle (bkCartanA (bkCartanT g)) x : ℂ) ^ (-z)) ∂liftSphereProb := by
    rw [hg]
    have h1 (x : BisectorSphere) : sphCocycle (k₁.val * bkCartanA (bkCartanT g) * k₂.val) x =
        sphCocycle (bkCartanA (bkCartanT g)) (rotation (liftSU2SphereIso k₂) x) := by
      rw [sphCocycle_mul, sphCocycle_mul, sphCocycle_k, sphCocycle_k, one_mul, mul_one,
        liftBoundaryAction_su2_eq_rotation]
    simp_rw [h1]
    exact liftSphereProb_rotation_integral (liftSU2SphereIso k₂)
      (fun y => ((sphCocycle (bkCartanA (bkCartanT g)) y : ℂ) ^ (-z)))
  rw [hrot]
  set t := bkCartanT g
  have harg (x : BisectorSphere) : sphCocycle (bkCartanA t) x =
      Real.exp t * (1 - (1 - x.val 2) / 2) + Real.exp (-t) * ((1 - x.val 2) / 2) := by
    rw [sphCocycle_cartanA, Real.cosh_eq, Real.sinh_eq]; ring
  simp_rw [harg]
  let D (u : ℝ) : ℝ := Real.exp t * (1 - u) + Real.exp (-t) * u
  have hD_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : 0 < D u := by
    dsimp [D]
    by_cases hu0 : u = 0
    · subst hu0; simp [Real.exp_pos]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have h1 : 0 ≤ Real.exp t * (1 - u) := mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hu.2)
      have h2 : 0 < Real.exp (-t) * u := mul_pos (Real.exp_pos (-t)) hu_pos
      linarith
  have hD_cont : Continuous D :=
    (continuous_const.mul (continuous_const.sub continuous_id)).add (continuous_const.mul continuous_id)
  let F (u : ℝ) : ℂ := ((max (Real.exp (-t)) (D u) : ℝ) : ℂ) ^ (-z)
  have hF_cont : Continuous F :=
    Continuous.cpow (Complex.continuous_ofReal.comp (continuous_const.max hD_cont))
      continuous_const fun u => Or.inl (by simp [lt_of_lt_of_le (Real.exp_pos (-t)) (le_max_left _ _)])
  have hD_ge {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : Real.exp (-t) ≤ D u := by
    dsimp [D]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [bkCartanT_nonneg g])
    nlinarith [hu.1, hu.2]
  have hpt : (∫ x : BisectorSphere, ((D ((1 - x.val 2) / 2) : ℝ) : ℂ) ^ (-z) ∂liftSphereProb) =
      ∫ x : BisectorSphere, F ((1 - x.val 2) / 2) ∂liftSphereProb := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : (1 - x.val 2) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have hn : ‖x.val‖ = 1 := (dist_zero_right _).symm.trans x.property
      have h2 := abs_le.mp (by simpa [hn, Real.norm_eq_abs] using PiLp.norm_apply_le x.val 2)
      constructor <;> linarith
    simp [F, max_eq_right (hD_ge hx)]
  rw [hpt, sph_coord2_integral hF_cont]
  have hu_eq : (∫ u in (0 : ℝ)..1, F u) = ∫ u in (0 : ℝ)..1, ((D u : ℝ) : ℂ) ^ (-z) :=
    intervalIntegral.integral_congr fun u hu => by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
      simp [F, max_eq_right (hD_ge hu')]
  rw [hu_eq]
  split_ifs with ht0 hz1
  · simp [D, ht0]
  · subst hz1
    have htpos : 0 < t := lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0)
    have hsinh_ne : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr htpos).ne'
    have hd_real (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x => Real.log (D x) / (-2 * Real.sinh t)) ((D u)⁻¹) u := by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
      have hD' : HasDerivAt D (-2 * Real.sinh t) u := by
        have h1 : HasDerivAt (fun x => Real.exp t * (1 - x)) (-Real.exp t) u := by
          simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (Real.exp t)
        have h2 : HasDerivAt (fun x => Real.exp (-t) * x) (Real.exp (-t)) u := by
          simpa using (hasDerivAt_id u).const_mul (Real.exp (-t))
        convert h1.add h2 using 1; rw [Real.sinh_eq]; ring
      convert (hD'.log (hD_pos hu').ne').div_const (-2 * Real.sinh t) using 1
      field_simp [hsinh_ne, (hD_pos hu').ne']
    have hcr : (∫ u in (0 : ℝ)..1, ((D u : ℝ) : ℂ) ^ (-(1 : ℂ))) =
        ((∫ u in (0 : ℝ)..1, (D u)⁻¹ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Complex.cpow_neg_one, Complex.ofReal_inv]
    rw [hcr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_real]
    · simp only [D, sub_self, mul_zero, zero_add, mul_one, sub_zero, add_zero, Real.log_exp]
      congr 1; field_simp [hsinh_ne]; ring
    · exact (hD_cont.continuousOn.inv₀ fun u hu => (hD_pos hu).ne').intervalIntegrable_of_Icc (by norm_num)
  · have htpos : 0 < t := lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0)
    have hsinh_ne : (Real.sinh t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr htpos).ne'
    have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hpow_exp (u : ℝ) (hu : 0 < D u) (w : ℂ) :
        ((D u : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log (D u) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
        ← Complex.ofReal_log hu.le, mul_comm]
    have hd_c (u : ℝ) (hu : u ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun x : ℝ => Complex.exp ((1 - z) * (Real.log (D x) : ℂ)) / ((1 - z) * (-2 * (Real.sinh t : ℂ))))
          (((D u : ℝ) : ℂ) ^ (-z)) u := by
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
      have hD' : HasDerivAt D (-2 * Real.sinh t) u := by
        have h1 : HasDerivAt (fun x => Real.exp t * (1 - x)) (-Real.exp t) u := by
          simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (Real.exp t)
        have h2 : HasDerivAt (fun x => Real.exp (-t) * x) (Real.exp (-t)) u := by
          simpa using (hasDerivAt_id u).const_mul (Real.exp (-t))
        convert h1.add h2 using 1; rw [Real.sinh_eq]; ring
      have hlog' : HasDerivAt (fun x : ℝ => (Real.log (D x) : ℂ)) (((-2 * Real.sinh t) / D u : ℝ) : ℂ) u := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hD'.log (hD_pos hu').ne')
      have hexp' := (Complex.hasDerivAt_exp _).comp u (hlog'.const_mul (1 - z))
      have hden : (1 - z) * (-2 * (Real.sinh t : ℂ)) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (mul_ne_zero (by norm_num) hsinh_ne)
      refine (hexp'.div_const ((1 - z) * (-2 * (Real.sinh t : ℂ)))).congr_deriv ?_
      rw [hpow_exp u (hD_pos hu') (-z)]
      have hsplit : Complex.exp ((1 - z) * (Real.log (D u) : ℂ)) =
          Complex.exp ((-z) * (Real.log (D u) : ℂ)) * ((D u : ℝ) : ℂ) := by
        have hDu_exp : ((D u : ℝ) : ℂ) = Complex.exp (Real.log (D u) : ℂ) := by
          rw [← Complex.ofReal_exp, Real.exp_log (hD_pos hu')]
        rw [hDu_exp, ← Complex.exp_add]; congr 1; ring
      rw [hsplit]
      have hDu_ne : ((D u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hD_pos hu').ne'
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      field_simp [hden, hDu_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_c]
    · simp only [D, sub_self, mul_zero, zero_add, mul_one, sub_zero, add_zero, Real.log_exp]
      simp only [Complex.ofReal_neg]
      have h1 : Complex.exp ((1 - z) * -(t : ℂ)) = Complex.exp ((z - 1) * (t : ℂ)) := by congr 1; ring
      have h2 : Complex.exp ((1 - z) * (t : ℂ)) = Complex.exp (-(z - 1) * (t : ℂ)) := by congr 1; ring
      rw [h1, h2]; field_simp [hz_ne, hsinh_ne]; ring
    · exact (ContinuousOn.cpow (Complex.continuous_ofReal.comp_continuousOn hD_cont.continuousOn)
        continuousOn_const fun u hu => Or.inl (by simp [hD_pos hu])).intervalIntegrable_of_Icc (by norm_num)

theorem sph_cocycle_rpow_integral (α : ℝ) (g : BKSpinGroup) :
    (∫ x, sphCocycle g⁻¹ x ^ (-α) ∂liftSphereProb) =
      if bkCartanT g = 0 then 1
      else if α = 1 then bkCartanT g / Real.sinh (bkCartanT g)
      else Real.sinh ((α - 1) * bkCartanT g) / ((α - 1) * Real.sinh (bkCartanT g)) := by
  have hc := sph_cocycle_cpow_integral (α : ℂ) g
  have hint : Integrable (fun x => sphCocycle g⁻¹ x ^ (-α)) liftSphereProb :=
    ((sphCocycle_continuous g⁻¹).rpow continuous_const fun x =>
      Or.inl (sphCocycle_pos g⁻¹ x).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hlhs : (∫ x, ((sphCocycle g⁻¹ x : ℂ) ^ (-(α : ℂ))) ∂liftSphereProb) =
      ((∫ x, sphCocycle g⁻¹ x ^ (-α) ∂liftSphereProb : ℝ) : ℂ) := by
    have hof := Complex.ofRealCLM.integral_comp_comm hint
    conv_rhs => rw [← Complex.ofRealCLM_apply]
    rw [← hof]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.ofRealCLM_apply]
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (sphCocycle_pos g⁻¹ x).le]
  rw [hlhs] at hc
  apply Complex.ofReal_injective; rw [hc]
  split_ifs with ht0 hα1 hα1'
  · rfl
  · rfl
  · exact (hα1' (Complex.ofReal_injective (by simpa using hα1))).elim
  · exact (hα1 (by (expose_names; exact Complex.ofReal_eq_one.mpr h))).elim
  · rw [Real.sinh_eq ((α - 1) * bkCartanT g)]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg]
    ring
    (field_simp; dsimp only [Complex.ofReal]; rfl)

theorem psActSph_spherical_comp {s : ℝ} (hs1 : 1 < s) (_hs2 : s < 2) (g : BKSpinGroup) :
    sphInner (psActSph (s : ℂ) g (fun _ => 1)) (fun _ => 1) = bkSphericalCoefficient s g := by
  unfold sphInner psActSph
  have hint : Integrable (fun x => sphCocycle g⁻¹ x ^ (-s)) liftSphereProb :=
    ((sphCocycle_continuous g⁻¹).rpow continuous_const fun x =>
      Or.inl (sphCocycle_pos g⁻¹ x).ne').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hlhs : (∫ x, star (((sphCocycle g⁻¹ x : ℂ) ^ (-(s : ℂ))) * 1) * 1 ∂liftSphereProb) =
      ((∫ x, sphCocycle g⁻¹ x ^ (-s) ∂liftSphereProb : ℝ) : ℂ) := by
    have hof := Complex.ofRealCLM.integral_comp_comm hint
    conv_rhs => rw [← Complex.ofRealCLM_apply]
    rw [← hof]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.ofRealCLM_apply, mul_one]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (sphCocycle_pos g⁻¹ x).le,
      Complex.star_def, Complex.conj_ofReal]
  rw [hlhs, sph_cocycle_rpow_integral s g]
  have hdef : bkSphericalCoefficient s g =
      if bkCartanT g = 0 then (1 : ℂ)
      else ((Real.sinh ((s - 1) * bkCartanT g) / ((s - 1) * Real.sinh (bkCartanT g)) : ℝ) : ℂ) := rfl
  rw [hdef]
  split_ifs with ht0 hs_eq
  · simp
  · linarith
  · rfl

theorem psActSph_spherical_temp (r : ℝ) (g : BKSpinGroup) :
    sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (fun _ => 1)) (fun _ => 1) =
      (bkTemperedSpherical r g : ℂ) := by
  unfold sphInner psActSph
  have hstar (x : BisectorSphere) :
      star (((sphCocycle g⁻¹ x : ℂ) ^ (-(1 + (r : ℂ) * Complex.I))) * 1) * 1 =
        (sphCocycle g⁻¹ x : ℂ) ^ (-(1 - (r : ℂ) * Complex.I)) := by
    have hpos : 0 < sphCocycle g⁻¹ x := sphCocycle_pos g⁻¹ x
    rw [mul_one, mul_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), Complex.star_def,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hpos.le, Complex.conj_ofReal]
    congr 1
    simp only [map_neg, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp_rw [hstar]
  rw [sph_cocycle_cpow_integral (1 - (r : ℂ) * Complex.I) g]
  have hiff : (1 - (r : ℂ) * Complex.I = 1) ↔ r = 0 := by
    simp [sub_eq_self, Complex.I_ne_zero]
  simp only [hiff]
  have hdef : (bkTemperedSpherical r g : ℂ) =
      if bkCartanT g = 0 then 1
      else if r = 0 then ((bkCartanT g / Real.sinh (bkCartanT g) : ℝ) : ℂ)
      else ((Real.sin (r * bkCartanT g) / (r * Real.sinh (bkCartanT g)) : ℝ) : ℂ) := by
    unfold bkTemperedSpherical
    by_cases ht : bkCartanT g = 0 <;> by_cases hr : r = 0 <;> simp [ht, hr]
  rw [hdef]
  split_ifs with ht0 hr0
  · rfl
  · rfl
  · have hsin : Complex.exp (-(r : ℂ) * Complex.I * (bkCartanT g : ℂ)) -
        Complex.exp (-(-(r : ℂ) * Complex.I) * (bkCartanT g : ℂ)) =
        -2 * Complex.I * (Real.sin (r * bkCartanT g) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : -(r : ℂ) * Complex.I * (bkCartanT g : ℂ) = -(((r * bkCartanT g : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have h2 : -(-(r : ℂ) * Complex.I) * (bkCartanT g : ℂ) = ((r * bkCartanT g : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      ring_nf; rw [hI2]; ring
    have hsub : 1 - (r : ℂ) * Complex.I - 1 = -(r : ℂ) * Complex.I := by ring
    rw [hsub, hsin]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    have hsinhC : (Real.sinh (bkCartanT g) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0))).ne'
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [hrC, hsinhC, Complex.I_ne_zero]

/-- Complementary-series Riesz/Knapp–Stein intertwiner `I_s` on `S²` for `1 < s < 2`. -/
def compIntertwiner (s : ℝ) (f : BisectorSphere → ℂ) (x : BisectorSphere) : ℂ :=
  ∫ y, (((s - 1) * ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1) : ℝ) : ℂ) *
    f y ∂liftSphereProb

theorem compIntertwiner_kernel_integrable {s : ℝ} (hs1 : 1 < s) (_hs2 : s < 2)
    (x : BisectorSphere) :
    Integrable (fun y : BisectorSphere =>
      (s - 1) * ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1))
      liftSphereProb := by
  have hw := powerWeight_integrable (s - 1) (sub_pos.mpr hs1)
  have hraw := HarmonicIntegral.raw_polynomial_latitude_integrable (1 : MvPolynomial (Fin 3) ℂ)
    (fun u => (s - 1) * u ^ ((s - 1) - 1)) hw x
  have hre := hraw.re.congr
    (g := fun y : rawSphere => (s - 1) * ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1))
    (Filter.Eventually.of_forall fun y => by
      simp [HarmonicIntegral.rawLatitudeKernel, HarmonicIntegral.rawPolynomialSphere])
  have hcast (m₁ m₂ : MeasurableSpace BisectorSphere) (h : m₁ = m₂)
      (μ : @Measure BisectorSphere m₁) (f : BisectorSphere → ℝ) :
      (letI := m₁; Integrable f μ) → (letI := m₂; Integrable f (liftCastMeasure h μ)) := by
    subst h; exact id
  exact hcast _ _ liftSphere_measurable_eq.symm rawSphereArea _ hre

theorem compIntertwiner_one {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (x : BisectorSphere) :
    compIntertwiner s (fun _ => 1) x = 1 := by
  unfold compIntertwiner
  rw [liftSphereProb_integral_eq_raw]
  have hw := powerWeight_integrable (s - 1) (sub_pos.mpr hs1)
  have hfk := raw_polynomial_funkHecke 0 (1 : MvPolynomial (Fin 3) ℂ)
    ⟨MvPolynomial.isHomogeneous_one _ _, by simp [polynomialLaplacian]⟩
    (fun u => (s - 1) * u ^ ((s - 1) - 1)) hw x
  have hbeta := shiftedLegendre_beta 0 (s - 1) (sub_pos.mpr hs1) (by linarith)
  simp only [HarmonicIntegral.rawLatitudeKernel, HarmonicIntegral.rawPolynomialSphere, map_one, mul_one,
    Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.prod_empty] at hfk hbeta
  simpa [hbeta] using hfk

theorem compIntertwiner_symm {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {f h : BisectorSphere → ℂ} (hf : Continuous f) (hh : Continuous h) :
    sphInner (compIntertwiner s f) h = sphInner f (compIntertwiner s h) := by
  let K (x y : BisectorSphere) : ℝ :=
    (s - 1) * ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1)
  have hK_nn (x y : BisectorSphere) : 0 ≤ K x y :=
    mul_nonneg (sub_pos.mpr hs1).le (Real.rpow_nonneg (by
      have hx : ‖(x : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans x.property
      have hy : ‖(y : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans y.property
      have hcs := real_inner_le_norm (x : rawAmbient) (y : rawAmbient)
      rw [hx, hy, mul_one] at hcs; linarith) _)
  have hK_sym (x y : BisectorSphere) : K x y = K y x := by simp [K, real_inner_comm]
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hF_meas : AEStronglyMeasurable (fun p : BisectorSphere × BisectorSphere =>
      (K p.1 p.2 : ℂ) * star (f p.2) * h p.1) (liftSphereProb.prod liftSphereProb) := by
    have hK_meas : Measurable (fun p : BisectorSphere × BisectorSphere => K p.1 p.2) := by
      have hd : Continuous (fun p : BisectorSphere × BisectorSphere =>
          (1 - inner ℝ (p.1 : rawAmbient) (p.2 : rawAmbient)) / 2) :=
        (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd))).div_const 2
      exact measurable_const.mul (hd.measurable.pow_const ((s - 1) - 1))
    exact ((Complex.continuous_ofReal.measurable.comp hK_meas).mul
      ((hf.star.comp continuous_snd).measurable)).mul (hh.comp continuous_fst).measurable
        |>.aestronglyMeasurable
  have hK_int (x : BisectorSphere) : (∫ y, K x y ∂liftSphereProb) = 1 := by
    have h1 := congrArg Complex.re (compIntertwiner_one hs1 hs2 x)
    rw [compIntertwiner, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm] at h1
    · simpa [K] using h1
    · exact (Complex.ofRealCLM.integrable_comp (compIntertwiner_kernel_integrable hs1 hs2 x)).mul_const 1
  have hF_int : Integrable (fun p : BisectorSphere × BisectorSphere =>
      (K p.1 p.2 : ℂ) * star (f p.2) * h p.1) (liftSphereProb.prod liftSphereProb) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · refine ((compIntertwiner_kernel_integrable hs1 hs2 x).mul_const (max Mf 0 * max Mh 0)).mono'
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (compIntertwiner_kernel_integrable hs1 hs2 x).aestronglyMeasurable).mul
            hf.star.aestronglyMeasurable).mul_const (h x))
        (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn x y), norm_star]
      have hf' : ‖f y‖ ≤ max Mf 0 := (hMf y (Set.mem_univ y)).trans (le_max_left _ _)
      have hh' : ‖h x‖ ≤ max Mh 0 := (hMh x (Set.mem_univ x)).trans (le_max_left _ _)
      have hKnn : 0 ≤ K x y := hK_nn x y
      have hMf0 : 0 ≤ max Mf 0 := le_max_right _ _
      calc K x y * ‖f y‖ * ‖h x‖ ≤ K x y * max Mf 0 * max Mh 0 := by gcongr
        _ = K x y * (max Mf 0 * max Mh 0) := by ring
    · refine (integrable_const (max Mf 0 * max Mh 0)).mono'
        (hF_meas.norm.integral_prod_right') (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hle : (∫ y, ‖(K x y : ℂ) * star (f y) * h x‖ ∂liftSphereProb) ≤
          ∫ y, K x y * (max Mf 0 * max Mh 0) ∂liftSphereProb := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((compIntertwiner_kernel_integrable hs1 hs2 x).mul_const _) (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK_nn x y), norm_star]
        have hf' : ‖f y‖ ≤ max Mf 0 := (hMf y (Set.mem_univ y)).trans (le_max_left _ _)
        have hh' : ‖h x‖ ≤ max Mh 0 := (hMh x (Set.mem_univ x)).trans (le_max_left _ _)
        have hKnn : 0 ≤ K x y := hK_nn x y
        have hMf0 : 0 ≤ max Mf 0 := le_max_right _ _
        calc K x y * ‖f y‖ * ‖h x‖ ≤ K x y * max Mf 0 * max Mh 0 := by gcongr
          _ = K x y * (max Mf 0 * max Mh 0) := by ring
      exact hle.trans_eq (by rw [integral_mul_const, hK_int x, one_mul])
  unfold sphInner compIntertwiner
  have hlhs : (∫ x, star (∫ y, (K x y : ℂ) * f y ∂liftSphereProb) * h x ∂liftSphereProb) =
      ∫ x, ∫ y, (K x y : ℂ) * star (f y) * h x ∂liftSphereProb ∂liftSphereProb := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.star_def, ← integral_conj, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp [map_mul])
  rw [hlhs, integral_integral_swap hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only [K]; rw [real_inner_comm]; ring)

theorem compIntertwiner_intertwine {s : ℝ} (_hs1 : 1 < s) (_hs2 : s < 2)
    (g : BKSpinGroup) {f : BisectorSphere → ℂ} (_hf : Continuous f) (x : BisectorSphere) :
    compIntertwiner s (psActSph (s : ℂ) g f) x =
      psActSph ((2 - s : ℝ) : ℂ) g (compIntertwiner s f) x := by
  unfold compIntertwiner psActSph
  rw [← sph_change_of_variables_any g]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hcancel : boundarySphereAction g⁻¹ (boundarySphereAction g y) = y := by
    rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]
  have hdist : (1 - inner ℝ (x : rawAmbient) (boundarySphereAction g y : rawAmbient)) / 2 =
      ((1 - inner ℝ (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)) / 2) *
        (sphCocycle g⁻¹ x / sphCocycle g y) := by
    have h := sph_conformal_dist g (boundarySphereAction g⁻¹ x) y
    have hgx : boundarySphereAction g (boundarySphereAction g⁻¹ x) = x := by
      rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
    rw [hgx] at h
    have hinv : sphCocycle g (boundarySphereAction g⁻¹ x) = (sphCocycle g⁻¹ x)⁻¹ := by
      simpa [inv_inv] using sphCocycle_inv_apply g⁻¹ x
    rw [h, hinv]; field_simp [(sphCocycle_pos g⁻¹ x).ne', (sphCocycle_pos g y).ne']
  rw [hcancel, hdist, sphCocycle_inv_apply]
  have hgx_pos : 0 < sphCocycle g⁻¹ x := sphCocycle_pos g⁻¹ x
  have hgy_pos : 0 < sphCocycle g y := sphCocycle_pos g y
  have hd_nn : 0 ≤ (1 - inner ℝ (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)) / 2 := by
    have h1 : ‖(boundarySphereAction g⁻¹ x : rawAmbient)‖ = 1 :=
      (dist_zero_right _).symm.trans (boundarySphereAction g⁻¹ x).property
    have h2 : ‖(y : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans y.property
    have hcs := real_inner_le_norm (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)
    rw [h1, h2, mul_one] at hcs; linarith
  rw [Real.mul_rpow hd_nn (div_nonneg hgx_pos.le hgy_pos.le), Real.div_rpow hgx_pos.le hgy_pos.le]
  have hc1 : ((sphCocycle g y)⁻¹ : ℂ) ^ (-(s : ℂ)) = ((sphCocycle g y ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (inv_pos.mpr hgy_pos).le,
      Real.inv_rpow hgy_pos.le, Real.rpow_neg hgy_pos.le, inv_inv]
  have hc2 : (sphCocycle g⁻¹ x : ℂ) ^ (-((2 - s : ℝ) : ℂ)) =
      ((sphCocycle g⁻¹ x ^ ((s - 1) - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hgx_pos.le]; congr 2; ring
  have hgy_cancel : sphCocycle g y ^ s * sphCocycle g y ^ (-2 : ℝ) / sphCocycle g y ^ ((s - 1) - 1) = 1 := by
    rw [← Real.rpow_add hgy_pos, ← Real.rpow_sub hgy_pos]
    have : s + -2 - (s - 1 - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  rw [Complex.ofReal_inv, hc1, hc2]
  calc (((s - 1) * (((1 - inner ℝ (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1) *
          (sphCocycle g⁻¹ x ^ ((s - 1) - 1) / sphCocycle g y ^ ((s - 1) - 1))) : ℝ) : ℂ) *
        (((sphCocycle g y ^ s : ℝ) : ℂ) * f y) * ((sphCocycle g y ^ (-2 : ℝ) : ℝ) : ℂ)
      = ((sphCocycle g⁻¹ x ^ ((s - 1) - 1) : ℝ) : ℂ) *
          ((((s - 1) * ((1 - inner ℝ (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1) : ℝ) : ℂ) *
            f y) * (((sphCocycle g y ^ s * sphCocycle g y ^ (-2 : ℝ) / sphCocycle g y ^ ((s - 1) - 1) : ℝ) : ℂ)) := by
          push_cast; ring
    _ = ((sphCocycle g⁻¹ x ^ ((s - 1) - 1) : ℝ) : ℂ) *
          ((((s - 1) * ((1 - inner ℝ (boundarySphereAction g⁻¹ x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1) : ℝ) : ℂ) *
            f y) := by rw [hgy_cancel]; simp

end PrincipalSeriesModel

/-! ## Section 3: `SU(2)` Characters, Spherical `K`-Type Projection `P_{2ℓ} = Q_ℓ`, and Model Bounds -/

section ModelKTypeBounds

def liftSU2Equiv : bkRayleighCompactSubgroup ≃ₜ* TauCeti.SU2 where
  toFun k := ⟨(k.val : BisectorMatrix), Matrix.mem_unitaryGroup_iff'.mpr k.property, k.val.det_coe⟩
  invFun u := ⟨Matrix.SpecialLinearGroup.mk u.val u.property.2,
    Matrix.mem_unitaryGroup_iff'.mp u.property.1⟩
  left_inv k := by ext i j; rfl
  right_inv u := by ext i j; rfl
  map_mul' _ _ := by ext i j; rfl
  continuous_toFun := Continuous.subtype_mk
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
      continuous_subtype_val) _
  continuous_invFun := by
    refine Continuous.subtype_mk
      ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous_iff.mpr ?_) _
    exact (continuous_subtype_val : Continuous (fun u : TauCeti.SU2 => (u.val : BisectorMatrix)))

instance : SecondCountableTopology TauCeti.SU2 :=
  liftSU2Equiv.symm.toHomeomorph.isEmbedding.secondCountableTopology

theorem liftSU2Equiv_mp :
    MeasurePreserving liftSU2Equiv liftKHaar (TauCeti.haarProb TauCeti.SU2) := by
  have hm : Measurable (liftSU2Equiv : bkRayleighCompactSubgroup → TauCeti.SU2) :=
    liftSU2Equiv.continuous.measurable
  refine ⟨hm, ?_⟩
  set μ := Measure.map liftSU2Equiv liftKHaar
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have : μ.IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_const_mul g) hm]
    have hc : ((fun x => g * x) ∘ (liftSU2Equiv : _ → _)) =
        ((liftSU2Equiv : _ → _) ∘ fun k => liftSU2Equiv.symm g * k) :=
      funext fun k => by simp [Function.comp, map_mul]
    rw [hc, ← Measure.map_map hm (measurable_const_mul _), map_mul_left_eq_self liftKHaar]⟩
  have : μ.IsOpenPosMeasure := ⟨fun U hU hne => by
    rw [Measure.map_apply hm hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact (hU.preimage liftSU2Equiv.continuous).measure_ne_zero liftKHaar
      ⟨liftSU2Equiv.symm y, by change liftSU2Equiv (liftSU2Equiv.symm y) ∈ U; rw [liftSU2Equiv.apply_symm_apply]; exact hy⟩⟩
  have : μ.IsHaarMeasure := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (TauCeti.haarProb TauCeti.SU2)

theorem liftSU2Char_continuous (m : ℕ) :
    Continuous (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ)) :=
  Complex.continuous_ofReal.comp ((Polynomial.Chebyshev.U ℝ m).continuous.comp
    (Complex.continuous_re.comp ((continuous_apply 0).comp
      ((continuous_apply 0).comp
        ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
          continuous_subtype_val)))))

theorem liftSU2Char_eq_symPower (m : ℕ) (k : bkRayleighCompactSubgroup) :
    (bkSU2Char m k : ℂ) = TauCeti.SU2.symPowerCharacter m (liftSU2Equiv k) := by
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
  have htr : Matrix.trace ((liftSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) / 2 =
      ((k.val 0 0).re : ℂ) := by
    have hv : Matrix.trace ((liftSU2Equiv k : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
        k.val 0 0 + k.val 1 1 := by rw [Matrix.trace, Fin.sum_univ_two]; rfl
    rw [hv, h11, Complex.star_def, Complex.add_conj]; push_cast; ring
  rw [htr]
  have hev := congrArg (Polynomial.eval (algebraMap ℝ ℂ (k.val 0 0).re))
    (Polynomial.Chebyshev.map_U (algebraMap ℝ ℂ) m)
  rw [Polynomial.eval_map_apply] at hev; exact hev

def liftSU2IrrepEquiv (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))))) :=
  (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel m) (TauCeti.SU2.continuous_symPowerModel m)).choose

def liftSU2IrrepModel (m : ℕ) : TauCeti.IrrepModel ℂ TauCeti.SU2 where
  dim := Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1)))
  rep := (liftSU2IrrepEquiv m).congr (TauCeti.SU2.symPowerModel m)
  continuous_rep := ContinuousLinearEquiv.continuous_congr (liftSU2IrrepEquiv m)
    (TauCeti.SU2.continuous_symPowerModel m)
  isUnitary := (ContRepresentation.exists_isUnitary_congr_euclideanSpace
    (TauCeti.SU2.symPowerModel m) (TauCeti.SU2.continuous_symPowerModel m)).choose_spec
  isIrreducible := ContinuousLinearEquiv.isIrreducible_congr (liftSU2IrrepEquiv m)
    (TauCeti.SU2.isIrreducible_symPowerModel m)

theorem liftSU2IrrepModel_char (m : ℕ) :
    ContRepresentation.character (liftSU2IrrepModel m).rep (liftSU2IrrepModel m).continuous_rep =
      TauCeti.SU2.symPowerCharacter m := by
  rw [← TauCeti.SU2.character_symPowerModel m]
  exact ContinuousLinearEquiv.character_congr (liftSU2IrrepEquiv m) (liftSU2IrrepModel m).continuous_rep

theorem liftSU2Char_conv_eq_ite (m n : ℕ) (k : bkRayleighCompactSubgroup) :
    ((m : ℂ) + 1) * ((n : ℂ) + 1) *
      ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂liftKHaar =
    if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0 := by
  have hpw : Pairwise fun i j : ℕ =>
      IsEmpty (_root_.ContRepresentation.Equiv (liftSU2IrrepModel i).rep (liftSU2IrrepModel j).rep) := by
    intro i j hij; refine ⟨fun e => hij ?_⟩
    have h1 := (TauCeti.SU2.symPowerModel i).congrEquiv (liftSU2IrrepEquiv i)
    have h2 := (TauCeti.SU2.symPowerModel j).congrEquiv (liftSU2IrrepEquiv j)
    exact (TauCeti.SU2.nonempty_equiv_symPower_iff i j).mp
      ⟨(TauCeti.SU2.symPowerModelEquiv i).trans
        ((ContRepresentation.nonempty_equiv_iff.mp ⟨h1.trans (e.trans h2.symm)⟩).some.trans
          (TauCeti.SU2.symPowerModelEquiv j).symm)⟩
  have hker (d : ℕ) (u : TauCeti.SU2) :
      ContRepresentation.isotypicKernel (liftSU2IrrepModel d).rep (liftSU2IrrepModel d).continuous_rep u =
        ((d : ℂ) + 1) * TauCeti.SU2.symPowerCharacter d u := by
    have hk_real : star (TauCeti.SU2.symPowerCharacter d u) = TauCeti.SU2.symPowerCharacter d u := by
      have hu := liftSU2Char_eq_symPower d (liftSU2Equiv.symm u)
      rw [liftSU2Equiv.apply_symm_apply] at hu; rw [← hu]; simp
    rw [ContRepresentation.isotypicKernel_apply, liftSU2IrrepModel_char, hk_real, finrank_euclideanSpace_fin]
    simp [liftSU2IrrepModel]
  have hconv := congrArg (fun f : C(TauCeti.SU2, ℂ) => f (liftSU2Equiv k))
    (RepresentationTheory.PeterWeylCharInterop.isotypicKernel_continuousConv_eq_ite
      liftSU2IrrepModel hpw m n)
  rw [TauCeti.continuousConv_apply_eq_integral_mul_inv] at hconv
  have hleft : (∫ h : bkRayleighCompactSubgroup,
      ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂liftKHaar) =
      ∫ y : TauCeti.SU2,
        ContRepresentation.isotypicKernel (liftSU2IrrepModel m).rep (liftSU2IrrepModel m).continuous_rep
          (liftSU2Equiv k * y⁻¹) *
        ContRepresentation.isotypicKernel (liftSU2IrrepModel n).rep (liftSU2IrrepModel n).continuous_rep y
          ∂TauCeti.haarProb TauCeti.SU2 := by
    conv_rhs =>
      rw [← MeasureTheory.integral_mul_right_eq_self _ (liftSU2Equiv k), ← MeasureTheory.integral_inv_eq_self]
    have hsub : (∫ u : TauCeti.SU2,
        ContRepresentation.isotypicKernel (liftSU2IrrepModel m).rep (liftSU2IrrepModel m).continuous_rep
          (liftSU2Equiv k * (u⁻¹ * liftSU2Equiv k)⁻¹) *
        ContRepresentation.isotypicKernel (liftSU2IrrepModel n).rep (liftSU2IrrepModel n).continuous_rep
          (u⁻¹ * liftSU2Equiv k) ∂TauCeti.haarProb TauCeti.SU2) =
        ∫ u : TauCeti.SU2,
          ((m : ℂ) + 1) * TauCeti.SU2.symPowerCharacter m u *
          (((n : ℂ) + 1) * TauCeti.SU2.symPowerCharacter n (u⁻¹ * liftSU2Equiv k))
            ∂TauCeti.haarProb TauCeti.SU2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun u => by
        simp only [hker, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul])
    rw [hsub, ← liftSU2Equiv_mp.integral_comp liftSU2Equiv.toHomeomorph.measurableEmbedding]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
      simp [liftSU2Char_eq_symPower, map_mul, map_inv])
  rw [show ((m : ℂ) + 1) * ((n : ℂ) + 1) *
        ∫ h, (bkSU2Char m h : ℂ) * (bkSU2Char n (h⁻¹ * k) : ℂ) ∂liftKHaar =
        ∫ h, ((m : ℂ) + 1) * (bkSU2Char m h : ℂ) *
          (((n : ℂ) + 1) * (bkSU2Char n (h⁻¹ * k) : ℂ)) ∂liftKHaar by
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring),
    hleft, hconv]
  split_ifs with hmn
  · subst hmn; rw [hker, ← liftSU2Char_eq_symPower]
  · simp

theorem liftSU2Char_abs_le (m : ℕ) (k : bkRayleighCompactSubgroup) :
    |bkSU2Char m k| ≤ (m : ℝ) + 1 := by
  have h2 := ContRepresentation.norm_character_apply_le
    (liftSU2IrrepModel m).rep (liftSU2IrrepModel m).continuous_rep
    (liftSU2IrrepModel m).isUnitary (liftSU2Equiv k)
  rw [liftSU2IrrepModel_char, ← liftSU2Char_eq_symPower m k, Complex.norm_real, Real.norm_eq_abs] at h2
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (liftSU2IrrepModel m).dim)) = m + 1 := by
    rw [finrank_euclideanSpace_fin]; exact finrank_euclideanSpace_fin
  rw [hdim] at h2; simpa using h2

theorem liftSU2Char_conj (m : ℕ) (k h : bkRayleighCompactSubgroup) :
    bkSU2Char m (k * h * k⁻¹) = bkSU2Char m h := by
  have h1 := liftSU2Char_eq_symPower m (k * h * k⁻¹)
  have h2 := liftSU2Char_eq_symPower m h
  rw [map_mul liftSU2Equiv, map_mul liftSU2Equiv, map_inv liftSU2Equiv] at h1
  have hconj : TauCeti.SU2.symPowerCharacter m (liftSU2Equiv k * liftSU2Equiv h * (liftSU2Equiv k)⁻¹) =
      TauCeti.SU2.symPowerCharacter m (liftSU2Equiv h) := by
    simp only [TauCeti.SU2.symPowerCharacter_apply]
    exact Representation.char_conj (TauCeti.SU2.symPower m) (liftSU2Equiv h) (liftSU2Equiv k)
  exact Complex.ofReal_injective (h1.trans (hconj.trans h2.symm))

theorem cos_pow_two_mul_avg (j : ℕ) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * (j + 1)) =
      ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) *
        ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * j)) := by
  have hd (φ : ℝ) (_ : φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
      HasDerivAt (fun t => Real.cos t ^ (2 * j + 1) * Real.sin t)
        ((2 * (j : ℝ) + 2) * Real.cos φ ^ (2 * (j + 1)) - (2 * (j : ℝ) + 1) * Real.cos φ ^ (2 * j)) φ := by
    have h1 := ((Real.hasDerivAt_cos φ).pow (2 * j + 1)).mul (Real.hasDerivAt_sin φ)
    refine h1.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq φ
    have hp1 : Real.cos φ ^ (2 * (j + 1)) = Real.cos φ ^ (2 * j) * Real.cos φ ^ 2 := by
      rw [← pow_add]; congr 1
    have hp2 : Real.cos φ ^ (2 * j + 1) * Real.cos φ = Real.cos φ ^ (2 * (j + 1)) := by
      rw [← pow_succ]; congr 1
    have hp3 : Real.cos φ ^ (2 * j + 1 - 1) = Real.cos φ ^ (2 * j) := by congr 1
    simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hp3]
    linear_combination -((2 * (j : ℝ) + 1) * Real.cos φ ^ (2 * j)) * hsc +
      (2 * (j : ℝ) + 1) * hp1 + hp2
  have hc1 : Continuous (fun y : ℝ => (2 * (j : ℝ) + 2) * Real.cos y ^ (2 * (j + 1))) := by fun_prop
  have hc2 : Continuous (fun y : ℝ => (2 * (j : ℝ) + 1) * Real.cos y ^ (2 * j)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc1.sub hc2).intervalIntegrable _ _)
  simp only [Real.sin_two_pi, mul_zero, Real.sin_zero, sub_self] at hint
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
  have hden : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hpi, hden]; linarith

theorem chebyshevU_eval_neg (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ m).eval (-x) = (-1 : ℝ) ^ m * (Polynomial.Chebyshev.U ℝ m).eval x := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [Polynomial.Chebyshev.U_zero]
    · simp [Polynomial.Chebyshev.U_one]
    · have hrec := Polynomial.Chebyshev.U_add_two ℝ k
      have h1 := congrArg (Polynomial.eval (-x)) hrec
      have h2 := congrArg (Polynomial.eval x) hrec
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h1 h2
      have hk1 := ih (k + 1) (by omega); have hk0 := ih k (by omega)
      change (Polynomial.Chebyshev.U ℝ (k + 2)).eval (-x) = _
      rw [show (k + 2 : ℕ) = ((k : ℤ) + 2) by omega] at *
      norm_cast at h1 h2
      erw [h1, h2, hk1, hk0, pow_succ, pow_succ]; ring

theorem chebyshevU_odd_avg_eq_zero (ℓ : ℕ) (r : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Polynomial.Chebyshev.U ℝ (2 * ℓ + 1)).eval (r * Real.cos φ)) = 0 := by
  let f (φ : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ (2 * ℓ + 1)).eval (r * Real.cos φ)
  have hper : Function.Periodic f (2 * Real.pi) := fun φ => by simp [f, Real.cos_add_two_pi]
  have hneg (φ : ℝ) : f (φ + Real.pi) = -f φ := by
    dsimp only [f]
    rw [Real.cos_add_pi, mul_neg]
    have h := chebyshevU_eval_neg (2 * ℓ + 1) (r * Real.cos φ)
    push_cast at h
    rw [h, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ + Real.pi) := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa [zero_add, add_comm Real.pi] using (hper.intervalIntegral_add_eq Real.pi 0).symm
  have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), f (φ + Real.pi)) = -∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
    simp_rw [hneg, intervalIntegral.integral_neg]
  linarith

theorem chebyshevU_even_avg_eq_shiftedLegendre (ℓ : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (Polynomial.Chebyshev.U ℝ (2 * ℓ)).eval (Real.sqrt (1 - u) * Real.cos φ) =
      (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u := by
  let W (j : ℕ) : ℝ := (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * j)
  have hW_odd (j : ℕ) : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * j + 1)) = 0 := by
    have hper : Function.Periodic (fun φ => Real.cos φ ^ (2 * j + 1)) (2 * Real.pi) :=
      fun φ => by simp [Real.cos_add_two_pi]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * j + 1)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (φ + Real.pi) ^ (2 * j + 1) := by
      rw [intervalIntegral.integral_comp_add_right (fun φ => Real.cos φ ^ (2 * j + 1)) Real.pi]
      simpa [zero_add, add_comm Real.pi] using (hper.intervalIntegral_add_eq Real.pi 0).symm
    have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (φ + Real.pi) ^ (2 * j + 1)) =
        -∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ ^ (2 * j + 1) := by
      simp_rw [Real.cos_add_pi, Odd.neg_pow ⟨j, rfl⟩, intervalIntegral.integral_neg]
    linarith
  set U := Polynomial.Chebyshev.U ℝ (2 * ℓ)
  let N := U.natDegree / 2 + 1
  let R : Polynomial ℝ := ∑ j ∈ Finset.range N, Polynomial.C (U.coeff (2 * j) * W j) * Polynomial.X ^ j
  have hR_coeff (j : ℕ) : R.coeff j = U.coeff (2 * j) * W j := by
    change (Polynomial.lcoeff ℝ j) R = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rfl
    · have hgt : U.natDegree < 2 * j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hR_eval {t : ℝ} (ht : 0 ≤ t) :
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), U.eval (Real.sqrt t * Real.cos φ) =
        R.eval t := by
    have hexp (φ : ℝ) : U.eval (Real.sqrt t * Real.cos φ) =
        ∑ k ∈ Finset.range (U.natDegree + 1), U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k) := by
      rw [Polynomial.eval_eq_sum_range]; refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]
    simp_rw [hexp]
    have hsum_int : ∀ s : Finset ℕ,
        Continuous (fun φ => ∑ k ∈ s, U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k)) ∧
        (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ k ∈ s, U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k)) =
        ∑ k ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi), U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k) := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨continuous_const, by simp⟩
      | insert a s ha ih =>
        have hca : Continuous (fun φ => U.coeff a * (Real.sqrt t ^ a * Real.cos φ ^ a)) := by fun_prop
        refine ⟨(hca.add ih.1).congr fun φ => by simp [Finset.sum_insert ha], ?_⟩
        simp_rw [Finset.sum_insert ha]
        rw [intervalIntegral.integral_add (hca.intervalIntegrable _ _) (ih.1.intervalIntegrable _ _), ih.2]
    rw [(hsum_int _).2, Finset.mul_sum]
    have hR_sum : R.eval t = ∑ j ∈ Finset.range N, U.coeff (2 * j) * W j * t ^ j := by
      change (Polynomial.evalRingHom t) R = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [hR_sum]
    have hsplit : ∑ k ∈ Finset.range (U.natDegree + 1),
          (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k) =
        ∑ k ∈ Finset.range (2 * N),
          (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
            U.coeff k * (Real.sqrt t ^ k * Real.cos φ ^ k) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      have hgt : U.natDegree < k := by simp [Finset.mem_range] at hk; omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    have hsum2 : ∀ (M : ℕ) (g : ℕ → ℝ),
        ∑ k ∈ Finset.range (2 * M), g k = ∑ j ∈ Finset.range M, (g (2 * j) + g (2 * j + 1)) := by
      intro M g; induction M with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [hsplit, hsum2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hodd : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        U.coeff (2 * j + 1) * (Real.sqrt t ^ (2 * j + 1) * Real.cos φ ^ (2 * j + 1))) = 0 := by
      simp_rw [← mul_assoc, intervalIntegral.integral_const_mul, hW_odd j, mul_zero]
    have heven : (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        U.coeff (2 * j) * (Real.sqrt t ^ (2 * j) * Real.cos φ ^ (2 * j)) =
        U.coeff (2 * j) * W j * t ^ j := by
      simp_rw [← mul_assoc, intervalIntegral.integral_const_mul]
      rw [pow_mul, Real.sq_sqrt ht]; dsimp [W]; ring
    rw [hodd, mul_zero, add_zero, heven]
  have hR_ode : Polynomial.X * (1 - Polynomial.X) * R.derivative.derivative +
      (1 - 2 * Polynomial.X) * R.derivative +
      Polynomial.C ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * R = 0 := by
    ext j
    have hUeq : Polynomial.Chebyshev.U ℝ ((2 * ℓ : ℕ) : ℤ) = U := by
      dsimp [U]
    have hUode : U.derivative.derivative - Polynomial.X ^ 2 * U.derivative.derivative -
        Polynomial.C (3 : ℝ) * (Polynomial.X * U.derivative) =
        -Polynomial.C (((2 * ℓ : ℕ) : ℝ) * (((2 * ℓ : ℕ) : ℝ) + 2)) * U := by
      have h := chebyshevU_ode (2 * ℓ)
      rw [hUeq] at h
      have h3 : (3 : Polynomial ℝ) = Polynomial.C (3 : ℝ) := (map_ofNat Polynomial.C 3).symm
      rw [h3] at h
      linear_combination h
    have hU := congrArg (fun p : Polynomial ℝ => p.coeff (2 * j)) hUode
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_neg,
      neg_mul, Polynomial.coeff_neg] at hU
    have hcU : ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * U.coeff (2 * (j + 1)) =
        (4 * (j : ℝ) * ((j : ℝ) + 1) - 4 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * U.coeff (2 * j) := by
      have h1 : (U.derivative.derivative).coeff (2 * j) =
          ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * U.coeff (2 * (j + 1)) := by
        simp only [Polynomial.coeff_derivative]; push_cast; ring_nf
      have h2 : (Polynomial.X ^ 2 * U.derivative.derivative).coeff (2 * j) =
          (2 * (j : ℝ)) * (2 * (j : ℝ) - 1) * U.coeff (2 * j) := by
        cases j with
        | zero => simp
        | succ k =>
          rw [Polynomial.coeff_X_pow_mul']
          simp only [show 2 ≤ 2 * (k + 1) by omega, ↓reduceIte, show 2 * (k + 1) - 2 = 2 * k by omega,
            Polynomial.coeff_derivative]
          push_cast; ring_nf
      have h3 : (Polynomial.X * U.derivative).coeff (2 * j) = (2 * (j : ℝ)) * U.coeff (2 * j) := by
        cases j with
        | zero => simp
        | succ k =>
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
          push_cast; ring_nf
      rw [h1, h2, h3] at hU; push_cast at hU ⊢; linarith
    have hWrec : ((2 * (j : ℝ) + 2) * W (j + 1)) = (2 * (j : ℝ) + 1) * W j := by
      have h := cos_pow_two_mul_avg j; dsimp [W]
      have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
      have hden : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hpi, hden] at h ⊢; linarith
    have hRrec : ((j : ℝ) + 1) ^ 2 * R.coeff (j + 1) =
        ((j : ℝ) * ((j : ℝ) + 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * R.coeff j := by
      rw [hR_coeff (j + 1), hR_coeff j]
      have hpos : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
      have hmul : 4 * (2 * (j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 * (U.coeff (2 * (j + 1)) * W (j + 1))) =
          4 * (2 * (j : ℝ) + 1) * (((j : ℝ) * ((j : ℝ) + 1) - (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * (U.coeff (2 * j) * W j)) := by
        have h1 : 4 * (2 * (j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2 * (U.coeff (2 * (j + 1)) * W (j + 1))) =
            (((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ) * U.coeff (2 * (j + 1))) * ((2 * (j : ℝ) + 2) * W (j + 1)) := by
          push_cast; ring
        rw [h1, hcU, hWrec]; ring
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hpos) hmul
    have hop : Polynomial.X * (1 - Polynomial.X) * R.derivative.derivative +
          (1 - 2 * Polynomial.X) * R.derivative =
        Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * R.derivative) := by
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X]; ring
    rw [hop, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hcoeff_op : (Polynomial.derivative (Polynomial.X * (1 - Polynomial.X) * R.derivative)).coeff j =
        ((j : ℝ) + 1) ^ 2 * R.coeff (j + 1) - (j : ℝ) * ((j : ℝ) + 1) * R.coeff j := by
      have he : Polynomial.X * (1 - Polynomial.X) * R.derivative =
          Polynomial.X * R.derivative - Polynomial.X ^ 2 * R.derivative := by ring
      rw [he, Polynomial.coeff_derivative, Polynomial.coeff_sub]
      cases j with
      | zero =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
        simp [Polynomial.coeff_derivative]
      | succ m =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul']
        simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega,
          Polynomial.coeff_derivative]
        push_cast; ring
    rw [hcoeff_op]; linarith
  let Q : Polynomial ℝ := R.comp (1 - Polynomial.X)
  have hQ_ode : Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * Q = 0 := by
    have hd1 : Q.derivative = -(R.derivative.comp (1 - Polynomial.X)) := by
      simp [Q, Polynomial.derivative_comp]
    have hd2 : Q.derivative.derivative = R.derivative.derivative.comp (1 - Polynomial.X) := by
      rw [hd1, Polynomial.derivative_neg, Polynomial.derivative_comp]; simp
    rw [hd2, hd1]
    have hc := congrArg (fun p : Polynomial ℝ => p.comp (1 - Polynomial.X)) hR_ode
    simp only [Polynomial.zero_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.C_comp, Polynomial.ofNat_comp] at hc
    dsimp only [Q]; linear_combination hc
  have hunique := Kontorovich.Vendored.DZ.ComplexFractionalInverse.FunkHecke.CircleAverage.polynomial_shiftedLegendre_ode_unique ℓ Q hQ_ode
  have hQ0 : Q.eval 0 = 1 := by
    have hq : Q.eval 0 = R.eval 1 := by simp [Q, Polynomial.eval_comp]
    rw [hq, ← hR_eval (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [Real.sqrt_one, one_mul]
    have hU_sin (n : ℕ) (φ : ℝ) :
        (Polynomial.Chebyshev.U ℝ n).eval (Real.cos φ) * Real.sin φ = Real.sin (((n : ℝ) + 1) * φ) := by
      induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases k with _ | _ | m
        · simp [Polynomial.Chebyshev.U_zero]
        · simp only [zero_add, Nat.cast_one, Polynomial.Chebyshev.U_one]
          rw [show ((1 : ℝ) + 1) * φ = 2 * φ by ring, Real.sin_two_mul]
          simp [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]; ring
        · have hrec := congrArg (Polynomial.eval (Real.cos φ)) (Polynomial.Chebyshev.U_add_two ℝ m)
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at hrec
          have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) + 2 := by omega
          have hm1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          rw [hm2, hrec, sub_mul, mul_assoc, ← hm1, h1, h0]
          have hadd := Real.sin_add (((m : ℝ) + 1 + 1) * φ) φ
          have hsub := Real.sin_sub (((m : ℝ) + 1 + 1) * φ) φ
          have he1 : ((m : ℝ) + 1 + 1) * φ + φ = (((m + 1 + 1 : ℕ) : ℝ) + 1) * φ := by push_cast; ring
          have he2 : ((m : ℝ) + 1 + 1) * φ - φ = ((m : ℝ) + 1) * φ := by ring
          rw [he1] at hadd; rw [he2] at hsub; push_cast at *; linarith
    have hind : ∀ n : ℕ, (1 / (2 * Real.pi)) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (Polynomial.Chebyshev.U ℝ (2 * n)).eval (Real.cos φ) = 1 := by
      intro n; induction n with
      | zero =>
        simp [Polynomial.Chebyshev.U_zero]; field_simp [Real.pi_ne_zero]
      | succ k ih =>
        have hdiff (φ : ℝ) :
            (Polynomial.Chebyshev.U ℝ (2 * ((k + 1 : ℕ) : ℤ))).eval (Real.cos φ) -
              (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ))).eval (Real.cos φ) =
            2 * Real.cos ((2 * (k : ℝ) + 2) * φ) := by
          have hcont1 : Continuous (fun t => (Polynomial.Chebyshev.U ℝ (2 * ((k + 1 : ℕ) : ℤ))).eval (Real.cos t) -
              (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ))).eval (Real.cos t)) := by fun_prop
          have hcont2 : Continuous (fun t => 2 * Real.cos ((2 * (k : ℝ) + 2) * t)) := by fun_prop
          have hdense : Dense {t : ℝ | Real.sin t ≠ 0} := by
            rw [dense_iff_closure_eq]; ext t; simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
            intro ε hε
            by_cases ht : Real.sin t = 0
            · have hmin : 0 < min (ε / 2) (Real.pi / 2) := lt_min (by positivity) (by positivity [Real.pi_pos])
              refine ⟨t + min (ε / 2) (Real.pi / 2), ?_, ?_⟩
              · rw [Set.mem_ofPred_eq, Real.sin_add, ht, zero_mul, zero_add]
                have hcos : Real.cos t ≠ 0 := by
                  intro hc; have hsc := Real.sin_sq_add_cos_sq t; rw [ht, hc] at hsc; norm_num at hsc
                have hle : min (ε / 2) (Real.pi / 2) < Real.pi :=
                  (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
                exact mul_ne_zero hcos (Real.sin_pos_of_pos_of_lt_pi hmin hle).ne'
              · rw [Real.dist_eq, abs_of_neg (by linarith)]
                linarith [min_le_left (ε / 2) (Real.pi / 2)]
            · exact ⟨t, ht, by simpa using hε⟩
          refine congrFun (Continuous.ext_on hdense hcont1 hcont2 fun t ht => ?_) φ
          apply mul_right_cancel₀ ht
          have hU1 := hU_sin (2 * (k + 1)) t
          have hU0 := hU_sin (2 * k) t
          rw [show ((2 * (k + 1) : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hU1
          rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring] at hU0
          rw [sub_mul, hU1, hU0]
          have h1 := Real.sin_add ((2 * (k : ℝ) + 2) * t) t
          have h2 := Real.sin_sub ((2 * (k : ℝ) + 2) * t) t
          have he1 : (2 * (k : ℝ) + 2) * t + t = ((2 * (k + 1) : ℕ) + 1 : ℝ) * t := by push_cast; ring
          have he2 : (2 * (k : ℝ) + 2) * t - t = ((2 * k : ℕ) + 1 : ℝ) * t := by push_cast; ring
          rw [he1] at h1; rw [he2] at h2; linarith
        have hzero : (∫ φ in (0 : ℝ)..(2 * Real.pi), 2 * Real.cos ((2 * (k : ℝ) + 2) * φ)) = 0 := by
          have hd (φ : ℝ) (_ : φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
              HasDerivAt (fun t => (2 / (2 * (k : ℝ) + 2)) * Real.sin ((2 * (k : ℝ) + 2) * t))
                (2 * Real.cos ((2 * (k : ℝ) + 2) * φ)) φ := by
            have h1 := (Real.hasDerivAt_sin ((2 * (k : ℝ) + 2) * φ)).comp φ
              (by simpa using (hasDerivAt_id φ).const_mul (2 * (k : ℝ) + 2))
            refine (h1.const_mul (2 / (2 * (k : ℝ) + 2))).congr_deriv ?_
            have hne : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
            field_simp [hne]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun x => 2 * Real.cos ((2 * (k : ℝ) + 2) * x)).intervalIntegrable _ _)]
          have hsin : Real.sin ((2 * (k : ℝ) + 2) * (2 * Real.pi)) = 0 := by
            rw [show (2 * (k : ℝ) + 2) * (2 * Real.pi) = ((2 * (2 * k + 2) : ℕ) : ℝ) * Real.pi by push_cast; ring]
            exact Real.sin_nat_mul_pi _
          simp [hsin]
        have hstep : (∫ φ in (0 : ℝ)..(2 * Real.pi), (Polynomial.Chebyshev.U ℝ (2 * ((k + 1 : ℕ) : ℤ))).eval (Real.cos φ)) =
            ∫ φ in (0 : ℝ)..(2 * Real.pi), (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ))).eval (Real.cos φ) := by
          have hsub : (∫ φ in (0 : ℝ)..(2 * Real.pi),
                ((Polynomial.Chebyshev.U ℝ (2 * ((k + 1 : ℕ) : ℤ))).eval (Real.cos φ) -
                  (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ))).eval (Real.cos φ))) = 0 := by
            simpa only [hdiff] using hzero
          rw [intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun φ => (Polynomial.Chebyshev.U ℝ (2 * ((k + 1 : ℕ) : ℤ))).eval (Real.cos φ)).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun φ => (Polynomial.Chebyshev.U ℝ (2 * (k : ℤ))).eval (Real.cos φ)).intervalIntegrable _ _)] at hsub
          linarith
        rw [hstep, ih]
    exact hind ℓ
  rw [hR_eval (by linarith [hu.2]), show R.eval (1 - u) = Q.eval u by simp [Q, Polynomial.eval_comp],
    hunique, hQ0, map_one, one_mul, Polynomial.eval_map]

/-- The `m`-th `SU(2)` isotypic projection on `C(S², ℂ)`. -/
def sphKProj (m : ℕ) (f : BisectorSphere → ℂ) (x : BisectorSphere) : ℂ :=
  ((m : ℂ) + 1) * ∫ k : bkRayleighCompactSubgroup,
    (bkSU2Char m k : ℂ) * f (boundarySphereAction k.val⁻¹ x) ∂liftKHaar

theorem sphKProj_continuous (m : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f) :
    Continuous (sphKProj m f) := by
  unfold sphKProj
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => ((m : ℝ) + 1) * max M 0) ?_ ?_
    (integrable_const _) ?_)
  · intro x
    have hk0 : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
        continuous_subtype_val
    have hk : Continuous (fun k : bkRayleighCompactSubgroup => ((k⁻¹).val : BisectorMatrix)) := by
      (expose_names; exact Continuous.matrix_adjugate hk0)
    have hM' : Continuous (fun k : bkRayleighCompactSubgroup =>
        ((k⁻¹).val : BisectorMatrix) * liftPauli x.val * ((k⁻¹).val : BisectorMatrix)ᴴ) :=
      (hk.mul continuous_const).mul (continuous_matrix fun i j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hk)))
    have hact : Continuous (fun k : bkRayleighCompactSubgroup => boundarySphereAction k.val⁻¹ x) := by
      simp_rw [← Subgroup.coe_inv, liftBoundaryAction_su2_eq_rotation]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun k : bkRayleighCompactSubgroup => liftSU2AdVec k⁻¹ x.val)
      exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp (continuous_pi fun i =>
        match i with
        | 0 => Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM'))
        | 1 => Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM'))
        | 2 => Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hM')))
    exact ((liftSU2Char_continuous m).mul (hf.comp hact)).aestronglyMeasurable
  · refine fun x => Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (liftSU2Char_abs_le m k) ((hM _ (Set.mem_univ _)).trans (le_max_left M 0))
      (norm_nonneg _) (by positivity)
  · exact Filter.Eventually.of_forall fun k =>
      continuous_const.mul (hf.comp (boundarySphereAction_continuous k.val⁻¹))

theorem sphKProj_u1_avg (m : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f) (x : BisectorSphere) :
    sphKProj m f x = ((m : ℂ) + 1) *
      ∫ k : bkRayleighCompactSubgroup,
        (((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Polynomial.Chebyshev.U ℝ m).eval
            (Real.sqrt ((1 + inner ℝ (x : rawAmbient)
              (boundarySphereAction ((Classical.choose (liftExists_su2_map_northPole x) * k⁻¹).val) liftNorthPole : rawAmbient)) / 2) *
            Real.cos φ) : ℝ) : ℂ) *
        f (boundarySphereAction ((Classical.choose (liftExists_su2_map_northPole x) * k⁻¹).val) liftNorthPole)
        ∂liftKHaar := by
  set kx := Classical.choose (liftExists_su2_map_northPole x)
  have hkx : boundarySphereAction kx.val liftNorthPole = x :=
    Classical.choose_spec (liftExists_su2_map_northPole x)
  unfold sphKProj
  refine congrArg (((m : ℂ) + 1) * ·) ?_
  have hconj : (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) * f (boundarySphereAction k.val⁻¹ x) ∂liftKHaar) =
      ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) *
        f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar := by
    rw [← integral_mul_left_eq_self (μ := liftKHaar) _ kx, ← integral_mul_right_eq_self (μ := liftKHaar) _ kx⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    have hch : bkSU2Char m (kx * (k * kx⁻¹)) = bkSU2Char m k := by
      simpa [mul_assoc] using liftSU2Char_conj m kx k
    rw [hch, ← hkx, ← boundarySphereAction_mul]
    have hg : (kx * (k * kx⁻¹)).val⁻¹ * kx.val = (kx * k⁻¹).val := by
      simp [Subgroup.coe_mul, mul_assoc]
    rw [hg]
  rw [hconj]
  let t (φ : ℝ) : bkRayleighCompactSubgroup := ⟨bkKCurve 0 φ, bkKCurve_mem_compact 0 φ⟩
  have ht_fix (φ : ℝ) : boundarySphereAction (t φ).val⁻¹ liftNorthPole = liftNorthPole := by
    apply spinLine_injective
    have hnp : spinLine liftNorthPole = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, liftNorthPole]
    rw [spinLine_boundarySphereAction, boundaryProjectorAction, hnp]
    have ht_inv : (t φ).val⁻¹ = bkKCurve 0 (-φ) := (bkKCurve_neg 0 φ).symm
    have hact : bisectorHyperbolicAction (t φ).val⁻¹ !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
      rw [ht_inv]; unfold bisectorHyperbolicAction
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [bkKCurve, bkKMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      have hsc : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
        exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq φ] : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1)
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hc1 : Complex.cos (φ : ℂ) = (Real.cos φ : ℂ) := (Complex.ofReal_cos φ).symm
      have hs1 : Complex.sin (φ : ℂ) = (Real.sin φ : ℂ) := (Complex.ofReal_sin φ).symm
      rw [hc1, hs1, Complex.conj_ofReal, Complex.conj_ofReal]
      linear_combination hsc - (Real.sin φ : ℂ) ^ 2 * hI2
    rw [hact]; simp [Matrix.trace_fin_two]
  have hshift (φ : ℝ) :
      (∫ k, (bkSU2Char m k : ℂ) * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar) =
      ∫ k, (bkSU2Char m (t φ * k) : ℂ) * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar := by
    rw [← integral_mul_left_eq_self (μ := liftKHaar) _ (t φ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    have hpt : boundarySphereAction (kx * (t φ * k)⁻¹).val liftNorthPole =
        boundarySphereAction (kx * k⁻¹).val liftNorthPole := by
      calc boundarySphereAction (kx * (t φ * k)⁻¹).val liftNorthPole
          = boundarySphereAction (kx * k⁻¹).val (boundarySphereAction (t φ).val⁻¹ liftNorthPole) := by
              rw [← boundarySphereAction_mul]
              have hg : (kx * (t φ * k)⁻¹).val = (kx * k⁻¹).val * (t φ).val⁻¹ := by
                simp [Subgroup.coe_mul, mul_assoc]
              rw [hg]
        _ = boundarySphereAction (kx * k⁻¹).val liftNorthPole := by rw [ht_fix φ]
    rw [hpt]
  have havg : (∫ k, (bkSU2Char m k : ℂ) * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ k, (bkSU2Char m (t φ * k) : ℂ) * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar := by
    simp_rw [← hshift, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ← mul_assoc]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity [Real.pi_pos])
    push_cast; field_simp [hpi]
  rw [havg]
  have hcont_t : Continuous t := Continuous.subtype_mk
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous_iff.mpr (by
      refine continuous_matrix fun i j => ?_
      match i, j with
      | 0, 0 =>
        change Continuous fun φ : ℝ => (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).add
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin))
      | 0, 1 => exact continuous_const
      | 1, 0 => exact continuous_const
      | 1, 1 =>
        change Continuous fun φ : ℝ => (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ)
        exact (Complex.continuous_ofReal.comp Real.continuous_cos).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)))) _
  have hjoint : Continuous (fun p : ℝ × bkRayleighCompactSubgroup =>
      (bkSU2Char m (t p.1 * p.2) : ℂ) * f (boundarySphereAction (kx * p.2⁻¹).val liftNorthPole)) := by
    have hk0 : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
        continuous_subtype_val
    have hk : Continuous (fun k : bkRayleighCompactSubgroup => ((kx * k⁻¹).val : BisectorMatrix)) :=
      continuous_const.mul (Continuous.matrix_adjugate hk0)
    have hM : Continuous (fun k : bkRayleighCompactSubgroup =>
        ((kx * k⁻¹).val : BisectorMatrix) * liftPauli liftNorthPole.val * ((kx * k⁻¹).val : BisectorMatrix)ᴴ) :=
      (hk.mul continuous_const).mul (continuous_matrix fun i j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hk)))
    have hf2 : Continuous (fun k : bkRayleighCompactSubgroup =>
        f (boundarySphereAction (kx * k⁻¹).val liftNorthPole)) := by
      refine hf.comp ?_
      simp_rw [liftBoundaryAction_su2_eq_rotation]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun k : bkRayleighCompactSubgroup => liftSU2AdVec (kx * k⁻¹) liftNorthPole.val)
      exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp (continuous_pi fun i =>
        match i with
        | 0 => Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM))
        | 1 => Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM))
        | 2 => Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hM)))
    exact ((liftSU2Char_continuous m).comp ((hcont_t.comp continuous_fst).mul continuous_snd)).mul
      (hf2.comp continuous_snd)
  have hswap_int : Integrable (Function.uncurry fun φ k =>
      (bkSU2Char m (t φ * k) : ℂ) * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod liftKHaar) := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine Integrable.of_bound hjoint.aestronglyMeasurable (((m : ℝ) + 1) * max M 0)
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (liftSU2Char_abs_le m _) ((hM _ (Set.mem_univ _)).trans (le_max_left _ _))
      (norm_nonneg _) (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity [Real.pi_pos]),
    integral_integral_swap hswap_int, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le (by positivity [Real.pi_pos]),
    intervalIntegral.integral_mul_const, ← mul_assoc]
  refine congrArg (· * f (boundarySphereAction (kx * k⁻¹).val liftNorthPole)) ?_
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  have hre (φ : ℝ) : ((t φ * k).val 0 0).re =
      ‖(k.val : BisectorMatrix) 0 0‖ * Real.cos (φ + ((k.val : BisectorMatrix) 0 0).arg) := by
    have hmul : (t φ * k).val 0 0 = Complex.exp ((φ : ℂ) * Complex.I) * (k.val : BisectorMatrix) 0 0 := by
      simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        t, bkKCurve, bkKMatrix, Matrix.SpecialLinearGroup.coe_mk, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hexp := Complex.norm_mul_exp_arg_mul_I ((k.val : BisectorMatrix) 0 0)
    conv_lhs => rw [hmul, ← hexp]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    rw [show (φ : ℂ) * Complex.I + (((k.val : BisectorMatrix) 0 0).arg : ℂ) * Complex.I =
        ((φ + ((k.val : BisectorMatrix) 0 0).arg : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hnorm_eq : ‖(k.val : BisectorMatrix) 0 0‖ =
      Real.sqrt ((1 + inner ℝ (x : rawAmbient)
        (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient)) / 2) := by
    have hinner : inner ℝ (x : rawAmbient) (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient) =
        (boundarySphereAction k.val liftNorthPole).val 2 := by
      have h1 : (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient) =
          liftSU2SphereIso kx (boundarySphereAction k.val⁻¹ liftNorthPole : rawAmbient) := by
        rw [Subgroup.coe_mul, boundarySphereAction_mul, liftBoundaryAction_su2_eq_rotation]; rfl
      have h2 : (x : rawAmbient) = liftSU2SphereIso kx (liftNorthPole : rawAmbient) := by
        rw [← hkx, liftBoundaryAction_su2_eq_rotation]; rfl
      rw [h1, h2, (liftSU2SphereIso kx).inner_map_map]
      have h3 : (boundarySphereAction k.val⁻¹ liftNorthPole : rawAmbient) =
          (liftSU2SphereIso k).symm (liftNorthPole : rawAmbient) := by
        rw [← Subgroup.coe_inv, liftBoundaryAction_su2_eq_rotation]; rfl
      rw [h3, ← (liftSU2SphereIso k).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
        real_inner_comm]
      have h4 : (liftSU2SphereIso k (liftNorthPole : rawAmbient)) =
          (boundarySphereAction k.val liftNorthPole : rawAmbient) := by
        rw [liftBoundaryAction_su2_eq_rotation]; rfl
      rw [h4]; simp [liftNorthPole, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    rw [hinner, ← liftSU2_action_norm_sq_00 k, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm_eq]
  refine congrArg ((1 / (2 * Real.pi)) * ·) ?_
  simp_rw [bkSU2Char, hre]
  have hper : Function.Periodic (fun φ => (Polynomial.Chebyshev.U ℝ m).eval
      (‖(k.val : BisectorMatrix) 0 0‖ * Real.cos φ)) (2 * Real.pi) :=
    fun φ => by simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_add_right
    (fun φ => (Polynomial.Chebyshev.U ℝ m).eval (‖(k.val : BisectorMatrix) 0 0‖ * Real.cos φ))]
  simpa [zero_add, add_comm (((k.val : BisectorMatrix) 0 0).arg)] using
    hper.intervalIntegral_add_eq (((k.val : BisectorMatrix) 0 0).arg) 0

theorem sphKProj_odd_eq_zero (ℓ : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f)
    (x : BisectorSphere) : sphKProj (2 * ℓ + 1) f x = 0 := by
  rw [sphKProj_u1_avg (2 * ℓ + 1) hf x]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    chebyshevU_odd_avg_eq_zero, mul_zero, Complex.ofReal_zero, zero_mul, integral_zero]

theorem sphKProj_even_eq_legendre (ℓ : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f)
    (x : BisectorSphere) :
    sphKProj (2 * ℓ) f x = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) *
      ∫ y, (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
        ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℝ) : ℂ) * f y ∂liftSphereProb := by
  rw [sphKProj_u1_avg (2 * ℓ) hf x]
  have h1 : (((2 * ℓ : ℕ) : ℂ) + 1) = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h1]
  refine congrArg (((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) * ·) ?_
  set kx := Classical.choose (liftExists_su2_map_northPole x)
  have hpt (k : bkRayleighCompactSubgroup) :
      ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Polynomial.Chebyshev.U ℝ ((2 * ℓ : ℕ) : ℤ)).eval
          (Real.sqrt ((1 + inner ℝ (x : rawAmbient)
            (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient)) / 2) * Real.cos φ)) =
      (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
        ((1 - inner ℝ (x : rawAmbient) (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient)) / 2) := by
    set y := boundarySphereAction (kx * k⁻¹).val liftNorthPole
    have hy : (1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have hx : ‖(x : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans x.property
      have hy' : ‖(y : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans y.property
      have hcs := abs_real_inner_le_norm (x : rawAmbient) (y : rawAmbient)
      rw [hx, hy', mul_one] at hcs
      constructor <;> linarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
    have hsub : 1 - (1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2 =
        (1 + inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2 := by ring
    have hev := chebyshevU_even_avg_eq_shiftedLegendre ℓ hy
    rw [hsub] at hev
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hev
  simp_rw [hpt]
  have hgen (P : ℝ → ℝ) (hP : Continuous P) :
      (∫ k : bkRayleighCompactSubgroup,
        ((P ((1 - inner ℝ (x : rawAmbient) (boundarySphereAction (kx * k⁻¹).val liftNorthPole : rawAmbient)) / 2) : ℝ) : ℂ) *
          f (boundarySphereAction (kx * k⁻¹).val liftNorthPole) ∂liftKHaar) =
      ∫ y : BisectorSphere,
        ((P ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℝ) : ℂ) * f y ∂liftSphereProb :=
    liftKHaar_pushforward_sphere kx (F := fun y : BisectorSphere =>
        ((P ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℝ) : ℂ) * f y)
      ((Complex.continuous_ofReal.comp (hP.comp
        ((continuous_const.sub (continuous_const.inner continuous_subtype_val)).div_const 2))).mul hf)
  refine hgen (fun u => (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u) ?_
  have heq : (fun u : ℝ => (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u) =
      fun u => ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).eval u :=
    funext fun u => (Polynomial.eval_map (Int.castRingHom ℝ) u).symm
  rw [heq]
  exact ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).continuous

theorem zonal_legendre_funkHecke (ℓ : ℕ) (w : ℝ → ℝ)
    (hw : Integrable w (volume.restrict (Set.Icc (0 : ℝ) 1))) (x z : BisectorSphere) :
    (∫ y, (w ((1 - inner ℝ (z : rawAmbient) (y : rawAmbient)) / 2) : ℂ) *
        (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
          ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℝ) : ℂ) ∂liftSphereProb) =
      ((∫ u in Set.Icc (0 : ℝ) 1,
        w u * (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) : ℂ) *
        (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
          ((1 - inner ℝ (x : rawAmbient) (z : rawAmbient)) / 2) : ℝ) : ℂ) := by
  let p0 : MvPolynomial (Fin 3) ℂ := (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ ℓ
  have hp0 : p0 ∈ harmonicPolynomials ℓ := by
    refine ⟨?_, ?_⟩
    · have h1 : (MvPolynomial.X (R := ℂ) (0 : Fin 3) + MvPolynomial.C Complex.I * MvPolynomial.X 1).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X ℂ 0).add (by
          simpa using (MvPolynomial.isHomogeneous_C (Fin 3) Complex.I).mul (MvPolynomial.isHomogeneous_X ℂ 1))
      simpa using h1.pow ℓ
    · change (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p0)) = 0
      set L : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
      have hd0 : MvPolynomial.pderiv (0 : Fin 3) L = 1 := by simp [L, MvPolynomial.pderiv_X]
      have hd1 : MvPolynomial.pderiv (1 : Fin 3) L = MvPolynomial.C Complex.I := by
        simp [L, MvPolynomial.pderiv_X]
      have hd2 : MvPolynomial.pderiv (2 : Fin 3) L = 0 := by simp [L, MvPolynomial.pderiv_X]
      change (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i (L ^ ℓ))) = 0
      rcases ℓ with _ | _ | k
      · simp
      · simp [Fin.sum_univ_three, hd0, hd1, hd2]
      · simp only [Fin.sum_univ_three, MvPolynomial.pderiv_pow, hd0, hd1, hd2, mul_one, mul_zero,
          map_zero, add_zero, MvPolynomial.pderiv_mul]
        have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin 3) ℂ) ^ 2 = -1 := by
          rw [← map_pow, Complex.I_sq]
          simp
        simp only [Derivation.map_natCast, Derivation.map_one_eq_zero, MvPolynomial.pderiv_C,
          Nat.succ_sub_one, zero_mul, mul_zero, zero_add, add_zero]
        linear_combination (↑(k + 2) * ↑(k + 1) * L ^ k) * hI
  let N : ℕ := 2 * ℓ + 1
  let qN : MvPolynomial (Fin 3) ℂ := ((N : ℂ)⁻¹) •
    ∑ j : Fin N, RawFiniteFunkHecke.linearSubstitution
      (RawFiniteFunkHecke.orthogonalSubstitutionMatrix (RawFiniteFunkHecke.spin (2 * Real.pi * (j : ℝ) / N))) p0
  have hqN : qN ∈ harmonicPolynomials ℓ :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      RawFiniteFunkHecke.linearSubstitution_harmonic _
        (RawFiniteFunkHecke.orthogonalSubstitutionMatrix_orthogonal _) ℓ p0 hp0)
  have hqN_eval (y : rawSphere) : rawPolynomialSphere qN y =
      (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
        ((1 - inner ℝ RawFiniteFunkHecke.north (y : rawAmbient)) / 2) : ℝ) : ℂ) := by
    obtain ⟨g, hg⟩ := RawFiniteFunkHecke.exists_north_rotation y
    have hy_u : (1 - (y : rawAmbient) 0) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have hn : ‖(y : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans y.property
      have h0 := abs_le.mp (by simpa [hn, Real.norm_eq_abs] using PiLp.norm_apply_le (y : rawAmbient) 0)
      constructor <;> linarith
    set u := (1 - (y : rawAmbient) 0) / 2
    have hinner_north : (1 - inner ℝ RawFiniteFunkHecke.north (y : rawAmbient)) / 2 = u := by
      simp [RawFiniteFunkHecke.north, EuclideanSpace.inner_single_left, u]
    rw [hinner_north]
    let zC : ℂ := ⟨(y : rawAmbient) 1, (y : rawAmbient) 2⟩
    have hz_eq : RawFiniteFunkHecke.latitudePoint (.refl ℝ rawAmbient) u zC.arg = y := by
      have hrad : ‖zC‖ = Real.sqrt (4 * u * (1 - u)) := by
        have hy1 : (y : rawAmbient) 0 ^ 2 + ((y : rawAmbient) 1 ^ 2 + (y : rawAmbient) 2 ^ 2) = 1 := by
          have hn : ‖(y : rawAmbient)‖ ^ 2 = 1 := by rw [(dist_zero_right _).symm.trans y.property, one_pow]
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hn; linarith
        rw [Complex.norm_def]; congr 1; simp [Complex.normSq, zC, u]; nlinarith
      apply Subtype.ext; rw [RawFiniteFunkHecke.latitudePoint_val _ _ _ hy_u]
      ext i; fin_cases i
      · simp [RawFiniteFunkHecke.latitudeAmbient, u]; ring
      · simp [RawFiniteFunkHecke.latitudeAmbient, ← hrad, zC]
      · simp [RawFiniteFunkHecke.latitudeAmbient, ← hrad, zC]
    have havg_eq : rawPolynomialSphere qN y =
        ∫ θ : ℝ, RawFiniteFunkHecke.polynomialSphere p0
          (RawFiniteFunkHecke.latitudePoint (.refl ℝ rawAmbient) u θ) ∂RawFiniteFunkHecke.angleMeasure := by
      have hsum_q : rawPolynomialSphere qN y = ((N : ℂ)⁻¹) * ∑ j : Fin N,
          RawFiniteFunkHecke.polynomialSphere p0
            (RawFiniteFunkHecke.latitudePoint (.refl ℝ rawAmbient) u (zC.arg + 2 * Real.pi * (j : ℝ) / N)) := by
        simp only [rawPolynomialSphere, qN, Algebra.smul_def, map_mul, map_sum,
          MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, RawFiniteFunkHecke.polynomialSphere]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [RawFiniteFunkHecke.orthogonalSubstitution_eval]
        have hspin : RawFiniteFunkHecke.spin (2 * Real.pi * (j : ℝ) / N) (y : rawAmbient) =
            (RawFiniteFunkHecke.latitudePoint (.refl ℝ rawAmbient) u (zC.arg + 2 * Real.pi * (j : ℝ) / N) : rawAmbient) := by
          rw [← hz_eq, RawFiniteFunkHecke.latitudePoint_val _ _ _ hy_u, RawFiniteFunkHecke.latitudePoint_val _ _ _ hy_u]
          ext a; fin_cases a <;>
            simp [RawFiniteFunkHecke.spin, RawFiniteFunkHecke.spinMap, RawFiniteFunkHecke.latitudeAmbient,
              Real.cos_add, Real.sin_add] <;> ring
        rw [hspin]
      rw [hsum_q]
      set a : ℂ := ((1 - 2 * u : ℝ) : ℂ)
      set b : ℂ := Complex.I * ((Real.sqrt (4 * u * (1 - u)) : ℝ) : ℂ) / 2
      have hp0_lat (θ : ℝ) : RawFiniteFunkHecke.polynomialSphere p0
          (RawFiniteFunkHecke.latitudePoint (.refl ℝ rawAmbient) u θ) =
          ∑ r ∈ Finset.range (ℓ + 1), ∑ s ∈ Finset.range (r + 1),
            ((ℓ.choose r : ℂ) * (r.choose s : ℂ) * a ^ (ℓ - r) * b ^ r) *
              Complex.exp ((((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
        rw [RawFiniteFunkHecke.polynomialSphere, RawFiniteFunkHecke.latitudePoint_val _ _ _ hy_u]
        have hcos : ((Real.cos θ : ℝ) : ℂ) = (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
          rw [Complex.ofReal_cos, Complex.cos]
        have hbase : MvPolynomial.eval (fun i => ((RawFiniteFunkHecke.latitudeAmbient (.refl ℝ rawAmbient) u θ) i : ℂ))
            (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) =
            a + b * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by
          simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
            RawFiniteFunkHecke.latitudeAmbient, LinearIsometryEquiv.coe_refl, id_eq, PiLp.toLp_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul, hcos, a, b]; ring
        have hpoly : MvPolynomial.eval (fun i => ((RawFiniteFunkHecke.latitudeAmbient
          (.refl ℝ rawAmbient) u θ) i : ℂ)) p0 =
            (a + b * (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I))) ^ ℓ := by
          simp only [p0, map_pow, hbase]
        rw [hpoly, add_comm a, add_pow]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mul_pow, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs => ?_
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) ^ s * Complex.exp (-(θ : ℂ) * Complex.I) ^ (r - s) =
            Complex.exp ((((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
          have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hsub : ((r - s : ℕ) : ℂ) = (r : ℂ) - (s : ℂ) := Nat.cast_sub hsr
          rw [hsub]; push_cast; ring
        rw [← h1]; ring
      have hexp_eq (k : ℤ) (hk : |k| ≤ ℓ) :
          ((N : ℂ)⁻¹) * ∑ j : Fin N, Complex.exp (((k : ℂ) * ((zC.arg + 2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ)) * Complex.I) =
          ∫ θ : ℝ, Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) ∂RawFiniteFunkHecke.angleMeasure := by
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Int.cast_zero, zero_mul, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))]
          have hmass : RawFiniteFunkHecke.angleMeasure.real Set.univ = 1 := by
            rw [Measure.real_def, RawFiniteFunkHecke.angleMeasure, smul_apply,
              Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, smul_eq_mul,
              ENNReal.inv_mul_cancel (by positivity) (by finiteness), ENNReal.toReal_one]
          simp [integral_const, hmass]
        · have hlhs : ∑ j : Fin N, Complex.exp (((k : ℂ) * ((zC.arg + 2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ)) * Complex.I) = 0 := by
            set ζ : ℂ := Complex.exp (((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ) * Complex.I)
            have hζ_ne : ζ ≠ 1 := by
              intro h1
              obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
              have hre : (2 * Real.pi * (k : ℝ) / N) = m * (2 * Real.pi) := by
                have := congrArg Complex.im hm; simp at this; linarith
              have hdiv : (k : ℝ) = (m : ℝ) * (N : ℝ) := by
                have hpi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
                have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                field_simp [hpi, hN] at hre ⊢; linarith
              have hint : k = m * (N : ℤ) := by exact_mod_cast hdiv
              have hm0 : m ≠ 0 := fun h0 => hk0 (by rw [hint, h0, zero_mul])
              have h1m : 1 ≤ |m| := Int.one_le_abs hm0
              have habs : (N : ℤ) ≤ |k| := by
                rw [hint, abs_mul, abs_of_pos (by omega : (0 : ℤ) < N)]; nlinarith
              omega
            have hζN : ζ ^ N = 1 := by
              rw [← Complex.exp_nat_mul]
              have heq : (N : ℂ) * (((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ) * Complex.I) =
                  (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
                have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                push_cast; field_simp [hN]
              rw [heq]; exact Complex.exp_int_mul_two_pi_mul_I k
            have hfac : ∑ j : Fin N, Complex.exp (((k : ℂ) * ((zC.arg + 2 * Real.pi * (j : ℝ) / N : ℝ) : ℂ)) * Complex.I) =
                Complex.exp (((k : ℂ) * (zC.arg : ℂ)) * Complex.I) * ∑ j ∈ Finset.range N, ζ ^ j := by
              rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [hfac]
            have hgeom : (ζ - 1) * ∑ j ∈ Finset.range N, ζ ^ j = 0 := by
              rw [mul_geom_sum, hζN, sub_self]
            rw [(mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne), mul_zero]
          have hrhs : (∫ θ : ℝ, Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) ∂RawFiniteFunkHecke.angleMeasure) = 0 := by
            rw [RawFiniteFunkHecke.angleMeasure, integral_smul_measure, MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by positivity [Real.pi_pos])]
            have hkC : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk0) Complex.I_ne_zero
            have hd (θ : ℝ) (_ : θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
                HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * (t : ℂ)) * Complex.I) / ((k : ℂ) * Complex.I))
                  (Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) θ := by
              have h1 : HasDerivAt (fun t : ℝ => ((k : ℂ) * (t : ℂ)) * Complex.I) ((k : ℂ) * Complex.I) θ := by
                have h0 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_id θ))
                simpa [Function.comp_def] using (h0.const_mul (k : ℂ)).mul_const Complex.I
              simpa [mul_div_cancel_right₀ _ hkC] using (h1.cexp).div_const ((k : ℂ) * Complex.I)
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((show Continuous (fun x : ℝ => Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) by
                fun_prop).intervalIntegrable _ _)]
            have h2pi : Complex.exp (((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
              rw [show ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
                push_cast; ring]
              exact Complex.exp_int_mul_two_pi_mul_I k
            have he0 : Complex.exp (((k : ℂ) * ((0 : ℝ) : ℂ)) * Complex.I) = 1 := by simp
            rw [h2pi, he0, sub_self, smul_zero]

          rw [hlhs, hrhs, mul_zero]
      simp_rw [hp0_lat]
      rw [Finset.sum_comm, Finset.mul_sum]
      rw [integral_finsetSum _ fun r _ => by
        simp_rw [RawFiniteFunkHecke.angleMeasure]
        exact (integrable_finsetSum _ fun s _ =>
          (show Continuous (fun θ : ℝ => ((ℓ.choose r : ℂ) * (r.choose s : ℂ) * a ^ (ℓ - r) * b ^ r) *
            Complex.exp ((((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I)) by fun_prop
            ).continuousOn.integrableOn_compact isCompact_Icc).smul_measure (by
            exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos]))))]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      rw [integral_finsetSum _ fun s _ => (by
        have hcont : Continuous (fun θ : ℝ => ((ℓ.choose r : ℂ) * (r.choose s : ℂ) * a ^ (ℓ - r) * b ^ r) *
            Complex.exp ((((2 * (s : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I)) := by fun_prop
        rw [RawFiniteFunkHecke.angleMeasure]
        exact (show Integrable _ (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) from
          hcont.continuousOn.integrableOn_compact isCompact_Icc).smul_measure (by
            exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])))))]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℂ)⁻¹), mul_assoc, integral_const_mul]
      congr 1
      have hr' : r ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hs' : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      exact hexp_eq (2 * (s : ℤ) - (r : ℤ)) (abs_le.mpr ⟨by omega, by omega⟩)
    rw [havg_eq, RawFiniteFunkHecke.harmonic_latitude_average ℓ p0 hp0 (.refl ℝ rawAmbient) u hy_u]
    have hpn : RawFiniteFunkHecke.polynomialSphere p0
        ⟨RawFiniteFunkHecke.north, mem_sphere_zero_iff_norm.mpr RawFiniteFunkHecke.north_norm⟩ = 1 := by
      simp [RawFiniteFunkHecke.polynomialSphere, p0, RawFiniteFunkHecke.north, EuclideanSpace.single]
    simpa using congrArg (fun c : ℂ => ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) * c) hpn
  obtain ⟨gx, hgx⟩ := RawFiniteFunkHecke.exists_north_rotation x
  let qx : MvPolynomial (Fin 3) ℂ :=
    RawFiniteFunkHecke.linearSubstitution (RawFiniteFunkHecke.orthogonalSubstitutionMatrix gx.symm) qN
  have hqx : qx ∈ harmonicPolynomials ℓ :=
    RawFiniteFunkHecke.linearSubstitution_harmonic _
      (RawFiniteFunkHecke.orthogonalSubstitutionMatrix_orthogonal _) ℓ qN hqN
  have hqx_eval (y : rawSphere) : rawPolynomialSphere qx y =
      (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ)
        ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℝ) : ℂ) := by
    change RawFiniteFunkHecke.polynomialSphere qx y = _
    rw [RawFiniteFunkHecke.polynomialSphere, RawFiniteFunkHecke.orthogonalSubstitution_eval]
    let y' : rawSphere := ⟨gx.symm (y : rawAmbient), mem_sphere_zero_iff_norm.mpr
      (by rw [gx.symm.norm_map, mem_sphere_zero_iff_norm.mp y.property])⟩
    have h1 : MvPolynomial.eval (fun i => ((gx.symm (y : rawAmbient)) i : ℂ)) qN = rawPolynomialSphere qN y' := rfl
    rw [h1, hqN_eval y']
    congr 2; congr 1; congr 1
    rw [← hgx, ← gx.inner_map_map]; simp [y']
  rw [liftSphereProb_integral_eq_raw]
  have hfk := raw_polynomial_funkHecke ℓ qx hqx w hw z
  simpa only [HarmonicIntegral.rawLatitudeKernel, hqx_eval] using hfk

def compEig (s : ℝ) (ℓ : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 ℓ, (((j : ℝ) - (s - 1)) / ((j : ℝ) + (s - 1)))

theorem compEig_pos {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (ℓ : ℕ) : 0 < compEig s ℓ := by
  unfold compEig
  refine Finset.prod_pos fun j hj => div_pos ?_ ?_
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    linarith
  · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    linarith

theorem compIntertwiner_on_sphKProj {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (ℓ : ℕ)
    {f : BisectorSphere → ℂ} (hf : Continuous f) (x : BisectorSphere) :
    compIntertwiner s (sphKProj (2 * ℓ) f) x = (compEig s ℓ : ℂ) * sphKProj (2 * ℓ) f x := by
  let w (u : ℝ) : ℝ := (s - 1) * u ^ ((s - 1) - 1)
  have hw : Integrable w (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    powerWeight_integrable (s - 1) (sub_pos.mpr hs1)
  let P0 (u : ℝ) : ℝ := (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u
  have hP0c : Continuous P0 := by
    have heq : P0 = fun u => ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).eval u :=
      funext fun u => (Polynomial.eval_map (Int.castRingHom ℝ) u).symm
    rw [heq]; exact ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).continuous
  let P (a b : BisectorSphere) : ℝ := P0 ((1 - inner ℝ (a : rawAmbient) (b : rawAmbient)) / 2)
  have hP_cont : Continuous (fun p : BisectorSphere × BisectorSphere => (P p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hP0c.comp ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd))).div_const 2))
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hF_int : Integrable (fun p : BisectorSphere × BisectorSphere =>
      (w ((1 - inner ℝ (x : rawAmbient) (p.1 : rawAmbient)) / 2) : ℂ) * ((P p.1 p.2 : ℂ) * f p.2))
      (liftSphereProb.prod liftSphereProb) := by
    have hK := compIntertwiner_kernel_integrable hs1 hs2 x
    have hmeas : AEStronglyMeasurable (fun p : BisectorSphere × BisectorSphere =>
        (w ((1 - inner ℝ (x : rawAmbient) (p.1 : rawAmbient)) / 2) : ℂ) * ((P p.1 p.2 : ℂ) * f p.2))
        (liftSphereProb.prod liftSphereProb) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hK.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).mul
        (hP_cont.mul (hf.comp continuous_snd)).aestronglyMeasurable
    refine ((hK.norm.mul_const (max MP 0 * max Mf 0)).comp_fst liftSphereProb).mono' hmeas
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real]
    have hp1 : ‖(P p.1 p.2 : ℂ)‖ ≤ max MP 0 := (hMP p (Set.mem_univ p)).trans (le_max_left _ _)
    have hp2 : ‖f p.2‖ ≤ max Mf 0 := (hMf p.2 (Set.mem_univ _)).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hp1 hp2 (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
  unfold compIntertwiner
  simp_rw [sphKProj_even_eq_legendre ℓ hf]
  have hpull : (∫ y, (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) *
        (((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) * ∫ z, (P y z : ℂ) * f z ∂liftSphereProb) ∂liftSphereProb) =
      ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) *
        ∫ y, ∫ z, (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) *
          ((P y z : ℂ) * f z) ∂liftSphereProb ∂liftSphereProb := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hpull, integral_integral_swap hF_int, ← mul_assoc, mul_comm (compEig s ℓ : ℂ), mul_assoc]
  refine congrArg (((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) * ·) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have h1 : (∫ y, (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) *
        ((P y z : ℂ) * f z) ∂liftSphereProb) =
      (∫ y, (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) * (P z y : ℂ) ∂liftSphereProb) * f z := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      dsimp only
      have hsym : P y z = P z y := by simp [P, real_inner_comm]
      rw [hsym]; ring)
  rw [h1, zonal_legendre_funkHecke ℓ w hw z x, shiftedLegendre_beta ℓ (s - 1) (sub_pos.mpr hs1) (by linarith)]
  rw [real_inner_comm (z : rawAmbient) (x : rawAmbient)]
  dsimp only [compEig]; ring

theorem sphKProj_idem (m : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f) (x : BisectorSphere) :
    sphKProj m (sphKProj m f) x = sphKProj m f x := by
  unfold sphKProj
  have hswap : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ((m : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (bkSU2Char m (p.1⁻¹ * p.2) : ℂ) *
        f (boundarySphereAction p.2.val⁻¹ x)) (liftKHaar.prod liftKHaar) := by
    have hk0 : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
        continuous_subtype_val
    have hk : Continuous (fun k : bkRayleighCompactSubgroup => ((k⁻¹).val : BisectorMatrix)) :=
      Continuous.matrix_adjugate hk0
    have hM : Continuous (fun k : bkRayleighCompactSubgroup =>
        ((k⁻¹).val : BisectorMatrix) * liftPauli x.val * ((k⁻¹).val : BisectorMatrix)ᴴ) :=
      (hk.mul continuous_const).mul (continuous_matrix fun i j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hk)))
    have hf2 : Continuous (fun k : bkRayleighCompactSubgroup => f (boundarySphereAction k.val⁻¹ x)) := by
      refine hf.comp ?_
      simp_rw [← Subgroup.coe_inv, liftBoundaryAction_su2_eq_rotation]
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun k : bkRayleighCompactSubgroup => liftSU2AdVec k⁻¹ x.val)
      exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp (continuous_pi fun i =>
        match i with
        | 0 => Complex.continuous_re.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM))
        | 1 => Complex.continuous_im.comp ((continuous_apply 1).comp ((continuous_apply 0).comp hM))
        | 2 => Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hM)))
    have hinv_k : Continuous (fun k : bkRayleighCompactSubgroup => k⁻¹) :=
      Continuous.subtype_mk
        ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous_iff.mpr hk) _
    exact ((((continuous_const.mul ((liftSU2Char_continuous m).comp continuous_fst)).mul
      ((liftSU2Char_continuous m).comp ((hinv_k.comp continuous_fst).mul continuous_snd))).mul
      (hf2.comp continuous_snd))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner (k : bkRayleighCompactSubgroup) :
      (∫ h : bkRayleighCompactSubgroup, (bkSU2Char m h : ℂ) *
        f (boundarySphereAction h.val⁻¹ (boundarySphereAction k.val⁻¹ x)) ∂liftKHaar) =
      ∫ h : bkRayleighCompactSubgroup, (bkSU2Char m (k⁻¹ * h) : ℂ) *
        f (boundarySphereAction h.val⁻¹ x) ∂liftKHaar := by
    rw [← integral_mul_left_eq_self (μ := liftKHaar) _ k⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [← boundarySphereAction_mul]
    have hg : (k⁻¹ * h).val⁻¹ * k.val⁻¹ = h.val⁻¹ := by
      simp [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    rw [hg]
  have hlhs : ((m : ℂ) + 1) * ∫ k, (bkSU2Char m k : ℂ) *
        (((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) *
          f (boundarySphereAction h.val⁻¹ (boundarySphereAction k.val⁻¹ x)) ∂liftKHaar) ∂liftKHaar =
      ∫ k, ∫ h, ((m : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) *
        (bkSU2Char m (k⁻¹ * h) : ℂ) * f (boundarySphereAction h.val⁻¹ x) ∂liftKHaar ∂liftKHaar := by
    simp_rw [hinner]; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hlhs, integral_integral_swap hswap]
  have hrhs : (∫ h, ∫ k, ((m : ℂ) + 1) * ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) *
        (bkSU2Char m (k⁻¹ * h) : ℂ) * f (boundarySphereAction h.val⁻¹ x) ∂liftKHaar ∂liftKHaar) =
      ∫ h, (((m : ℂ) + 1) * (bkSU2Char m h : ℂ)) * f (boundarySphereAction h.val⁻¹ x) ∂liftKHaar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    have hconv := liftSU2Char_conv_eq_ite m m h; simp only [↓reduceIte] at hconv
    rw [← hconv, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  rw [hrhs, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

theorem shiftedLegendre_l2_norm (ℓ : ℕ) :
    (2 * (ℓ : ℝ) + 1) *
      ∫ u in Set.Icc (0 : ℝ) 1, ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u) ^ 2 = 1 := by
  let P (u : ℝ) : ℝ := (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u
  have hP_cont : Continuous P := by
    have heq : P = fun u => ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).eval u :=
      funext fun u => (Polynomial.eval_map (Int.castRingHom ℝ) u).symm
    rw [heq]; exact ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).continuous
  let f (y : BisectorSphere) : ℂ := (P ((1 - inner ℝ (liftNorthPole : rawAmbient) (y : rawAmbient)) / 2) : ℂ)
  have hf : Continuous f :=
    Complex.continuous_ofReal.comp (hP_cont.comp
      ((continuous_const.sub (continuous_const.inner continuous_subtype_val)).div_const 2))
  have hP0 : P 0 = 1 := by simp [P, Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]
  have hw : Integrable P (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hP_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hlam (z : BisectorSphere) : sphKProj (2 * ℓ) f z =
      (((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 : ℝ) : ℂ) * f z := by
    rw [sphKProj_even_eq_legendre ℓ hf z]
    have hfk := zonal_legendre_funkHecke ℓ P hw liftNorthPole z
    dsimp only [f]; rw [hfk, ← mul_assoc, ← Complex.ofReal_mul]
    simp_rw [sq, P]
  have hid := sphKProj_idem (2 * ℓ) hf liftNorthPole
  have h1 : sphKProj (2 * ℓ) (sphKProj (2 * ℓ) f) liftNorthPole =
      ((((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2) ^ 2 : ℝ) : ℂ) := by
    have hlin : sphKProj (2 * ℓ) (sphKProj (2 * ℓ) f) liftNorthPole =
        (((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 : ℝ) : ℂ) *
          sphKProj (2 * ℓ) f liftNorthPole := by
      have hfun : sphKProj (2 * ℓ) f =
          fun z => (((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 : ℝ) : ℂ) * f z :=
        funext hlam
      conv_lhs => rw [hfun]
      unfold sphKProj
      simp_rw [mul_left_comm (bkSU2Char _ _ : ℂ), integral_const_mul]; ring
    rw [hlin, hlam liftNorthPole]
    have hf0 : f liftNorthPole = 1 := by
      have hn : ‖(liftNorthPole : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans liftNorthPole.property
      simp [f, hn, hP0]
    rw [hf0, mul_one]; push_cast; ring
  have h2 : sphKProj (2 * ℓ) f liftNorthPole =
      (((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 : ℝ) : ℂ) := by
    rw [hlam liftNorthPole]
    have hn : ‖(liftNorthPole : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans liftNorthPole.property
    simp [f, hn, hP0]
  rw [h1, h2] at hid
  have hsq : ((2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2) ^ 2 =
      (2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 := Complex.ofReal_injective hid
  have hpos : 0 < ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
      (hP_cont.pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hP0]⟩
  have hlam_pos : 0 < (2 * (ℓ : ℝ) + 1) * ∫ u in Set.Icc (0 : ℝ) 1, P u ^ 2 := by positivity
  nlinarith

theorem sphKProj_sup_le (ℓ : ℕ) {f : BisectorSphere → ℂ} (hf : Continuous f)
    (x : BisectorSphere) :
    ‖sphKProj (2 * ℓ) f x‖ ≤
      Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (∫ y, ‖sphKProj (2 * ℓ) f y‖ ^ 2 ∂liftSphereProb) := by
  set F := sphKProj (2 * ℓ) f
  have hFc : Continuous F := sphKProj_continuous (2 * ℓ) hf
  have hrep : F x = sphKProj (2 * ℓ) F x := (sphKProj_idem (2 * ℓ) hf x).symm
  rw [hrep, sphKProj_even_eq_legendre ℓ hFc x]
  let P0 (u : ℝ) : ℝ := (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u
  have hP0c : Continuous P0 := by
    have heq : P0 = fun u => ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).eval u :=
      funext fun u => (Polynomial.eval_map (Int.castRingHom ℝ) u).symm
    rw [heq]; exact ((Polynomial.shiftedLegendre ℓ).map (Int.castRingHom ℝ)).continuous
  let P (y : BisectorSphere) : ℝ := P0 ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2)
  have hPc : Continuous P :=
    hP0c.comp ((continuous_const.sub (continuous_const.inner continuous_subtype_val)).div_const 2)
  have hPnorm : (∫ y, P y ^ 2 ∂liftSphereProb) = (2 * (ℓ : ℝ) + 1)⁻¹ := by
    have hfk := zonal_legendre_funkHecke ℓ P0
      (hP0c.continuousOn.integrableOn_compact isCompact_Icc) x x
    have hx1 : (1 - inner ℝ (x : rawAmbient) (x : rawAmbient)) / 2 = 0 := by
      have hn : ‖(x : rawAmbient)‖ = 1 := (dist_zero_right _).symm.trans x.property
      rw [real_inner_self_eq_norm_sq, hn]; norm_num
    have hP00 : (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) 0 = 1 := by
      simp [Polynomial.eval₂_at_zero, Polynomial.coeff_shiftedLegendre]
    rw [hx1, hP00, Complex.ofReal_one, mul_one] at hfk
    have hlhs : (∫ y, (P y : ℂ) * (P y : ℂ) ∂liftSphereProb) = ((∫ y, P y ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
      have hint : Integrable (fun y => P y ^ 2) liftSphereProb :=
        (hPc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hof := Complex.ofRealCLM.integral_comp_comm hint
      conv_rhs => rw [← Complex.ofRealCLM_apply]
      rw [← hof]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [sq])
    have hreal : (∫ y, P y ^ 2 ∂liftSphereProb) = ∫ u in Set.Icc (0 : ℝ) 1, P0 u ^ 2 := by
      apply Complex.ofReal_injective; rw [← hlhs, hfk]; congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by simp [P0, sq]
    rw [hreal]
    have hln := shiftedLegendre_l2_norm ℓ
    have hne : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]; linarith
  have hcs : (∫ y, |P y| * ‖F y‖ ∂liftSphereProb) ≤
      Real.sqrt (∫ y, P y ^ 2 ∂liftSphereProb) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) := by
    obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn hPc.abs.continuousOn
    obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.norm.continuousOn
    have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (by constructor <;> norm_num) (Filter.Eventually.of_forall fun y => abs_nonneg (P y))
      (Filter.Eventually.of_forall fun y => norm_nonneg (F y))
      (MemLp.of_bound (μ := liftSphereProb) hPc.abs.aestronglyMeasurable MP
        (Filter.Eventually.of_forall fun y => hMP y (Set.mem_univ _)))
      (MemLp.of_bound (μ := liftSphereProb) hFc.norm.aestronglyMeasurable MF
        (Filter.Eventually.of_forall fun y => hMF y (Set.mem_univ _)))
    simpa only [Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h1
  have hstep : ‖((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) * ∫ y, (P y : ℂ) * F y ∂liftSphereProb‖ ≤
      (2 * (ℓ : ℝ) + 1) * ∫ y, |P y| * ‖F y‖ ∂liftSphereProb := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [Real.norm_eq_abs])
  calc ‖((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) * ∫ y, (P y : ℂ) * F y ∂liftSphereProb‖
      ≤ (2 * (ℓ : ℝ) + 1) * (Real.sqrt (∫ y, P y ^ 2 ∂liftSphereProb) *
          Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb)) := hstep.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    _ = ((2 * (ℓ : ℝ) + 1) * Real.sqrt (2 * (ℓ : ℝ) + 1)⁻¹) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) := by
          rw [hPnorm]; ring
    _ = Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) := by
          congr 1
          rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (by positivity)).ne',
            Real.mul_self_sqrt (by positivity)]

theorem model_temp_ktype_bound (r : ℝ) (m n : ℕ) {f h : BisectorSphere → ℂ}
    (hf : Continuous f) (hh : Continuous h) (g : BKSpinGroup) :
    ‖sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m f)) (sphKProj n h)‖ ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) *
        Real.sqrt (∫ y, ‖sphKProj m f y‖ ^ 2 ∂liftSphereProb) *
        Real.sqrt (∫ y, ‖sphKProj n h y‖ ^ 2 ∂liftSphereProb) *
        bkHarishChandraXi g := by
  rcases Nat.even_or_odd m with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul ℓ, ← two_mul k]
      set F := sphKProj (2 * ℓ) f; set H := sphKProj (2 * k) h
      set Mf := Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb)
      set Mh := Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb)
      have hxi : (∫ x, sphCocycle g⁻¹ x ^ (-1 : ℝ) ∂liftSphereProb) = bkHarishChandraXi g := by
        simpa [bkHarishChandraXi] using sph_cocycle_rpow_integral 1 g
      have hnorm : ‖sphInner (psActSph (1 + (r : ℂ) * Complex.I) g F) H‖ ≤ Mf * Mh * bkHarishChandraXi g := by
        rw [← hxi, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint : Integrable (fun x => (Mf * Mh) * sphCocycle g⁻¹ x ^ (-1 : ℝ)) liftSphereProb :=
          (((sphCocycle_continuous g⁻¹).rpow continuous_const fun x => Or.inl (sphCocycle_pos g⁻¹ x).ne').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall fun x => ?_)
        simp only [norm_mul, norm_star, psActSph, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos (sphCocycle_pos g⁻¹ x),
          show (-(1 + (r : ℂ) * Complex.I)).re = -1 by simp]
        have hFx := sphKProj_sup_le ℓ hf (boundarySphereAction g⁻¹ x)
        have hHx := sphKProj_sup_le k hh x
        calc sphCocycle g⁻¹ x ^ (-1 : ℝ) * ‖F (boundarySphereAction g⁻¹ x)‖ * ‖H x‖
            ≤ sphCocycle g⁻¹ x ^ (-1 : ℝ) * Mf * Mh := by
              have hc : 0 ≤ sphCocycle g⁻¹ x ^ (-1 : ℝ) := Real.rpow_nonneg (sphCocycle_pos g⁻¹ x).le _
              have hMf0 : 0 ≤ Mf := by positivity
              gcongr
          _ = Mf * Mh * sphCocycle g⁻¹ x ^ (-1 : ℝ) := by ring
      have hsq1 : Real.sqrt (2 * (ℓ : ℝ) + 1) ≤ (2 * (ℓ : ℝ) + 1) := by
        have hge : (1 : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 1), Real.sqrt_nonneg (2 * (ℓ : ℝ) + 1)]
      have hsq2 : Real.sqrt (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) := by
        have hge : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1), Real.sqrt_nonneg (2 * (k : ℝ) + 1)]
      have hMf_le : Mf ≤ ((2 * ℓ : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) := by
        push_cast; exact mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
      have hMh_le : Mh ≤ ((2 * k : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) := by
        push_cast; exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
      calc ‖sphInner (psActSph (1 + (r : ℂ) * Complex.I) g F) H‖
          ≤ Mf * Mh * bkHarishChandraXi g := hnorm
        _ ≤ (((2 * ℓ : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb)) *
              (((2 * k : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb)) *
              bkHarishChandraXi g := by
            have hxi0 : 0 ≤ bkHarishChandraXi g := (bkHarishChandraXi_pos g).le
            gcongr
        _ = _ := by ring
    · have h0 : sphKProj (2 * k + 1) h = 0 := funext fun x => sphKProj_odd_eq_zero k hh x
      simp [h0, sphInner]
  · have h0 : sphKProj (2 * ℓ + 1) f = 0 := funext fun x => sphKProj_odd_eq_zero ℓ hf x
    simp [h0, psActSph, sphInner]

theorem model_comp_ktype_bound {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (m n : ℕ)
    {f h : BisectorSphere → ℂ} (hf : Continuous f) (hh : Continuous h) (g : BKSpinGroup) :
    ‖sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m f))) (sphKProj n h)‖ ≤
      ((m : ℝ) + 1) * ((n : ℝ) + 1) *
        Real.sqrt ((sphInner (compIntertwiner s (sphKProj m f)) (sphKProj m f)).re) *
        Real.sqrt ((sphInner (compIntertwiner s (sphKProj n h)) (sphKProj n h)).re) *
        (bkSphericalCoefficient s g).re := by
  have hdef : bkSphericalCoefficient s g =
      if bkCartanT g = 0 then (1 : ℂ)
      else ((Real.sinh ((s - 1) * bkCartanT g) / ((s - 1) * Real.sinh (bkCartanT g)) : ℝ) : ℂ) := rfl
  have hphi_s : (∫ x, sphCocycle g⁻¹ x ^ (-s) ∂liftSphereProb) = (bkSphericalCoefficient s g).re := by
    rw [sph_cocycle_rpow_integral s g, hdef]
    split_ifs with ht hs
    · simp
    · linarith
    · simp only [Complex.ofReal_re]
  have hphi_nn : 0 ≤ (bkSphericalCoefficient s g).re := by
    rw [← hphi_s]
    exact integral_nonneg (fun x => Real.rpow_nonneg (sphCocycle_pos g⁻¹ x).le _)
  rcases Nat.even_or_odd m with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul ℓ, ← two_mul k]
      set F := sphKProj (2 * ℓ) f; set H := sphKProj (2 * k) h
      have hFc : Continuous F := sphKProj_continuous (2 * ℓ) hf
      have hHc : Continuous H := sphKProj_continuous (2 * k) hh
      have hphi_2s : (∫ x, sphCocycle g⁻¹ x ^ (-(2 - s)) ∂liftSphereProb) = (bkSphericalCoefficient s g).re := by
        rw [sph_cocycle_rpow_integral (2 - s) g, hdef]
        split_ifs with ht0 hs_eq
        · simp
        · linarith
        · simp only [Complex.ofReal_re]
          have h1 : (2 - s - 1) * bkCartanT g = -((s - 1) * bkCartanT g) := by ring
          have h2 : (2 - s - 1) * Real.sinh (bkCartanT g) = -((s - 1) * Real.sinh (bkCartanT g)) := by ring
          rw [h1, h2, Real.sinh_neg, neg_div_neg_eq]
      have hbound_alpha (α : ℝ) (hα : (∫ x, sphCocycle g⁻¹ x ^ (-α) ∂liftSphereProb) = (bkSphericalCoefficient s g).re) :
          ‖sphInner (psActSph (α : ℂ) g F) H‖ ≤
            ((2 * ℓ : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 1 : ℝ) *
              Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) *
              (bkSphericalCoefficient s g).re := by
        set Mf := Real.sqrt (2 * (ℓ : ℝ) + 1) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb)
        set Mh := Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb)
        have hstep : ‖sphInner (psActSph (α : ℂ) g F) H‖ ≤ Mf * Mh * (bkSphericalCoefficient s g).re := by
          rw [← hα, ← integral_const_mul]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((((sphCocycle_continuous g⁻¹).rpow (continuous_const (y := -α)) fun x =>
              Or.inl (sphCocycle_pos g⁻¹ x).ne').integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).const_mul (Mf * Mh))
            (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_mul, norm_star, psActSph, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (sphCocycle_pos g⁻¹ x),
            show (-(α : ℂ)).re = -α by simp]
          have hFx := sphKProj_sup_le ℓ hf (boundarySphereAction g⁻¹ x)
          have hHx := sphKProj_sup_le k hh x
          calc sphCocycle g⁻¹ x ^ (-α) * ‖F (boundarySphereAction g⁻¹ x)‖ * ‖H x‖
              ≤ sphCocycle g⁻¹ x ^ (-α) * Mf * Mh := by
                have hpow : 0 ≤ sphCocycle g⁻¹ x ^ (-α) := Real.rpow_nonneg (sphCocycle_pos g⁻¹ x).le _
                gcongr
            _ = Mf * Mh * sphCocycle g⁻¹ x ^ (-α) := by ring
        have hsq1 : Real.sqrt (2 * (ℓ : ℝ) + 1) ≤ (2 * (ℓ : ℝ) + 1) := by
          have hge : (1 : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (ℓ : ℝ) + 1), Real.sqrt_nonneg (2 * (ℓ : ℝ) + 1)]
        have hsq2 : Real.sqrt (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) := by
          have hge : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1), Real.sqrt_nonneg (2 * (k : ℝ) + 1)]
        have hMf_le : Mf ≤ ((2 * ℓ : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) := by
          push_cast; exact mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
        have hMh_le : Mh ≤ ((2 * k : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) := by
          push_cast; exact mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
        calc ‖sphInner (psActSph (α : ℂ) g F) H‖ ≤ Mf * Mh * (bkSphericalCoefficient s g).re := hstep
          _ ≤ (((2 * ℓ : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb)) *
                (((2 * k : ℕ) + 1 : ℝ) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb)) *
                (bkSphericalCoefficient s g).re := by gcongr
          _ = _ := by ring
      have hEigF (x : BisectorSphere) : compIntertwiner s F x = (compEig s ℓ : ℂ) * F x :=
        compIntertwiner_on_sphKProj hs1 hs2 ℓ hf x
      have hEigH (x : BisectorSphere) : compIntertwiner s H x = (compEig s k : ℂ) * H x :=
        compIntertwiner_on_sphKProj hs1 hs2 k hh x
      have heq1 : sphInner (compIntertwiner s (psActSph (s : ℂ) g F)) H =
          (compEig s k : ℂ) * sphInner (psActSph (s : ℂ) g F) H := by
        rw [compIntertwiner_symm hs1 hs2 (psActSph_continuous (s : ℂ) g hFc) hHc]
        unfold sphInner; simp_rw [hEigH]
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
      have heq2 : sphInner (compIntertwiner s (psActSph (s : ℂ) g F)) H =
          (compEig s ℓ : ℂ) * sphInner (psActSph ((2 - s : ℝ) : ℂ) g F) H := by
        unfold sphInner
        simp_rw [compIntertwiner_intertwine hs1 hs2 g hFc, psActSph, hEigF]
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      have hB1 : ‖sphInner (compIntertwiner s (psActSph (s : ℂ) g F)) H‖ ≤
          compEig s k * (((2 * ℓ : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 1 : ℝ) *
            Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) *
            (bkSphericalCoefficient s g).re) := by
        rw [heq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (compEig_pos hs1 hs2 k).le]
        exact mul_le_mul_of_nonneg_left (hbound_alpha s hphi_s) (compEig_pos hs1 hs2 k).le
      have hB2 : ‖sphInner (compIntertwiner s (psActSph (s : ℂ) g F)) H‖ ≤
          compEig s ℓ * (((2 * ℓ : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 1 : ℝ) *
            Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) * Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) *
            (bkSphericalCoefficient s g).re) := by
        rw [heq2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (compEig_pos hs1 hs2 ℓ).le]
        exact mul_le_mul_of_nonneg_left (hbound_alpha (2 - s) hphi_2s) (compEig_pos hs1 hs2 ℓ).le
      have hIF : (sphInner (compIntertwiner s F) F).re = compEig s ℓ * ∫ y, ‖F y‖ ^ 2 ∂liftSphereProb := by
        unfold sphInner
        have h1 : (∫ x, star (compIntertwiner s F x) * F x ∂liftSphereProb) =
            ((compEig s ℓ * ∫ x, ‖F x‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
          simp_rw [hEigF, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [mul_comm (starRingEnd ℂ (F x)) (compEig s ℓ : ℂ), mul_assoc,
            Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, Complex.ofReal_re]
      have hIH : (sphInner (compIntertwiner s H) H).re = compEig s k * ∫ y, ‖H y‖ ^ 2 ∂liftSphereProb := by
        unfold sphInner
        have h1 : (∫ x, star (compIntertwiner s H x) * H x ∂liftSphereProb) =
            ((compEig s k * ∫ x, ‖H x‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
          simp_rw [hEigH, star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [mul_comm (starRingEnd ℂ (H x)) (compEig s k : ℂ), mul_assoc,
            Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, Complex.ofReal_re]
      set X := ‖sphInner (compIntertwiner s (psActSph (s : ℂ) g F)) H‖
      set Y := ((2 * ℓ : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 1 : ℝ) *
          Real.sqrt ((sphInner (compIntertwiner s F) F).re) *
          Real.sqrt ((sphInner (compIntertwiner s H) H).re) * (bkSphericalCoefficient s g).re
      have hXsq : X ^ 2 ≤ Y ^ 2 := by
        have hprod := mul_le_mul hB1 hB2 (norm_nonneg _) (by positivity [compEig_pos hs1 hs2 k])
        rw [← sq] at hprod
        refine hprod.trans_eq ?_
        dsimp only [Y]; rw [hIF, hIH, Real.sqrt_mul (compEig_pos hs1 hs2 ℓ).le,
          Real.sqrt_mul (compEig_pos hs1 hs2 k).le]
        have hc1 : Real.sqrt (compEig s ℓ) ^ 2 = compEig s ℓ := Real.sq_sqrt (compEig_pos hs1 hs2 ℓ).le
        have hc2 : Real.sqrt (compEig s k) ^ 2 = compEig s k := Real.sq_sqrt (compEig_pos hs1 hs2 k).le
        calc _ = (compEig s ℓ) * (compEig s k) *
              ((((2 * ℓ : ℕ) + 1 : ℝ) * ((2 * k : ℕ) + 1 : ℝ) *
                Real.sqrt (∫ y, ‖F y‖ ^ 2 ∂liftSphereProb) *
                Real.sqrt (∫ y, ‖H y‖ ^ 2 ∂liftSphereProb) * (bkSphericalCoefficient s g).re) ^ 2) := by ring
          _ = (Real.sqrt (compEig s ℓ) ^ 2) * (Real.sqrt (compEig s k) ^ 2) * _ := by rw [hc1, hc2]
          _ = _ := by ring
      exact le_of_sq_le_sq hXsq (by positivity)
    · have h0 : sphKProj (2 * k + 1) h = 0 := funext fun x => sphKProj_odd_eq_zero k hh x
      simp [h0, sphInner]
  · have h0 : sphKProj (2 * ℓ + 1) f = 0 := funext fun x => sphKProj_odd_eq_zero ℓ hf x
    simp [h0, psActSph, compIntertwiner, sphInner]

end ModelKTypeBounds

/-! ## Section 4: `SU(2)` Isotypic Projections on `V` (Orthogonality, Completeness, Casimir) -/

section RepIsotypic

theorem sphProj_integrable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (m : ℕ) (v : V) :
    Integrable (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ) • ρ.operator k.val v)
      liftKHaar :=
  ((liftSU2Char_continuous m).smul ((ρ.strong_continuous v).comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The `m`-th `SU(2)` isotypic projection on `V`. -/
def sphProj {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (m : ℕ) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => ((m : ℂ) + 1) •
        ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar
      map_add' := fun v w => by
        simp only [map_add, smul_add,
          integral_add (sphProj_integrable ρ m v) (sphProj_integrable ρ m w)]
      map_smul' := fun c v => by
        simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }
    (((m : ℝ) + 1) ^ 2) fun v => by
      change ‖((m : ℂ) + 1) • ∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar‖ ≤ _
      rw [norm_smul, show ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 by
        rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      have hint_le : ‖∫ k : bkRayleighCompactSubgroup,
          (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar‖ ≤ ((m : ℝ) + 1) * ‖v‖ := by
        refine (norm_integral_le_of_norm_le_const (C := ((m : ℝ) + 1) * ‖v‖)
          (Filter.Eventually.of_forall fun k => ?_)).trans_eq ?_
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, (ρ.operator k.val).norm_map]
          exact mul_le_mul_of_nonneg_right (liftSU2Char_abs_le m k) (norm_nonneg v)
        · simp [Measure.real, measure_univ]
      calc ((m : ℝ) + 1) * ‖∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar‖
          ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * ‖v‖) := by gcongr
        _ = ((m : ℝ) + 1) ^ 2 * ‖v‖ := by ring

theorem sphProj_inner {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪sphProj ρ m v, w⟫_ℂ = ((m : ℂ) + 1) *
      ∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar := by
  unfold sphProj
  change ⟪((m : ℂ) + 1) • ∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar, w⟫_ℂ = _
  rw [inner_smul_left, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp]; congr 1
  rw [← inner_conj_symm (∫ k : bkRayleighCompactSubgroup, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂liftKHaar) w,
    ← integral_inner (sphProj_integrable ρ m v) w, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only; rw [inner_conj_symm, inner_smul_left, Complex.conj_ofReal])

theorem sphProj_selfAdjoint {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v w : V) :
    ⟪sphProj ρ m v, w⟫_ℂ = ⟪v, sphProj ρ m w⟫_ℂ := by
  rw [sphProj_inner, ← inner_conj_symm, sphProj_inner, map_mul,
    show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, ← integral_conj,
    ← MeasureTheory.integral_inv_eq_self]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only
    rw [map_mul, Complex.conj_ofReal, bkSU2Char_inv, inner_conj_symm, Subgroup.coe_inv,
      bkUnitaryAction_inner_inv, inv_inv])

theorem sphProj_comm_k {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (k : bkRayleighCompactSubgroup) (v : V) :
    ρ.operator k.val (sphProj ρ m v) = sphProj ρ m (ρ.operator k.val v) := by
  refine ext_inner_right ℂ fun w => ?_
  rw [bkUnitaryAction_inner_inv, sphProj_inner, sphProj_inner]; congr 1
  rw [← MeasureTheory.integral_mul_left_eq_self _ k⁻¹, ← MeasureTheory.integral_mul_right_eq_self _ k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  have hconj : bkSU2Char m (k⁻¹ * (h * k)) = bkSU2Char m h := by
    simpa [mul_assoc] using liftSU2Char_conj m k⁻¹ h
  rw [hconj]; congr 1
  rw [show (k⁻¹ * (h * k)).val = k.val⁻¹ * h.val * k.val by simp [mul_assoc],
    ρ.map_mul, ρ.map_mul, (ρ.operator k.val⁻¹).inner_map_map]

theorem sphProj_comp {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m n : ℕ) (v : V) :
    sphProj ρ m (sphProj ρ n v) = if m = n then sphProj ρ m v else 0 := by
  refine ext_inner_right ℂ fun w => ?_
  rw [sphProj_inner]
  have hinner (h : bkRayleighCompactSubgroup) :
      ⟪ρ.operator h.val (sphProj ρ n v), w⟫_ℂ =
      ((n : ℂ) + 1) * ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar := by
    rw [bkUnitaryAction_inner_inv, sphProj_inner]; congr 1
    rw [← MeasureTheory.integral_mul_left_eq_self _ h⁻¹]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
      dsimp only; rw [Subgroup.coe_mul, Subgroup.coe_inv, ρ.map_mul, (ρ.operator h.val⁻¹).inner_map_map])
  simp_rw [hinner]
  have hF_int : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m p.1 : ℂ) * (bkSU2Char n (p.1⁻¹ * p.2) : ℂ) *
        ⟪ρ.operator p.2.val v, w⟫_ℂ) (liftKHaar.prod liftKHaar) :=
    ((((continuous_const.mul ((liftSU2Char_continuous m).comp continuous_fst)).mul
      ((liftSU2Char_continuous n).comp (continuous_fst.inv.mul continuous_snd))).mul
      (((ρ.strong_continuous v).comp (continuous_subtype_val.comp continuous_snd)).inner
        continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlhs : ((m : ℂ) + 1) * ∫ h, (bkSU2Char m h : ℂ) * (((n : ℂ) + 1) *
        ∫ k, (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar) ∂liftKHaar =
      ∫ h, ∫ k, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) *
        (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar ∂liftKHaar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only; rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hlhs, integral_integral_swap hF_int]
  have hrhs : (∫ k, ∫ h, ((m : ℂ) + 1) * ((n : ℂ) + 1) * (bkSU2Char m h : ℂ) *
        (bkSU2Char n (h⁻¹ * k) : ℂ) * ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar ∂liftKHaar) =
      ∫ k, (if m = n then ((m : ℂ) + 1) * (bkSU2Char m k : ℂ) else 0) *
        ⟪ρ.operator k.val v, w⟫_ℂ ∂liftKHaar := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    dsimp only; rw [← liftSU2Char_conv_eq_ite m n k, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  rw [hrhs]; split_ifs with hmn
  · rw [sphProj_inner, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
  · simp

theorem sphProj_pairwise_orth {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) :
    Pairwise fun m n => ⟪sphProj ρ m v, sphProj ρ n v⟫_ℂ = 0 := fun _ _ hmn => by
  dsimp only; rw [sphProj_selfAdjoint, sphProj_comp, ite_eq_right hmn, inner_zero_right]

theorem sphProj_eq_zero_of_all_zero {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) {r : V} (hr : ∀ m : ℕ, sphProj ρ m r = 0) : r = 0 := by
  let F : C(TauCeti.SU2, ℂ) :=
    { toFun := fun x => ∫ h : bkRayleighCompactSubgroup,
        ⟪ρ.operator (h.val * (liftSU2Equiv.symm x).val * h.val⁻¹) r, r⟫_ℂ ∂liftKHaar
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
              ((continuous_const.mul (continuous_subtype_val.comp liftSU2Equiv.symm.continuous)).mul
                continuous_const)).inner continuous_const }
  have hF_conj (u g : TauCeti.SU2) : F (g * u * g⁻¹) = F u := by
    change (∫ h, ⟪ρ.operator (h.val * (liftSU2Equiv.symm (g * u * g⁻¹)).val * h.val⁻¹) r, r⟫_ℂ ∂liftKHaar) =
      ∫ h, ⟪ρ.operator (h.val * (liftSU2Equiv.symm u).val * h.val⁻¹) r, r⟫_ℂ ∂liftKHaar
    rw [← MeasureTheory.integral_mul_right_eq_self _ (liftSU2Equiv.symm g)⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    have hg : ((liftSU2Equiv.symm (g * u * g⁻¹)).val : BKSpinGroup) =
        (liftSU2Equiv.symm g).val * (liftSU2Equiv.symm u).val * (liftSU2Equiv.symm g).val⁻¹ := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hg]
    simp [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  have hF_orth (m : ℕ) :
      ⟪ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F,
        ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ (TauCeti.SU2.symPowerCharacter m)⟫_ℂ = 0 := by
    rw [L2.inner_def]
    have hzero : (∫ x : TauCeti.SU2, F x * TauCeti.SU2.symPowerCharacter m x ∂TauCeti.haarProb TauCeti.SU2) = 0 := by
      rw [← liftSU2Equiv_mp.integral_comp liftSU2Equiv.toHomeomorph.measurableEmbedding]
      have hswap : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
          ⟪ρ.operator (p.2.val * p.1.val * p.2.val⁻¹) r, r⟫_ℂ * (bkSU2Char m p.1 : ℂ))
          (liftKHaar.prod liftKHaar) :=
        ((((ρ.strong_continuous r).comp (((continuous_subtype_val.comp continuous_snd).mul
          (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd).inv)).inner continuous_const).mul
          ((liftSU2Char_continuous m).comp continuous_fst)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hl : (∫ k : bkRayleighCompactSubgroup,
          F (liftSU2Equiv k) * TauCeti.SU2.symPowerCharacter m (liftSU2Equiv k) ∂liftKHaar) =
          ∫ k, ∫ h, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ * (bkSU2Char m k : ℂ) ∂liftKHaar ∂liftKHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun k => by
          dsimp only; rw [← liftSU2Char_eq_symPower m k]
          change (∫ h, ⟪ρ.operator (h.val * (liftSU2Equiv.symm (liftSU2Equiv k)).val * h.val⁻¹) r, r⟫_ℂ ∂liftKHaar) *
            (bkSU2Char m k : ℂ) = _
          rw [liftSU2Equiv.symm_apply_apply, ← integral_mul_const])
      rw [hl, integral_integral_swap hswap]
      have hz (h : bkRayleighCompactSubgroup) :
          (∫ k, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ * (bkSU2Char m k : ℂ) ∂liftKHaar) = 0 := by
        have h1 : ((m : ℂ) + 1) * (∫ k, ⟪ρ.operator (h.val * k.val * h.val⁻¹) r, r⟫_ℂ *
            (bkSU2Char m k : ℂ) ∂liftKHaar) = ⟪sphProj ρ m (ρ.operator h.val⁻¹ r), ρ.operator h.val⁻¹ r⟫_ℂ := by
          rw [sphProj_inner]; congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun k => by
            dsimp only; rw [mul_comm, ρ.map_mul, ρ.map_mul, bkUnitaryAction_inner_inv])
        rw [← Subgroup.coe_inv, ← sphProj_comm_k ρ m h⁻¹ r, hr m, map_zero, inner_zero_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
      simp [hz]
    have heq : (∫ x : TauCeti.SU2,
        inner ℂ (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F x)
          (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ (TauCeti.SU2.symPowerCharacter m) x)
        ∂TauCeti.haarProb TauCeti.SU2) =
        starRingEnd ℂ (∫ x : TauCeti.SU2, F x * TauCeti.SU2.symPowerCharacter m x ∂TauCeti.haarProb TauCeti.SU2) := by
      rw [← integral_conj]; refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ) F,
        ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ)
          (TauCeti.SU2.symPowerCharacter m)] with x hx1 hx2
      have hreal : starRingEnd ℂ (TauCeti.SU2.symPowerCharacter m x) = TauCeti.SU2.symPowerCharacter m x := by
        have h1 := liftSU2Char_eq_symPower m (liftSU2Equiv.symm x)
        rw [liftSU2Equiv.apply_symm_apply] at h1; rw [← h1]; simp
      rw [hx1, hx2, RCLike.inner_apply, map_mul, hreal]; ring
    rw [heq, hzero, map_zero]
  let Λ : C(TauCeti.SU2, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F)).comp
      (ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ)
  have hself : ⟪ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F,
      ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F⟫_ℂ = 0 :=
    LinearMap.mem_ker.1 (Submodule.topologicalClosure_minimal _
      (TauCeti.SU2.characterSpan_le_iff.2 fun d => LinearMap.mem_ker.2 (hF_orth d))
      Λ.isClosed_ker (TauCeti.SU2.mem_topologicalClosure_characterSpan_iff.2 (fun u g => hF_conj g u)))
  have hLp0 : ContinuousMap.toLp 2 (TauCeti.haarProb TauCeti.SU2) ℂ F = 0 := inner_self_eq_zero.mp hself
  have hF0 : F 1 = 0 := by
    have hae : (F : TauCeti.SU2 → ℂ) =ᵐ[TauCeti.haarProb TauCeti.SU2] (fun _ => (0 : ℂ)) :=
      (ContinuousMap.coeFn_toLp (p := 2) (TauCeti.haarProb TauCeti.SU2) (𝕜 := ℂ) F).symm.trans
        (hLp0 ▸ Lp.coeFn_zero ℂ 2 (TauCeti.haarProb TauCeti.SU2))
    exact congrFun ((F.continuous.ae_eq_iff_eq (TauCeti.haarProb TauCeti.SU2) continuous_const).mp hae) 1
  have hF1 : F 1 = ⟪r, r⟫_ℂ := by
    change (∫ h : bkRayleighCompactSubgroup,
      ⟪ρ.operator (h.val * (liftSU2Equiv.symm 1).val * h.val⁻¹) r, r⟫_ℂ ∂liftKHaar) = ⟪r, r⟫_ℂ
    simp [map_one, mul_inv_cancel, ρ.map_one]
  exact inner_self_eq_zero.mp (hF1.symm.trans hF0)

theorem sphProj_hasSum {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (v : V) :
    HasSum (fun m => sphProj ρ m v) v := by
  have hsum_sq (s : Finset ℕ) : ‖∑ m ∈ s, sphProj ρ m v‖ ^ 2 = ∑ m ∈ s, ‖sphProj ρ m v‖ ^ 2 := by
    have h1 : ⟪∑ m ∈ s, sphProj ρ m v, ∑ m ∈ s, sphProj ρ m v⟫_ℂ = ((∑ m ∈ s, ‖sphProj ρ m v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sum_inner, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun m hm => ?_
      rw [inner_sum, Finset.sum_eq_single m]
      · simp [Complex.ofReal_pow]
      · intro n _ hnm; exact sphProj_pairwise_orth ρ v (Ne.symm hnm)
      · intro hm'; exact (hm' hm).elim
    have h2 : ⟪∑ m ∈ s, sphProj ρ m v, ∑ m ∈ s, sphProj ρ m v⟫_ℂ = ((‖∑ m ∈ s, sphProj ρ m v‖ ^ 2 : ℝ) : ℂ) := by
      simp [Complex.ofReal_pow]
    exact Complex.ofReal_injective (h2.symm.trans h1)
  have hsq (s : Finset ℕ) : ∑ m ∈ s, ‖sphProj ρ m v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    let u := ∑ m ∈ s, sphProj ρ m v
    have hinner : ⟪u, v⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum_sq]; dsimp only [u]; rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hi : ⟪sphProj ρ m v, v⟫_ℂ = ⟪sphProj ρ m v, sphProj ρ m v⟫_ℂ := by
        calc ⟪sphProj ρ m v, v⟫_ℂ = ⟪sphProj ρ m (sphProj ρ m v), v⟫_ℂ := by rw [sphProj_comp, ite_eq_left rfl]
          _ = ⟪sphProj ρ m v, sphProj ρ m v⟫_ℂ := sphProj_selfAdjoint _ _ _ _
      rw [hi]; simp [Complex.ofReal_pow]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hcs
    rw [← hsum_sq]; change ‖u‖ ^ 2 ≤ ‖v‖ ^ 2
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      exact pow_le_pow_left₀ (norm_nonneg u) (le_of_mul_le_mul_left (by simpa [sq] using hcs) hup) 2
  have hsumm : Summable (fun m => ‖sphProj ρ m v‖ ^ 2) := summable_of_sum_le (fun _ => sq_nonneg _) hsq
  have hcauchy : CauchySeq (fun s : Finset ℕ => ∑ m ∈ s, sphProj ρ m v) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := hsumm.vanishing (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))
    refine ⟨s₀, fun s hs t ht => ?_⟩
    rw [dist_eq_norm]
    have hdiff : (∑ m ∈ s, sphProj ρ m v) - (∑ m ∈ t, sphProj ρ m v) =
        (∑ m ∈ s \ t, sphProj ρ m v) - (∑ m ∈ t \ s, sphProj ρ m v) := by
      have hs1 := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := t) (s₂ := s)) (f := fun m => sphProj ρ m v)
      have ht1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := t) (s₂ := s)) (f := fun m => sphProj ρ m v)
      rw [Finset.sdiff_inter_self_right] at hs1; rw [Finset.sdiff_inter_self_left] at ht1
      rw [← hs1, ← ht1]; abel
    have hperp : ⟪∑ m ∈ s \ t, sphProj ρ m v, ∑ m ∈ t \ s, sphProj ρ m v⟫_ℂ = 0 := by
      rw [sum_inner]; refine Finset.sum_eq_zero fun m hm => ?_
      rw [inner_sum]; refine Finset.sum_eq_zero fun n hn =>
        sphProj_pairwise_orth ρ v fun hmn => by subst hmn; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hn).1
    have hdisj_st : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr fun m hm1 hm2 =>
      (Finset.mem_sdiff.mp hm1).2 (Finset.mem_sdiff.mp hm2).1
    have hsq_d : ‖(∑ m ∈ s, sphProj ρ m v) - (∑ m ∈ t, sphProj ρ m v)‖ ^ 2 =
        ∑ m ∈ s \ t ∪ t \ s, ‖sphProj ρ m v‖ ^ 2 := by
      rw [hdiff, norm_sub_sq (𝕜 := ℂ), hperp, RCLike.zero_re, mul_zero, sub_zero,
        hsum_sq, hsum_sq, Finset.sum_union hdisj_st]
    have hdisj : Disjoint (s \ t ∪ t \ s) s₀ := Finset.disjoint_left.mpr fun m hm hm0 => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (ht hm0)
      · exact (Finset.mem_sdiff.mp h2).2 (hs hm0)
    have hlt := hs₀ (s \ t ∪ t \ s) hdisj
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hsq_d] at hlt
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu' : HasSum (fun m => sphProj ρ m v) u := hu
  have hrem (m : ℕ) : sphProj ρ m (v - u) = 0 := by
    have hPm : sphProj ρ m u = sphProj ρ m v :=
      (hu'.mapL (sphProj ρ m)).unique ((hasSum_ite_eq m (sphProj ρ m v)).congr_fun
        fun n => by rw [sphProj_comp]; by_cases hmn : m = n <;> simp [hmn, eq_comm])
    rw [map_sub, hPm, sub_self]
  exact (sub_eq_zero.mp (sphProj_eq_zero_of_all_zero ρ hrem)) ▸ hu'

theorem liftKDerivative_smooth {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkSmoothVector ρ (bkKDerivative ρ i v) := fun g => by
  let gen : Fin 2 → Fin 2 → ℂ :=
    if i = 0 then !![Complex.I, 0; 0, -Complex.I]
    else if i = 1 then !![0, 1; -1, 0] else !![0, Complex.I; Complex.I, 0]
  have hcurve0 : HasDerivAt (fun t : ℝ => bkSpinEntries (bkKCurve i t)) gen 0 := by
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0)
    rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [bkSpinEntries, bkKCurve, bkKMatrix, gen, -Complex.ofReal_cos, -Complex.ofReal_sin]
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
  obtain ⟨U, F, hU, hgU, hF, hFeq⟩ := hv g
  let mm (A B : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ := fun a b => ∑ c : Fin 2, A a c * B c b
  let mulR : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => mm M gen
        map_add' := fun M₁ M₂ => by ext a b; simp [mm, Fin.sum_univ_two]; ring
        map_smul' := fun c M => by ext a b; simp [mm, Fin.sum_univ_two, Complex.real_smul]; ring }
  let G : (Fin 2 → Fin 2 → ℂ) → V := fun M => fderiv ℝ F M (mulR M)
  refine ⟨U, G, hU, hgU, (hF.fderiv_of_isOpen hU (by simp)).clm_apply mulR.contDiff.contDiffOn, fun h hhU => ?_⟩
  let mulL : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => mm (bkSpinEntries h) M
        map_add' := fun M₁ M₂ => by ext a b; simp [mm, Fin.sum_univ_two]; ring
        map_smul' := fun c M => by ext a b; simp [mm, Fin.sum_univ_two, Complex.real_smul]; ring }
  have hcurve_d : HasDerivAt (fun t : ℝ => bkSpinEntries (h * bkKCurve i t)) (mulR (bkSpinEntries h)) 0 := by
    have hc := mulL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcurve0
    have heq : (⇑mulL ∘ fun t => bkSpinEntries (bkKCurve i t)) = fun t => bkSpinEntries (h * bkKCurve i t) :=
      funext fun t => by ext a b; simp [mulL, mm, bkSpinEntries, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    rwa [heq] at hc
  have hF_d : HasFDerivAt F (fderiv ℝ F (bkSpinEntries h)) (bkSpinEntries h) :=
    ((hF.differentiableOn (by simp) _ hhU).differentiableAt (hU.mem_nhds hhU)).hasFDerivAt
  have hcomp := (by simpa [bkKCurve_zero] using hF_d :
      HasFDerivAt F (fderiv ℝ F (bkSpinEntries h)) (bkSpinEntries (h * bkKCurve i 0))).comp_hasDerivAt (0 : ℝ) hcurve_d
  have hev : (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) =ᶠ[nhds 0]
      (fun t : ℝ => F (bkSpinEntries (h * bkKCurve i t))) := by
    have h0U : bkSpinEntries (h * bkKCurve i 0) ∈ U := by simpa [bkKCurve_zero] using hhU
    filter_upwards [hcurve_d.continuousAt.preimage_mem_nhds (hU.mem_nhds h0U)] with t ht
    exact (hFeq (h * bkKCurve i t) ht).symm
  have hderiv1 : deriv (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) 0 = G (bkSpinEntries h) :=
    (hev.deriv_eq).trans hcomp.deriv
  have hderiv2 : ρ.operator h (bkKDerivative ρ i v) = deriv (fun t : ℝ => ρ.operator (h * bkKCurve i t) v) 0 := by
    let Th : V →L[ℝ] V := (ρ.operator h).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hd := Th.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
    have heq : (⇑Th ∘ fun t => ρ.operator (bkKCurve i t) v) = fun t => ρ.operator (h * bkKCurve i t) v :=
      funext fun t => (ρ.map_mul h (bkKCurve i t) v).symm
    rw [heq] at hd; exact hd.deriv.symm
  exact hderiv1.symm.trans hderiv2.symm

theorem liftSU2Char_integral_second_deriv (m : ℕ) (i : Fin 3)
    (g : bkRayleighCompactSubgroup → ℂ) (hg : Continuous g) :
    deriv (deriv (fun t : ℝ =>
      ∫ k, (bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) : ℂ) * g k ∂liftKHaar)) 0 =
    ∫ k, ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
      g k ∂liftKHaar := by
  let A (k : bkRayleighCompactSubgroup) : ℝ := (k.val 0 0).re
  let B (k : bkRayleighCompactSubgroup) : ℝ :=
    if i = 0 then (k.val 0 0).im else if i = 1 then (k.val 0 1).re else (k.val 0 1).im
  have hAc : Continuous A := Complex.continuous_re.comp ((continuous_apply 0).comp
    ((continuous_apply 0).comp ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val)))
  have hBc : Continuous B := by
    have hentry (j : Fin 2) : Continuous (fun k : bkRayleighCompactSubgroup => k.val 0 j) :=
      (continuous_apply j).comp ((continuous_apply 0).comp
        ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val))
    fin_cases i
    · dsimp [B]; exact Complex.continuous_im.comp (hentry 0)
    · dsimp [B]; exact Complex.continuous_re.comp (hentry 1)
    · dsimp [B]; exact Complex.continuous_im.comp (hentry 1)
  have hval (k : bkRayleighCompactSubgroup) (t : ℝ) :
      bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) =
      (Polynomial.Chebyshev.U ℝ m).eval (A k * Real.cos t - B k * Real.sin t) := by
    unfold bkSU2Char A B; congr 1
    fin_cases i <;> simp [bkKCurve, bkKMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, -Complex.ofReal_cos, -Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  let D1 (t : ℝ) (k : bkRayleighCompactSubgroup) : ℝ :=
    (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval (A k * Real.cos t - B k * Real.sin t) *
      (-A k * Real.sin t - B k * Real.cos t)
  let D2 (t : ℝ) (k : bkRayleighCompactSubgroup) : ℝ :=
    (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m))).eval
      (A k * Real.cos t - B k * Real.sin t) * (-A k * Real.sin t - B k * Real.cos t) ^ 2 +
    (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval
      (A k * Real.cos t - B k * Real.sin t) * (-A k * Real.cos t + B k * Real.sin t)
  have hd1_pt (k : bkRayleighCompactSubgroup) (t : ℝ) :
      HasDerivAt (fun s => bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩)) (D1 t k) t := by
    simp_rw [hval]
    have harg : HasDerivAt (fun s => A k * Real.cos s - B k * Real.sin s) (-A k * Real.sin t - B k * Real.cos t) t := by
      convert ((Real.hasDerivAt_cos t).const_mul (A k)).sub ((Real.hasDerivAt_sin t).const_mul (B k)) using 1; ring
    exact ((Polynomial.Chebyshev.U ℝ m).hasDerivAt _).comp t harg
  have hd2_pt (k : bkRayleighCompactSubgroup) (t : ℝ) :
      HasDerivAt (fun s => D1 s k) (D2 t k) t := by
    have harg : HasDerivAt (fun s => A k * Real.cos s - B k * Real.sin s) (-A k * Real.sin t - B k * Real.cos t) t := by
      convert ((Real.hasDerivAt_cos t).const_mul (A k)).sub ((Real.hasDerivAt_sin t).const_mul (B k)) using 1; ring
    have hdarg : HasDerivAt (fun s => -A k * Real.sin s - B k * Real.cos s) (-A k * Real.cos t + B k * Real.sin t) t := by
      convert ((Real.hasDerivAt_sin t).const_mul (-A k)).sub ((Real.hasDerivAt_cos t).const_mul (B k)) using 1; ring
    have hh := (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).hasDerivAt _).comp t harg).mul hdarg
    convert hh using 1
    all_goals first | rfl | (dsimp [D2, Function.comp_def]; ring)
  have hF1c : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => (D1 p.1 p.2 : ℂ) * g p.2) := by
    have : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => D1 p.1 p.2) := by dsimp [D1]; fun_prop
    exact (Complex.continuous_ofReal.comp this).mul (hg.comp continuous_snd)
  have hF2c : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => (D2 p.1 p.2 : ℂ) * g p.2) := by
    have : Continuous (fun p : ℝ × bkRayleighCompactSubgroup => D2 p.1 p.2) := by dsimp [D2]; fun_prop
    exact (Complex.continuous_ofReal.comp this).mul (hg.comp continuous_snd)
  obtain ⟨M₁, hM₁⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn hF1c.continuousOn
  obtain ⟨M₂, hM₂⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod isCompact_univ).exists_bound_of_continuousOn hF2c.continuousOn
  have hmem {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) 1) (k : bkRayleighCompactSubgroup) :
      (s, k) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set bkRayleighCompactSubgroup) :=
    ⟨⟨by linarith [(abs_lt.mp (by simpa [Metric.mem_ball] using hs)).1],
      by linarith [(abs_lt.mp (by simpa [Metric.mem_ball] using hs)).2]⟩, Set.mem_univ k⟩
  have h1 (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      HasDerivAt (fun s => ∫ k, (bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩) : ℂ) * g k ∂liftKHaar)
        (∫ k, (D1 t k : ℂ) * g k ∂liftKHaar) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds ht)
      (Filter.Eventually.of_forall fun s =>
        (((liftSU2Char_continuous m).comp (continuous_id.mul continuous_const)).mul hg).aestronglyMeasurable)
      ((((liftSU2Char_continuous m).comp (continuous_id.mul continuous_const)).mul hg).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hF1c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k s hs => hM₁ (s, k) (hmem hs k)) (integrable_const M₁)
      (Filter.Eventually.of_forall fun k s _ => by
        simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hd1_pt k s)).mul_const (g k))).2
  have hev : (fun t => deriv (fun s => ∫ k, (bkSU2Char m (k * ⟨bkKCurve i s, bkKCurve_mem_compact i s⟩) : ℂ) * g k ∂liftKHaar) t) =ᶠ[nhds 0]
      (fun t => ∫ k, (D1 t k : ℂ) * g k ∂liftKHaar) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht; exact (h1 t ht).deriv
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := liftKHaar) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun s => (hF1c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF1c.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF2c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k s hs => hM₂ (s, k) (hmem hs k)) (integrable_const M₂)
    (Filter.Eventually.of_forall fun k s _ => by
      simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hd2_pt k s)).mul_const (g k))
  refine hev.deriv_eq.trans (h2.2.deriv.trans (integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)))
  have hfun : (deriv fun t => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩)) = fun t => D1 t k :=
    funext fun t => (hd1_pt k t).deriv
  dsimp only
  rw [hfun, (hd2_pt k 0).deriv]

theorem sphProj_casimir_eq {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) {v : V} (hv : bkSmoothVector ρ v) (m : ℕ) :
    ⟪sphProj ρ m v, v - bkCasimir ρ v⟫_ℂ =
      (((m : ℝ) + 1) ^ 2 : ℂ) * ⟪sphProj ρ m v, sphProj ρ m v⟫_ℂ := by
  have h2nd (u : V) (i : Fin 3) :
      deriv (deriv (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ)) 0 =
        ⟪u, bkKDerivative ρ i (bkKDerivative ρ i v)⟫_ℂ := by
    have hd_all (s : ℝ) : HasDerivAt (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ)
        ⟪u, ρ.operator (bkKCurve i s) (bkKDerivative ρ i v)⟫_ℂ s := by
      let T : V →L[ℝ] ℂ := ((innerSL ℂ u).comp
        (ρ.operator (bkKCurve i s)).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
      have h0 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
      have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by
        simpa only [id_eq] using (hasDerivAt_id s).sub_const s
      have h0' : HasDerivAt (T ∘ fun t => ρ.operator (bkKCurve i t) v)
          (T (bkKDerivative ρ i v)) (s - s) := by
        rw [sub_self]
        exact h0
      have hcomp := h0'.scomp (h := fun t : ℝ => t - s) s hshift
      have heq : ((⇑T ∘ fun t => ρ.operator (bkKCurve i t) v) ∘ fun t => t - s) =
          fun t => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ := funext fun t => by
        simp [T, Function.comp_def, ← ρ.map_mul, ← bkKCurve_add]
      rw [heq] at hcomp
      simpa [T] using hcomp
    have hfun : deriv (fun t : ℝ => ⟪u, ρ.operator (bkKCurve i t) v⟫_ℂ) =
        fun s => ⟪u, ρ.operator (bkKCurve i s) (bkKDerivative ρ i v)⟫_ℂ := funext fun s => (hd_all s).deriv
    rw [hfun]
    let T0 : V →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
    exact (T0.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (bkSmoothVector_kOrbit_differentiableAt ρ (liftKDerivative_smooth ρ hv i) i).hasDerivAt).deriv
  have hcas_term (i : Fin 3) :
      ⟪sphProj ρ m v, bkKDerivative ρ i (bkKDerivative ρ i v)⟫_ℂ =
      ((m : ℂ) + 1) * ∫ k,
        ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
        ⟪ρ.operator k.val v, v⟫_ℂ ∂liftKHaar := by
    rw [← h2nd (sphProj ρ m v) i]
    have hfun : (fun t : ℝ => ⟪sphProj ρ m v, ρ.operator (bkKCurve i t) v⟫_ℂ) =
        fun t => ((m : ℂ) + 1) * ∫ k,
          (bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ ∂liftKHaar := funext fun t => by
      rw [sphProj_inner]; congr 1
      let kt : bkRayleighCompactSubgroup := ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩
      rw [← MeasureTheory.integral_mul_left_eq_self _ kt]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp only
      have hconj : bkSU2Char m (kt * k) = bkSU2Char m (k * kt) :=
        (by simpa [mul_assoc] using liftSU2Char_conj m kt⁻¹ (kt * k) : bkSU2Char m (k * kt) = bkSU2Char m (kt * k)).symm
      rw [hconj]; congr 1; rw [Subgroup.coe_mul, ρ.map_mul, (ρ.operator kt.val).inner_map_map]
    rw [hfun]
    simp only [deriv_const_mul_field']
    rw [liftSU2Char_integral_second_deriv m i (fun k => ⟪ρ.operator k.val v, v⟫_ℂ)
      (((ρ.strong_continuous v).comp continuous_subtype_val).inner continuous_const)]
  have hcas : ⟪sphProj ρ m v, bkCasimir ρ v⟫_ℂ =
      -(((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ) * ⟪sphProj ρ m v, v⟫_ℂ := by
    unfold bkCasimir; rw [inner_sum]; simp_rw [hcas_term, ← Finset.mul_sum]
    have hint (i : Fin 3) : Integrable (fun k : bkRayleighCompactSubgroup =>
        ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ) liftKHaar := by
      have hcont : Continuous (fun k : bkRayleighCompactSubgroup =>
          deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0) := by
        let A (k : bkRayleighCompactSubgroup) : ℝ := (k.val 0 0).re
        let B (k : bkRayleighCompactSubgroup) : ℝ :=
          if i = 0 then (k.val 0 0).im else if i = 1 then (k.val 0 1).re else (k.val 0 1).im
        have heq : (fun k : bkRayleighCompactSubgroup =>
            deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0) =
            fun k => (Polynomial.derivative (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m))).eval (A k) * B k ^ 2 -
              (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval (A k) * A k := funext fun k => by
          have hv1 : (fun t => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩)) =
              fun t => (Polynomial.Chebyshev.U ℝ m).eval (A k * Real.cos t - B k * Real.sin t) := funext fun t => by
            unfold bkSU2Char A B; congr 1
            fin_cases i <;> simp [bkKCurve, bkKMatrix, Matrix.mul_apply, Fin.sum_univ_two,
              Complex.add_re, Complex.mul_re, -Complex.ofReal_cos, -Complex.ofReal_sin,
              Complex.ofReal_re, Complex.ofReal_im] <;> ring
          rw [hv1]
          have hd1 (t : ℝ) : HasDerivAt (fun s => (Polynomial.Chebyshev.U ℝ m).eval (A k * Real.cos s - B k * Real.sin s))
              ((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval (A k * Real.cos t - B k * Real.sin t) *
                (-A k * Real.sin t - B k * Real.cos t)) t := by
            have harg : HasDerivAt (fun s => A k * Real.cos s - B k * Real.sin s) (-A k * Real.sin t - B k * Real.cos t) t := by
              convert ((Real.hasDerivAt_cos t).const_mul (A k)).sub ((Real.hasDerivAt_sin t).const_mul (B k)) using 1; ring
            exact ((Polynomial.Chebyshev.U ℝ m).hasDerivAt _).comp t harg
          have hf1 : deriv (fun s => (Polynomial.Chebyshev.U ℝ m).eval (A k * Real.cos s - B k * Real.sin s)) =
              fun t => (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval (A k * Real.cos t - B k * Real.sin t) *
                (-A k * Real.sin t - B k * Real.cos t) := funext fun t => (hd1 t).deriv
          rw [hf1]
          have harg0 : HasDerivAt (fun s => A k * Real.cos s - B k * Real.sin s) (-B k) 0 := by
            convert ((Real.hasDerivAt_cos 0).const_mul (A k)).sub ((Real.hasDerivAt_sin 0).const_mul (B k)) using 1; simp
          have hdarg0 : HasDerivAt (fun s => -A k * Real.sin s - B k * Real.cos s) (-A k) 0 := by
            convert ((Real.hasDerivAt_sin 0).const_mul (-A k)).sub ((Real.hasDerivAt_cos 0).const_mul (B k)) using 1; simp
          have hd2 := (((Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).hasDerivAt _).comp 0 harg0).mul hdarg0
          have hd2' := hd2.deriv
          change deriv (fun t => (Polynomial.derivative (Polynomial.Chebyshev.U ℝ m)).eval
            (A k * Real.cos t - B k * Real.sin t) * (-A k * Real.sin t - B k * Real.cos t)) 0 = _ at hd2'
          rw [hd2']; simp; ring
        rw [heq]
        have hAc : Continuous A := Complex.continuous_re.comp ((continuous_apply 0).comp
          ((continuous_apply 0).comp ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val)))
        have hBc : Continuous B := by
          have hentry (j : Fin 2) : Continuous (fun k : bkRayleighCompactSubgroup => k.val 0 j) :=
            (continuous_apply j).comp ((continuous_apply 0).comp
              ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val))
          fin_cases i
          · dsimp [B]; exact Complex.continuous_im.comp (hentry 0)
          · dsimp [B]; exact Complex.continuous_re.comp (hentry 1)
          · dsimp [B]; exact Complex.continuous_im.comp (hentry 1)
        fun_prop
      exact ((Complex.continuous_ofReal.comp hcont).mul
        (((ρ.strong_continuous v).comp continuous_subtype_val).inner continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum _ fun i _ => hint i]
    have hpt (k : bkRayleighCompactSubgroup) :
        (∑ i : Fin 3, ((deriv (deriv (fun t : ℝ => bkSU2Char m (k * ⟨bkKCurve i t, bkKCurve_mem_compact i t⟩))) 0 : ℝ) : ℂ) *
          ⟪ρ.operator k.val v, v⟫_ℂ) =
        (-(((m : ℝ) * ((m : ℝ) + 2) : ℝ) : ℂ)) * ((bkSU2Char m k : ℂ) * ⟪ρ.operator k.val v, v⟫_ℂ) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, bkSU2Char_casimir_eigenfunction m k]; push_cast; ring
    simp_rw [hpt, integral_const_mul, sphProj_inner]; ring
  have hidem : ⟪sphProj ρ m v, v⟫_ℂ = ⟪sphProj ρ m v, sphProj ρ m v⟫_ℂ := by
    calc ⟪sphProj ρ m v, v⟫_ℂ = ⟪sphProj ρ m (sphProj ρ m v), v⟫_ℂ := by rw [sphProj_comp, ite_eq_left rfl]
      _ = ⟪sphProj ρ m v, sphProj ρ m v⟫_ℂ := sphProj_selfAdjoint _ _ _ _
  rw [inner_sub_right, hcas, hidem]; push_cast; ring

theorem sphProj_mem_closed_kInvariant {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (W : Submodule ℂ V)
    (hWc : IsClosed (W : Set V)) (hWk : ∀ k : bkRayleighCompactSubgroup, ∀ x ∈ W, ρ.operator k.val x ∈ W)
    (m : ℕ) {v : V} (hv : v ∈ W) : sphProj ρ m v ∈ W := by
  have : CompleteSpace W := hWc.completeSpace_coe
  have horth : ∀ w ∈ Wᗮ, ⟪sphProj ρ m v, w⟫_ℂ = 0 := fun w hw => by
    rw [sphProj_inner]
    have h0 (k : bkRayleighCompactSubgroup) : ⟪ρ.operator k.val v, w⟫_ℂ = 0 := by
      exact (Submodule.mem_orthogonal _ w).mp hw _ (hWk k v hv)
    simp [h0]
  have hsub : sphProj ρ m v - (W.orthogonalProjectionOnto (sphProj ρ m v) : V) ∈ Wᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := W) (sphProj ρ m v)
  have hzero : sphProj ρ m v - (W.orthogonalProjectionOnto (sphProj ρ m v) : V) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_sub_left, horth _ hsub,
      (Submodule.mem_orthogonal _ _).mp hsub _ (W.orthogonalProjectionOnto (sphProj ρ m v)).2, sub_zero]
  rw [sub_eq_zero.mp hzero]; exact (W.orthogonalProjectionOnto (sphProj ρ m v)).2

end RepIsotypic

/-! ## Section 5: Cyclic Spectral Transfer and Zorn Orthogonal Decomposition -/

section CyclicTransferAndZorn

def bkCyclicSpan {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (u : V) : Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ g : BKSpinGroup, w = ρ.operator g u}

def bkCyclicSubspace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (u : V) : Submodule ℂ V :=
  (bkCyclicSpan ρ u).topologicalClosure

theorem bkCyclicSubspace_invariant {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (u : V) (g : BKSpinGroup) {v : V} (hv : v ∈ bkCyclicSubspace ρ u) :
    ρ.operator g v ∈ bkCyclicSubspace ρ u := by
  have hspan : ∀ x ∈ bkCyclicSpan ρ u, ρ.operator g x ∈ bkCyclicSpan ρ u := fun x hx => by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by simpa using add_mem h1 h2)
      (fun c _ _ h1 => by simpa using Submodule.smul_mem _ c h1) hx
    rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, (ρ.map_mul g h u).symm⟩
  have hsub := image_closure_subset_closure_image (f := ρ.operator g) (ρ.operator g).continuous
    (s := (bkCyclicSpan ρ u : Set V))
  refine closure_mono ?_ (hsub ⟨v, hv, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩; exact hspan x hx

theorem liftKAction_continuous_prod (g : BKSpinGroup) :
    Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
      boundarySphereAction q.2.val⁻¹ (boundarySphereAction g⁻¹ q.1)) := by
  simp_rw [← Subgroup.coe_inv, liftBoundaryAction_su2_eq_rotation]
  refine Continuous.subtype_mk ?_ _
  have hk : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup => (q.2⁻¹.val : BisectorMatrix)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
      ((show Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup => (q.2 : BKSpinGroup)) from
        continuous_subtype_val.comp continuous_snd).inv)
  have hP : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
      liftPauli (boundarySphereAction g⁻¹ q.1).val) := by
    refine continuous_matrix fun a b => ?_
    have hv : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
        ((boundarySphereAction g⁻¹ q.1).val : rawAmbient)) :=
      continuous_subtype_val.comp ((boundarySphereAction_continuous g⁻¹).comp continuous_fst)
    fin_cases a <;> fin_cases b <;> simp only [liftPauli, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;> fun_prop
  have hM : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
      (q.2⁻¹.val : BisectorMatrix) * liftPauli (boundarySphereAction g⁻¹ q.1).val * (q.2⁻¹.val : BisectorMatrix)ᴴ) :=
    (hk.mul hP).mul hk.matrix_conjTranspose
  exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp (continuous_pi fun a => by
    fin_cases a <;> fun_prop)

private theorem bkModel_pair_adjoint (z w : ℂ) (hw : 2 - star z = w)
    (gi hj g : BKSpinGroup) (p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) :
    sphInner (psActSph z (g * p.1.val * gi) (fun _ => 1))
    (psActSph w (p.2.val * hj) (fun _ => 1)) =
      sphInner (psActSph z (hj⁻¹ * p.2.val⁻¹ * g * p.1.val * gi) (fun _ => 1)) (fun _ => 1) := by
  have hc : Continuous (fun _ : BisectorSphere => (1 : ℂ)) := continuous_const
  have hadj := psActSph_inner_adjoint z (p.2.val * hj)⁻¹
    (psActSph_continuous z (g * p.1.val * gi) hc) hc
  rw [inv_inv, hw] at hadj
  have hl : psActSph z (p.2.val * hj)⁻¹ (psActSph z (g * p.1.val * gi) (fun _ => 1)) =
      psActSph z (hj⁻¹ * p.2.val⁻¹ * g * p.1.val * gi) (fun _ => 1) := funext fun x => by
    rw [← psActSph_mul]; congr 1; simp [mul_inv_rev, mul_assoc]
  exact hadj.symm.trans (congrArg (fun f => sphInner f (fun _ => 1)) hl)

theorem bkModel_single_expand (z w : ℂ) (hw : 2 - star z = w)
    (gi hj g : BKSpinGroup) (m n : ℕ) :
    sphInner (fun x => ((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph z (g * k₁.val * gi) (fun _ => 1) x ∂liftKHaar)
      (fun x => ((n : ℂ) + 1) * ∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph w (k₂.val * hj) (fun _ => 1) x ∂liftKHaar) =
    ((m : ℂ) + 1) * ((n : ℂ) + 1) *
      ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
        (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) *
          sphInner (psActSph z (hj⁻¹ * p.2.val⁻¹ * g * p.1.val * gi) (fun _ => 1)) (fun _ => 1)
        ∂(liftKHaar.prod liftKHaar) := by
  have hact1 : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
      psActSph z (g * q.2.val * gi) (fun _ => 1) q.1) := by
    have heq : (fun q : BisectorSphere × bkRayleighCompactSubgroup => psActSph z (g * q.2.val * gi) (fun _ => 1) q.1) =
        fun q => ((sphCocycle g⁻¹ q.1 : ℂ) ^ (-z)) *
          psActSph z gi (fun _ => 1) (boundarySphereAction q.2.val⁻¹ (boundarySphereAction g⁻¹ q.1)) :=
      funext fun q => by rw [psActSph_mul, psActSph_mul, psActSph, psActSph_k]
    rw [heq]
    exact (Continuous.cpow (Complex.continuous_ofReal.comp ((sphCocycle_continuous g⁻¹).comp continuous_fst))
      continuous_const fun q => Or.inl (by simp [sphCocycle_pos])).mul
      ((psActSph_continuous z gi continuous_const).comp (liftKAction_continuous_prod g))
  have hact2 : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
      psActSph w (q.2.val * hj) (fun _ => 1) q.1) := by
    have heq : (fun q : BisectorSphere × bkRayleighCompactSubgroup => psActSph w (q.2.val * hj) (fun _ => 1) q.1) =
        fun q => psActSph w hj (fun _ => 1) (boundarySphereAction q.2.val⁻¹ (boundarySphereAction (1 : BKSpinGroup)⁻¹ q.1)) :=
      funext fun q => by rw [psActSph_mul, psActSph_k, inv_one, boundarySphereAction_one]
    rw [heq]
    exact (psActSph_continuous w hj continuous_const).comp (liftKAction_continuous_prod 1)
  have hF_int : Integrable (fun q : BisectorSphere × (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) =>
      (bkSU2Char m q.2.1 : ℂ) * (bkSU2Char n q.2.2 : ℂ) *
        (star (psActSph z (g * q.2.1.val * gi) (fun _ => 1) q.1) *
          psActSph w (q.2.2.val * hj) (fun _ => 1) q.1))
      (liftSphereProb.prod (liftKHaar.prod liftKHaar)) :=
    ((((liftSU2Char_continuous m).comp (continuous_fst.comp continuous_snd)).mul
      ((liftSU2Char_continuous n).comp (continuous_snd.comp continuous_snd))).mul
      (((hact1.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).star).mul
        (hact2.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hpt (x : BisectorSphere) :
      star (((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph z (g * k₁.val * gi) (fun _ => 1) x ∂liftKHaar) *
        (((n : ℂ) + 1) * ∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph w (k₂.val * hj) (fun _ => 1) x ∂liftKHaar) =
      ((m : ℂ) + 1) * ((n : ℂ) + 1) *
        ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
          (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) *
            (star (psActSph z (g * p.1.val * gi) (fun _ => 1) x) *
              psActSph w (p.2.val * hj) (fun _ => 1) x) ∂(liftKHaar.prod liftKHaar) := by
    rw [star_mul, show star ((m : ℂ) + 1) = (m : ℂ) + 1 by simp, Complex.star_def, ← integral_conj]
    have hprod := integral_prod_mul (μ := liftKHaar) (ν := liftKHaar)
      (f := fun k₁ => (bkSU2Char m k₁ : ℂ) * star (psActSph z (g * k₁.val * gi) (fun _ => 1) x))
      (g := fun k₂ => (bkSU2Char n k₂ : ℂ) * psActSph w (k₂.val * hj) (fun _ => 1) x)
    have hconj : (∫ k₁, (starRingEnd ℂ) ((bkSU2Char m k₁ : ℂ) * psActSph z (g * k₁.val * gi) (fun _ => 1) x) ∂liftKHaar) =
        ∫ k₁, (bkSU2Char m k₁ : ℂ) * star (psActSph z (g * k₁.val * gi) (fun _ => 1) x) ∂liftKHaar :=
      integral_congr_ae (Filter.Eventually.of_forall fun k₁ => by
        simp only [map_mul, Complex.conj_ofReal, Complex.star_def])
    rw [hconj, show (∫ k₁, (bkSU2Char m k₁ : ℂ) * star (psActSph z (g * k₁.val * gi) (fun _ => 1) x) ∂liftKHaar) * ((m : ℂ) + 1) *
        (((n : ℂ) + 1) * ∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph w (k₂.val * hj) (fun _ => 1) x ∂liftKHaar) =
        ((m : ℂ) + 1) * ((n : ℂ) + 1) * ((∫ k₁, (bkSU2Char m k₁ : ℂ) * star (psActSph z (g * k₁.val * gi) (fun _ => 1) x) ∂liftKHaar) *
          (∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph w (k₂.val * hj) (fun _ => 1) x ∂liftKHaar)) by ring,
      ← hprod]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      simp only [Complex.star_def]
      ring)
  unfold sphInner
  simp_rw [hpt, integral_const_mul]
  rw [integral_integral_swap hF_int]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [integral_const_mul]
  exact congrArg (fun t : ℂ => (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * t)
    (bkModel_pair_adjoint z w hw gi hj g p)

private theorem psActSph_sphKProj_finset {ι : Type*} (I : Finset ι) (a : ι → ℂ)
    (γ : ι → BKSpinGroup) (z : ℂ) (g : BKSpinGroup) (m : ℕ) (x : BisectorSphere) :
    psActSph z g (sphKProj m (fun y => ∑ i ∈ I, a i *
      psActSph z (γ i) (fun _ => 1) y)) x =
      ∑ i ∈ I, a i * (((m : ℂ) + 1) * ∫ k, (bkSU2Char m k : ℂ) *
        psActSph z (g * k.val * γ i) (fun _ => 1) x ∂liftKHaar) := by
  let c : ℂ := (sphCocycle g⁻¹ x : ℂ) ^ (-z)
  let d : ℂ := (m : ℂ) + 1
  let B (q : BisectorSphere × bkRayleighCompactSubgroup) : BisectorSphere :=
    boundarySphereAction q.2.val⁻¹ (boundarySphereAction g⁻¹ q.1)
  let j (k : bkRayleighCompactSubgroup) : BisectorSphere × bkRayleighCompactSubgroup := (x, k)
  let β := B ∘ j
  have hB : Continuous B := liftKAction_continuous_prod g
  have hc : Continuous (fun _ : bkRayleighCompactSubgroup => x) := continuous_const
  have hid : Continuous (fun k : bkRayleighCompactSubgroup => k) := continuous_id
  have hj : Continuous j := hc.prodMk hid
  have hβ : Continuous β := hB.comp hj
  let f (i : ι) (k : bkRayleighCompactSubgroup) : ℂ :=
    c * (d * ((bkSU2Char m k : ℂ) * (a i * psActSph z (γ i) (fun _ => 1) (β k))))
  have hint (i : ι) : Integrable (f i) liftKHaar :=
    (continuous_const.mul (continuous_const.mul ((liftSU2Char_continuous m).mul
      (continuous_const.mul ((psActSph_continuous z (γ i) (continuous_const (y := (1 : ℂ)))).comp hβ))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ k, ∑ i ∈ I, f i k ∂liftKHaar := by
      change c * (d * ∫ k, (bkSU2Char m k : ℂ) *
        (∑ i ∈ I, a i * psActSph z (γ i) (fun _ => 1) (β k)) ∂liftKHaar) = _
      simp only [← integral_const_mul, f, Finset.mul_sum]
    _ = ∑ i ∈ I, ∫ k, f i k ∂liftKHaar := integral_finsetSum _ (fun i _ => hint i)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp only [f]
      have hact : psActSph z (g * k.val * γ i) (fun _ => 1) x =
          c * psActSph z (γ i) (fun _ => 1) (β k) := by
        rw [psActSph_mul, psActSph_mul, psActSph, psActSph_k]
        rfl
      rw [hact]
      dsimp only [d]
      ring

private theorem psActSph_sphKProj_integral (z : ℂ) (g γ : BKSpinGroup) (m : ℕ) :
    (fun x => ((m : ℂ) + 1) * ∫ k, (bkSU2Char m k : ℂ) *
        psActSph z (g * k.val * γ) (fun _ => 1) x ∂liftKHaar) =
      psActSph z g (sphKProj m (psActSph z γ (fun _ => 1))) := by
  funext x
  simpa only [Finset.sum_singleton, one_mul] using
    (psActSph_sphKProj_finset ({()} : Finset Unit) (fun _ => 1) (fun _ => γ) z g m x).symm

private theorem sphInner_finset {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (F : ι → BisectorSphere → ℂ) (H : κ → BisectorSphere → ℂ)
    (hF : ∀ i, Continuous (F i)) (hH : ∀ j, Continuous (H j)) :
    sphInner (fun x => ∑ i ∈ I, a i * F i x) (fun x => ∑ j ∈ J, b j * H j x) =
      ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j * sphInner (F i) (H j) := by
  have hint (i : ι) (j : κ) :
      Integrable (fun x => star (a i * F i x) * (b j * H j x)) liftSphereProb :=
    ((continuous_const.mul (hF i)).star.mul (continuous_const.mul (hH j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold sphInner
  simp only [Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  have hswap (x : BisectorSphere) :
      (∑ j ∈ J, ∑ i ∈ I, star (a i * F i x) * (b j * H j x)) =
        ∑ i ∈ I, ∑ j ∈ J, star (a i * F i x) * (b j * H j x) :=
    Finset.sum_comm
  simp only [Complex.star_def] at hswap
  simp only [hswap]
  let C (i : ι) (j : κ) (x : BisectorSphere) : ℂ :=
    star (a i * F i x) * (b j * H j x)
  change (∫ x, ∑ i ∈ I, ∑ j ∈ J, C i j x ∂liftSphereProb) = _
  have hsum (i : ι) : Integrable (fun x => ∑ j ∈ J, C i j x) liftSphereProb :=
    integrable_finsetSum J (fun j _ => hint i j)
  rw [integral_finsetSum I (f := fun i x => ∑ j ∈ J, C i j x) (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum J (f := C i) (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [C, Complex.star_def, map_mul]
  ring

private theorem liftCartan_continuous : Continuous bkCartanT := by
  have hf : Continuous bkFrobenius := by
    unfold bkFrobenius
    apply Continuous.sqrt
    have hs (i j : Fin 2) : Continuous (fun g : BKSpinGroup => ‖(g : BisectorMatrix) i j‖ ^ 2) :=
      (((continuous_apply_apply i j).comp
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous).norm).pow 2
    simp only [Fin.sum_univ_two]
    exact ((hs 0 0).add (hs 0 1)).add ((hs 1 0).add (hs 1 1))
  have hz : Continuous bkCartanZ := (hf.pow 2).div_const 2
  exact Continuous.log (hz.add ((hz.pow 2).sub continuous_const).sqrt) fun g => by
    linarith [one_le_bkCartanZ g, Real.sqrt_nonneg (bkCartanZ g ^ 2 - 1)]


theorem bkCyclic_finset_transfer {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) {u : V} (rep : BKSphericalSpectralRep ρ u)
    {s₀ : ℝ} (hs₀2 : s₀ < 2) (hexcl : rep.ν_comp (Set.Ioc s₀ 2) = 0)
    {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (gi : ι → BKSpinGroup) (hj : κ → BKSpinGroup) (m n : ℕ) (g : BKSpinGroup) :
    let v : V := ∑ i ∈ I, a i • ρ.operator (gi i) u
    let w : V := ∑ j ∈ J, b j • ρ.operator (hj j) u
    let fT (r : ℝ) : BisectorSphere → ℂ :=
      fun x => ∑ i ∈ I, a i * psActSph (1 + (r : ℂ) * Complex.I) (gi i) (fun _ => 1) x
    let hT (r : ℝ) : BisectorSphere → ℂ :=
      fun x => ∑ j ∈ J, b j * psActSph (1 + (r : ℂ) * Complex.I) (hj j) (fun _ => 1) x
    let fC (s : ℝ) : BisectorSphere → ℂ :=
      fun x => ∑ i ∈ I, a i * psActSph (s : ℂ) (gi i) (fun _ => 1) x
    let hC (s : ℝ) : BisectorSphere → ℂ :=
      fun x => ∑ j ∈ J, b j * psActSph (s : ℂ) (hj j) (fun _ => 1) x
    ⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ =
      (∫ r, sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r)))
        (sphKProj n (hT r)) ∂rep.ν_temp) +
      (∫ s, sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s))))
        (sphKProj n (hC s)) ∂rep.ν_comp) ∧
    Integrable (fun r : ℝ => sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r)))
      (sphKProj n (hT r))) rep.ν_temp ∧
    Integrable (fun s => sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s))))
      (sphKProj n (hC s))) rep.ν_comp := by
  have := rep.finite_temp; have := rep.finite_comp
  intro v w fT hT fC hC
  let X (i : ι) (j : κ) (p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) : BKSpinGroup :=
    (hj j)⁻¹ * p.2.val⁻¹ * g * p.1.val * gi i
  have hX_cont (i : ι) (j : κ) : Continuous (X i j) := by
    have hk : Continuous (fun k : bkRayleighCompactSubgroup => k.val) := continuous_subtype_val
    dsimp [X]
    exact (((continuous_const.mul (hk.comp continuous_snd).inv).mul continuous_const).mul
      (hk.comp continuous_fst)).mul continuous_const
  -- 1. Expand LHS as finite sum over I × J of K × K integrals of ⟪ρ(X i j p) u, u⟫
  have hlhs_exp : ⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ =
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
        ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
          (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * ⟪ρ.operator (X i j p) u, u⟫_ℂ
          ∂(liftKHaar.prod liftKHaar) := by
    rw [← inner_conj_symm, sphProj_inner, map_mul, show starRingEnd ℂ ((n : ℂ) + 1) = (n : ℂ) + 1 by simp,
      ← integral_conj]
    have hstep1 : (∫ k₂, starRingEnd ℂ ((bkSU2Char n k₂ : ℂ) * ⟪ρ.operator k₂.val w, ρ.operator g (sphProj ρ m v)⟫_ℂ) ∂liftKHaar) =
        ∫ k₂, (bkSU2Char n k₂ : ℂ) * (((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) *
          ⟪ρ.operator (k₂.val⁻¹ * g * k₁.val) v, w⟫_ℂ ∂liftKHaar) ∂liftKHaar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun k₂ => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
      rw [show ⟪ρ.operator g (sphProj ρ m v), ρ.operator k₂.val w⟫_ℂ =
          ⟪ρ.operator (k₂.val⁻¹ * g) (sphProj ρ m v), w⟫_ℂ by
        rw [ρ.map_mul]
        simpa only [inv_inv] using (bkUnitaryAction_inner_inv ρ k₂.val⁻¹ _ w).symm]
      rw [bkUnitaryAction_inner_inv, sphProj_inner]
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
      dsimp only
      rw [← bkUnitaryAction_inner_inv, ← ρ.map_mul]
    rw [hstep1]
    have hvw (k₁ k₂ : bkRayleighCompactSubgroup) :
        ⟪ρ.operator (k₂.val⁻¹ * g * k₁.val) v, w⟫_ℂ =
        ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j * ⟪ρ.operator (X i j (k₁, k₂)) u, u⟫_ℂ := by
      dsimp only [v, w]; rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, ← ρ.map_mul]
      have hinner := (bkUnitaryAction_inner_inv ρ (hj j)⁻¹
        (ρ.operator (k₂.val⁻¹ * g * k₁.val * gi i) u) u).symm
      rw [inv_inv, ← ρ.map_mul] at hinner
      rw [hinner]
      simp only [X, mul_assoc, Complex.star_def, mul_assoc]
    simp_rw [hvw]
    have hint_ij (i : ι) (j : κ) : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
        (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * ⟪ρ.operator (X i j p) u, u⟫_ℂ)
        (liftKHaar.prod liftKHaar) :=
      ((((liftSU2Char_continuous m).comp continuous_fst).mul ((liftSU2Char_continuous n).comp continuous_snd)).mul
        (((ρ.strong_continuous u).comp (hX_cont i j)).inner continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hpull : (∫ k₂, (bkSU2Char n k₂ : ℂ) * (((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) *
          (∑ i ∈ I, ∑ j ∈ J, star (a i) * b j * ⟪ρ.operator (X i j (k₁, k₂)) u, u⟫_ℂ) ∂liftKHaar) ∂liftKHaar) =
        ((m : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
          ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
            (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * ⟪ρ.operator (X i j p) u, u⟫_ℂ
            ∂(liftKHaar.prod liftKHaar) := by
      have h1 (k₂ : bkRayleighCompactSubgroup) :
          (bkSU2Char n k₂ : ℂ) * (((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) *
            (∑ i ∈ I, ∑ j ∈ J, star (a i) * b j * ⟪ρ.operator (X i j (k₁, k₂)) u, u⟫_ℂ) ∂liftKHaar) =
          ((m : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
            ∫ k₁, (bkSU2Char m k₁ : ℂ) * (bkSU2Char n k₂ : ℂ) * ⟪ρ.operator (X i j (k₁, k₂)) u, u⟫_ℂ ∂liftKHaar := by
        simp_rw [Finset.mul_sum]
        have hlocal (i : ι) (j : κ) : Integrable (fun k₁ : bkRayleighCompactSubgroup =>
            (bkSU2Char m k₁ : ℂ) * (star (a i) * b j * ⟪ρ.operator (X i j (k₁, k₂)) u, u⟫_ℂ))
            liftKHaar :=
          ((liftSU2Char_continuous m).mul (continuous_const.mul
            (((ρ.strong_continuous u).comp ((hX_cont i j).comp
              (continuous_id.prodMk continuous_const))).inner continuous_const))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hlocal i j]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hlocal i j]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
      simp_rw [h1, integral_const_mul]; congr 1
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hint_ij i j).integral_prod_right).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => ((hint_ij i j).integral_prod_right).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_prod_symm _ (hint_ij i j)]
    rw [hpull]; ring
  -- 2. Model tempered expansion for every r
  have hmodel_T (r : ℝ) :
      sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r))) (sphKProj n (hT r)) =
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
        ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
          (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * (bkTemperedSpherical r (X i j p) : ℂ)
          ∂(liftKHaar.prod liftKHaar) := by
    set z : ℂ := 1 + (r : ℂ) * Complex.I
    let F (i : ι) (x : BisectorSphere) : ℂ :=
      ((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph z (g * k₁.val * gi i) (fun _ => 1) x ∂liftKHaar
    let H (j : κ) (x : BisectorSphere) : ℂ :=
      ((n : ℂ) + 1) * ∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph z (k₂.val * hj j) (fun _ => 1) x ∂liftKHaar
    have hF_sum (x : BisectorSphere) : psActSph z g (sphKProj m (fT r)) x = ∑ i ∈ I, a i * F i x :=
      psActSph_sphKProj_finset I a gi z g m x
    have hH_sum (x : BisectorSphere) : sphKProj n (hT r) x = ∑ j ∈ J, b j * H j x := by
      simpa only [psActSph_one, one_mul] using psActSph_sphKProj_finset J b hj z 1 n x
    have hc : Continuous (fun _ : BisectorSphere => (1 : ℂ)) := continuous_const
    have hFc (i : ι) : Continuous (F i) := by
      rw [show F i = _ from psActSph_sphKProj_integral z g (gi i) m]
      exact psActSph_continuous z g (sphKProj_continuous m (psActSph_continuous z (gi i) hc))
    have hHc (j : κ) : Continuous (H j) := by
      have h := psActSph_sphKProj_integral z 1 (hj j) n
      simp only [one_mul] at h
      rw [show H j = psActSph z 1 (sphKProj n (psActSph z (hj j) (fun _ => 1))) from h]
      exact psActSph_continuous z 1 (sphKProj_continuous n (psActSph_continuous z (hj j) hc))
    change sphInner (psActSph z g (sphKProj m (fT r))) (sphKProj n (hT r)) = _
    rw [funext hF_sum, funext hH_sum, sphInner_finset I J a b F H hFc hHc]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [bkModel_single_expand z z (by simp [z]; ring) (gi i) (hj j) g m n]
    dsimp only [z]
    simp only [psActSph_spherical_temp]
    dsimp only [X]
    ring
  -- 3. Model complementary expansion for s ∈ Ioo 1 2
  have hmodel_C {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
      sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s)))) (sphKProj n (hC s)) =
      ((m : ℂ) + 1) * ((n : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
        ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
          (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * bkSphericalCoefficient s (X i j p)
          ∂(liftKHaar.prod liftKHaar) := by
    let F (i : ι) (x : BisectorSphere) : ℂ :=
      ((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph ((2 - s : ℝ) : ℂ) (g * k₁.val * gi i) (fun _ => 1) x ∂liftKHaar
    let H (j : κ) (x : BisectorSphere) : ℂ :=
      ((n : ℂ) + 1) * ∫ k₂, (bkSU2Char n k₂ : ℂ) * psActSph (s : ℂ) (k₂.val * hj j) (fun _ => 1) x ∂liftKHaar
    have hF_sum (x : BisectorSphere) :
        compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s))) x = ∑ i ∈ I, a i * F i x := by
      have hfC_cont : Continuous (fC s) := continuous_finsetSum _ fun i _ =>
        continuous_const.mul (psActSph_continuous (s : ℂ) (gi i) continuous_const)
      have harg (y : BisectorSphere) :
          psActSph (s : ℂ) g (sphKProj m (fC s)) y =
          ∑ i ∈ I, a i * (((m : ℂ) + 1) * ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph (s : ℂ) (g * k₁.val * gi i) (fun _ => 1) y ∂liftKHaar) := by
        exact psActSph_sphKProj_finset I a gi (s : ℂ) g m y
      unfold compIntertwiner; simp_rw [harg, Finset.mul_sum]
      let K (y : BisectorSphere) : ℝ := (s - 1) * ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) ^ ((s - 1) - 1)
      have hK_int : Integrable K liftSphereProb := compIntertwiner_kernel_integrable hs1 hs2 x
      have hterm_int (i : ι) : Integrable (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
          (K q.1 : ℂ) * ((bkSU2Char m q.2 : ℂ) * psActSph (s : ℂ) (g * q.2.val * gi i) (fun _ => 1) q.1))
          (liftSphereProb.prod liftKHaar) := by
        have hact : Continuous (fun q : BisectorSphere × bkRayleighCompactSubgroup =>
            (bkSU2Char m q.2 : ℂ) * psActSph (s : ℂ) (g * q.2.val * gi i) (fun _ => 1) q.1) := by
          have heq (q : BisectorSphere × bkRayleighCompactSubgroup) :
              psActSph (s : ℂ) (g * q.2.val * gi i) (fun _ => 1) q.1 =
                ((sphCocycle g⁻¹ q.1 : ℂ) ^ (-(s : ℂ))) *
                  psActSph (s : ℂ) (gi i) (fun _ => 1) (boundarySphereAction q.2.val⁻¹ (boundarySphereAction g⁻¹ q.1)) := by
            rw [psActSph_mul, psActSph_mul, psActSph, psActSph_k]
          simp only [heq]
          exact ((liftSU2Char_continuous m).comp continuous_snd).mul
            ((Continuous.cpow (Complex.continuous_ofReal.comp ((sphCocycle_continuous g⁻¹).comp continuous_fst))
              continuous_const fun q => Or.inl (by simp [sphCocycle_pos])).mul
              ((psActSph_continuous (s : ℂ) (gi i) continuous_const).comp (liftKAction_continuous_prod g)))
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hact.continuousOn
        refine ((hK_int.norm.mul_const (max M 0)).comp_fst liftKHaar).mono'
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
            hact.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left ((hM q (Set.mem_univ q)).trans (le_max_left M 0)) (norm_nonneg _)
      rw [integral_finsetSum _ fun i _ => by
        have h1 := ((hterm_int i).integral_prod_left).const_mul (a i * ((m : ℂ) + 1))
        refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        simp only [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (∫ y, (K y : ℂ) * (a i * (((m : ℂ) + 1) *
            ∫ k₁, (bkSU2Char m k₁ : ℂ) * psActSph (s : ℂ) (g * k₁.val * gi i) (fun _ => 1) y ∂liftKHaar)) ∂liftSphereProb) =
          a i * ((m : ℂ) + 1) * ∫ y, ∫ k₁, (K y : ℂ) * ((bkSU2Char m k₁ : ℂ) *
            psActSph (s : ℂ) (g * k₁.val * gi i) (fun _ => 1) y) ∂liftKHaar ∂liftSphereProb := by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        simp only [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by dsimp only; ring)
      rw [h1, integral_integral_swap (hterm_int i), mul_assoc]; congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ => ?_)
      have h2 : (∫ y, (K y : ℂ) * ((bkSU2Char m k₁ : ℂ) * psActSph (s : ℂ) (g * k₁.val * gi i) (fun _ => 1) y) ∂liftSphereProb) =
          (bkSU2Char m k₁ : ℂ) * compIntertwiner s (psActSph (s : ℂ) (g * k₁.val * gi i) (fun _ => 1)) x := by
        unfold compIntertwiner; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
      dsimp only
      rw [h2, compIntertwiner_intertwine hs1 hs2 (g * k₁.val * gi i) continuous_const x]
      have h1_fn : compIntertwiner s (fun _ => 1) = fun _ => 1 := funext fun y => compIntertwiner_one hs1 hs2 y
      rw [h1_fn]
    have hH_sum (x : BisectorSphere) : sphKProj n (hC s) x = ∑ j ∈ J, b j * H j x := by
      simpa only [psActSph_one, one_mul] using psActSph_sphKProj_finset J b hj (s : ℂ) 1 n x
    have hc : Continuous (fun _ : BisectorSphere => (1 : ℂ)) := continuous_const
    have hFc (i : ι) : Continuous (F i) := by
      rw [show F i = _ from psActSph_sphKProj_integral ((2 - s : ℝ) : ℂ) g (gi i) m]
      exact psActSph_continuous _ g (sphKProj_continuous m (psActSph_continuous _ (gi i) hc))
    have hHc (j : κ) : Continuous (H j) := by
      have h := psActSph_sphKProj_integral (s : ℂ) 1 (hj j) n
      simp only [one_mul] at h
      rw [show H j = psActSph (s : ℂ) 1 (sphKProj n (psActSph (s : ℂ) (hj j) (fun _ => 1))) from h]
      exact psActSph_continuous _ _ (sphKProj_continuous n (psActSph_continuous _ (hj j) hc))
    rw [funext hF_sum, funext hH_sum, sphInner_finset I J a b F H hFc hHc]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [bkModel_single_expand ((2 - s : ℝ) : ℂ) (s : ℂ) (by simp) (gi i) (hj j) g m n]
    have h2s (x : BKSpinGroup) : sphInner (psActSph ((2 - s : ℝ) : ℂ) x (fun _ => 1)) (fun _ => 1) =
        bkSphericalCoefficient s x := by
      unfold sphInner psActSph
      have hlhs : (∫ y, star (((sphCocycle x⁻¹ y : ℂ) ^ (-((2 - s : ℝ) : ℂ))) * 1) * 1 ∂liftSphereProb) =
          ((∫ y, sphCocycle x⁻¹ y ^ (-(2 - s)) ∂liftSphereProb : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [mul_one, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (sphCocycle_pos x⁻¹ y).le,
          Complex.star_def, Complex.conj_ofReal]
      have hdef : bkSphericalCoefficient s x =
          if bkCartanT x = 0 then (1 : ℂ)
          else ((Real.sinh ((s - 1) * bkCartanT x) / ((s - 1) * Real.sinh (bkCartanT x)) : ℝ) : ℂ) := rfl
      rw [hlhs, sph_cocycle_rpow_integral (2 - s) x, hdef]
      split_ifs with ht0 hs_eq
      · simp
      · linarith
      · congr 1
        have h1 : (2 - s - 1) * bkCartanT x = -((s - 1) * bkCartanT x) := by ring
        have h2 : (2 - s - 1) * Real.sinh (bkCartanT x) = -((s - 1) * Real.sinh (bkCartanT x)) := by ring
        rw [h1, h2, Real.sinh_neg, neg_div_neg_eq]
    simp_rw [h2s]; ring
  -- 4. Substitute `rep.coeff_eq` and Fubini with `rep.ν_temp` and `rep.ν_comp`
  have hae_comp : ∀ᵐ s ∂rep.ν_comp, s ∈ Set.Ioo (1 : ℝ) 2 := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (measure_union_null rep.comp_support hexcl)
    by_cases h12 : s ∈ Set.Ioc (1 : ℝ) 2
    · exact Or.inr ⟨by by_contra hle; exact hs ⟨h12.1, (not_lt.mp hle).trans_lt hs₀2⟩, h12.2⟩
    · exact Or.inl h12
  have hT_int (i : ι) (j : κ) : Integrable (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
      (bkSU2Char m q.1.1 : ℂ) * (bkSU2Char n q.1.2 : ℂ) * (bkTemperedSpherical q.2 (X i j q.1) : ℂ))
      ((liftKHaar.prod liftKHaar).prod rep.ν_temp) := by
    have hmeas : Measurable (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
        (bkTemperedSpherical q.2 (X i j q.1) : ℂ)) := by
      have ht : Continuous (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
          bkCartanT (X i j q.1)) := liftCartan_continuous.comp ((hX_cont i j).comp continuous_fst)
      refine Complex.continuous_ofReal.measurable.comp ?_
      unfold bkTemperedSpherical
      exact Measurable.ite (ht.measurable (measurableSet_singleton 0)) measurable_const
        (Measurable.ite (measurable_snd (measurableSet_singleton 0)) (ht.measurable.div (Real.continuous_sinh.measurable.comp ht.measurable))
          ((Real.continuous_sin.measurable.comp (measurable_snd.mul ht.measurable)).div
            (measurable_snd.mul (Real.continuous_sinh.measurable.comp ht.measurable))))
    refine Integrable.of_bound
      ((((liftSU2Char_continuous m).comp (continuous_fst.comp continuous_fst)).measurable.mul
        ((liftSU2Char_continuous n).comp (continuous_snd.comp continuous_fst)).measurable).mul hmeas).aestronglyMeasurable
      (((m : ℝ) + 1) * ((n : ℝ) + 1)) (Filter.Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := liftSU2Char_abs_le m q.1.1; have h2 := liftSU2Char_abs_le n q.1.2
    have h3 : |bkTemperedSpherical q.2 (X i j q.1)| ≤ 1 :=
      (abs_bkTemperedSpherical_le_xi q.2 (X i j q.1)).trans (bkHarishChandraXi_le_one _)
    calc |bkSU2Char m q.1.1| * |bkSU2Char n q.1.2| * |bkTemperedSpherical q.2 (X i j q.1)|
        ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * 1 := by gcongr
      _ = ((m : ℝ) + 1) * ((n : ℝ) + 1) := mul_one _
  have hC_int (i : ι) (j : κ) : Integrable (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
      (bkSU2Char m q.1.1 : ℂ) * (bkSU2Char n q.1.2 : ℂ) * bkSphericalCoefficient q.2 (X i j q.1))
      ((liftKHaar.prod liftKHaar).prod rep.ν_comp) := by
    have hmeas : Measurable (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
        bkSphericalCoefficient q.2 (X i j q.1)) := by
      have ht : Continuous (fun q : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × ℝ =>
          bkCartanT (X i j q.1)) := liftCartan_continuous.comp ((hX_cont i j).comp continuous_fst)
      unfold bkSphericalCoefficient
      exact Measurable.ite (ht.measurable (measurableSet_singleton 0)) measurable_const
        (Complex.continuous_ofReal.measurable.comp
          ((Real.continuous_sinh.measurable.comp ((measurable_snd.sub measurable_const).mul ht.measurable)).div
            ((measurable_snd.sub measurable_const).mul (Real.continuous_sinh.measurable.comp ht.measurable))))
    have hae_prod : ∀ᵐ q ∂((liftKHaar.prod liftKHaar).prod rep.ν_comp), q.2 ∈ Set.Ioo (1 : ℝ) 2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_comp
    refine Integrable.of_bound
      ((((liftSU2Char_continuous m).comp (continuous_fst.comp continuous_fst)).measurable.mul
        ((liftSU2Char_continuous n).comp (continuous_snd.comp continuous_fst)).measurable).mul hmeas).aestronglyMeasurable
      (((m : ℝ) + 1) * ((n : ℝ) + 1)) ?_
    filter_upwards [hae_prod] with q hq
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := liftSU2Char_abs_le m q.1.1; have h2 := liftSU2Char_abs_le n q.1.2
    have h3 : ‖bkSphericalCoefficient q.2 (X i j q.1)‖ ≤ 1 := by
      change ‖if bkCartanT (X i j q.1) = 0 then (1 : ℂ)
        else ((Real.sinh ((q.2 - 1) * bkCartanT (X i j q.1)) /
          ((q.2 - 1) * Real.sinh (bkCartanT (X i j q.1))) : ℝ) : ℂ)‖ ≤ 1
      split_ifs with ht0
      · simp
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have htpos : 0 < bkCartanT (X i j q.1) := lt_of_le_of_ne (bkCartanT_nonneg _) (Ne.symm ht0)
        have ha : 0 < q.2 - 1 := sub_pos.mpr hq.1
        have hsinh : 0 < Real.sinh (bkCartanT (X i j q.1)) := Real.sinh_pos_iff.mpr htpos
        rw [abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg ha.le htpos.le))
          (mul_nonneg ha.le hsinh.le)), div_le_one (mul_pos ha hsinh)]
        have hmono : MonotoneOn (fun y => (q.2 - 1) * Real.sinh y - Real.sinh ((q.2 - 1) * y))
            (Set.Icc 0 (bkCartanT (X i j q.1))) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 _) (by fun_prop) (by fun_prop) fun y hy => ?_
          have hy0 : 0 ≤ y := (interior_subset hy).1
          have hd : HasDerivAt (fun x => (q.2 - 1) * Real.sinh x - Real.sinh ((q.2 - 1) * x))
              ((q.2 - 1) * (Real.cosh y - Real.cosh ((q.2 - 1) * y))) y := by
            have h1 := (Real.hasDerivAt_sinh y).const_mul (q.2 - 1)
            have h2 := (Real.hasDerivAt_sinh ((q.2 - 1) * y)).comp y (by simpa using (hasDerivAt_id y).const_mul (q.2 - 1))
            convert h1.sub h2 using 1
            · funext x
              simp only [Pi.sub_apply, Function.comp_apply]
            · ring
          rw [hd.deriv]
          exact mul_nonneg ha.le (sub_nonneg.mpr (Real.cosh_le_cosh.mpr
            (by rw [abs_of_nonneg (mul_nonneg ha.le hy0), abs_of_nonneg hy0]; nlinarith [hq.2])))
        have h0 := hmono ⟨le_rfl, htpos.le⟩ ⟨htpos.le, le_rfl⟩ htpos.le
        simp at h0; linarith
    calc |bkSU2Char m q.1.1| * |bkSU2Char n q.1.2| * ‖bkSphericalCoefficient q.2 (X i j q.1)‖
        ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * 1 := by gcongr
      _ = ((m : ℝ) + 1) * ((n : ℝ) + 1) := mul_one _
  have hcomp_congr :
      (∫ s, sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s)))) (sphKProj n (hC s)) ∂rep.ν_comp) =
      ∫ s, (((m : ℂ) + 1) * ((n : ℂ) + 1) * ∑ i ∈ I, ∑ j ∈ J, star (a i) * b j *
        ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
          (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) * bkSphericalCoefficient s (X i j p)
          ∂(liftKHaar.prod liftKHaar)) ∂rep.ν_comp := by
    refine integral_congr_ae ?_
    filter_upwards [hae_comp] with s hs; exact hmodel_C hs.1 hs.2
  have hint_T : Integrable (fun r : ℝ => sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r)))
      (sphKProj n (hT r))) rep.ν_temp := by
    simp_rw [hmodel_T]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hT_int i j).integral_prod_right).const_mul _).const_mul _
  have hint_C : Integrable (fun s => sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s))))
      (sphKProj n (hC s))) rep.ν_comp := by
    refine ((integrable_finsetSum I fun i _ => integrable_finsetSum J fun j _ =>
      ((hC_int i j).integral_prod_right).const_mul (star (a i) * b j)).const_mul
        (((m : ℂ) + 1) * ((n : ℂ) + 1))).congr ?_
    filter_upwards [hae_comp] with s hs; exact (hmodel_C hs.1 hs.2).symm
  refine ⟨?_, hint_T, hint_C⟩
  rw [hlhs_exp, hcomp_congr]
  simp_rw [hmodel_T, integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hT_int i j).integral_prod_right).const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((hC_int i j).integral_prod_right).const_mul _,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((hT_int i j).integral_prod_right).const_mul _,
    integral_finsetSum _ fun j _ => ((hC_int i j).integral_prod_right).const_mul _,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, ← mul_add]
  have hswapT := integral_integral_swap
    (f := fun p r => (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) *
      (bkTemperedSpherical r (X i j p) : ℂ)) (hT_int i j)
  have hswapC := integral_integral_swap
    (f := fun p s => (bkSU2Char m p.1 : ℂ) * (bkSU2Char n p.2 : ℂ) *
      bkSphericalCoefficient s (X i j p)) (hC_int i j)
  rw [← hswapT, ← hswapC,
    ← integral_add (hT_int i j).integral_prod_left (hC_int i j).integral_prod_left]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [rep.coeff_eq (X i j p), mul_add, integral_const_mul, integral_const_mul]

theorem bkCyclic_ktype_mixing_bound {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (s₀ θ C₀ : ℝ)
    (hs₀ : 1 < s₀) (hs₀2 : s₀ < 2) (hC₀ : 0 ≤ C₀)
    (htemp : ∀ g : BKSpinGroup, bkHarishChandraXi g ≤ C₀ * bkMixingDecay θ g)
    (hcomp : ∀ s : ℝ, 1 ≤ s → s ≤ s₀ → ∀ g : BKSpinGroup,
      ‖bkSphericalCoefficient s g‖ ≤ C₀ * bkMixingDecay θ g)
    {u : V} (rep : BKSphericalSpectralRep ρ u) (hexcl : rep.ν_comp (Set.Ioc s₀ 2) = 0)
    (m n : ℕ) {v w : V} (hv : v ∈ bkCyclicSubspace ρ u) (hw : w ∈ bkCyclicSubspace ρ u)
    (g : BKSpinGroup) :
    ‖⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ‖ ≤
      C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖sphProj ρ m v‖ * ‖sphProj ρ n w‖ *
        bkMixingDecay θ g := by
  have := rep.finite_temp; have := rep.finite_comp
  have hdec_nn : 0 ≤ bkMixingDecay θ g := by unfold bkMixingDecay bkFrobenius; positivity
  set D := C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) * bkMixingDecay θ g
  have hD_nn : 0 ≤ D := by positivity
  have hae_comp : ∀ᵐ s ∂rep.ν_comp, s ∈ Set.Ioc (1 : ℝ) s₀ := by
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (measure_union_null rep.comp_support hexcl)
    by_cases h12 : s ∈ Set.Ioc (1 : ℝ) 2
    · exact Or.inr ⟨by by_contra hle; exact hs ⟨h12.1, not_lt.mp hle⟩, h12.2⟩
    · exact Or.inl h12
  have hspan_bound : ∀ x ∈ bkCyclicSpan ρ u, ∀ y ∈ bkCyclicSpan ρ u,
      ‖⟪ρ.operator g (sphProj ρ m x), sphProj ρ n y⟫_ℂ‖ ≤ D * ‖sphProj ρ m x‖ * ‖sphProj ρ n y‖ := by
    intro x hx y hy
    obtain ⟨fx, hfx_supp, rfl⟩ := Submodule.mem_span_set.mp hx
    obtain ⟨fy, hfy_supp, rfl⟩ := Submodule.mem_span_set.mp hy
    let gi (p : V) : BKSpinGroup := if h : p ∈ fx.support then Classical.choose (hfx_supp h) else 1
    let hj (q : V) : BKSpinGroup := if h : q ∈ fy.support then Classical.choose (hfy_supp h) else 1
    have hgi (p : V) (hp : p ∈ fx.support) : p = ρ.operator (gi p) u := by
      simpa only [gi, dite_eq_left hp] using Classical.choose_spec (hfx_supp hp)
    have hhj (q : V) (hq : q ∈ fy.support) : q = ρ.operator (hj q) u := by
      simpa only [hj, dite_eq_left hq] using Classical.choose_spec (hfy_supp hq)
    have hx_eq : fx.sum (fun p c => c • p) = ∑ p ∈ fx.support, fx p • ρ.operator (gi p) u := by
      rw [Finsupp.sum]; exact Finset.sum_congr rfl fun p hp => by rw [← hgi p hp]
    have hy_eq : fy.sum (fun q c => c • q) = ∑ q ∈ fy.support, fy q • ρ.operator (hj q) u := by
      rw [Finsupp.sum]; exact Finset.sum_congr rfl fun q hq => by rw [← hhj q hq]
    rw [hx_eq, hy_eq]
    set v0 : V := ∑ p ∈ fx.support, fx p • ρ.operator (gi p) u
    set w0 : V := ∑ q ∈ fy.support, fy q • ρ.operator (hj q) u
    let fT (r : ℝ) : BisectorSphere → ℂ :=
      fun z => ∑ p ∈ fx.support, fx p * psActSph (1 + (r : ℂ) * Complex.I) (gi p) (fun _ => 1) z
    let hT (r : ℝ) : BisectorSphere → ℂ :=
      fun z => ∑ q ∈ fy.support, fy q * psActSph (1 + (r : ℂ) * Complex.I) (hj q) (fun _ => 1) z
    let fC (s : ℝ) : BisectorSphere → ℂ :=
      fun z => ∑ p ∈ fx.support, fx p * psActSph (s : ℂ) (gi p) (fun _ => 1) z
    let hC (s : ℝ) : BisectorSphere → ℂ :=
      fun z => ∑ q ∈ fy.support, fy q * psActSph (s : ℂ) (hj q) (fun _ => 1) z
    have htr_g := bkCyclic_finset_transfer ρ rep hs₀2 hexcl fx.support fy.support fx fy gi hj m n g
    have htr_v := bkCyclic_finset_transfer ρ rep hs₀2 hexcl fx.support fx.support fx fx gi gi m m 1
    have htr_w := bkCyclic_finset_transfer ρ rep hs₀2 hexcl fy.support fy.support fy fy hj hj n n 1
    dsimp only at htr_g htr_v htr_w
    rw [ρ.map_one] at htr_v htr_w
    let AT (r : ℝ) : ℝ := Real.sqrt (∫ z, ‖sphKProj m (fT r) z‖ ^ 2 ∂liftSphereProb)
    let BT (r : ℝ) : ℝ := Real.sqrt (∫ z, ‖sphKProj n (hT r) z‖ ^ 2 ∂liftSphereProb)
    let AC (s : ℝ) : ℝ := Real.sqrt ((sphInner (compIntertwiner s (sphKProj m (fC s))) (sphKProj m (fC s))).re)
    let BC (s : ℝ) : ℝ := Real.sqrt ((sphInner (compIntertwiner s (sphKProj n (hC s))) (sphKProj n (hC s))).re)
    have hfTc (r : ℝ) : Continuous (fT r) := continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (psActSph_continuous _ _ continuous_const)
    have hhTc (r : ℝ) : Continuous (hT r) := continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (psActSph_continuous _ _ continuous_const)
    have hfCc (s : ℝ) : Continuous (fC s) := continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (psActSph_continuous _ _ continuous_const)
    have hhCc (s : ℝ) : Continuous (hC s) := continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (psActSph_continuous _ _ continuous_const)
    have hAT_sq (r : ℝ) : AT r ^ 2 = (sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj m (fT r))) (sphKProj m (fT r))).re := by
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      have h1 : sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj m (fT r))) (sphKProj m (fT r)) =
          ((∫ z, ‖sphKProj m (fT r) z‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
        unfold sphInner; rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [psActSph_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re]
    have hBT_sq (r : ℝ) : BT r ^ 2 = (sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj n (hT r))) (sphKProj n (hT r))).re := by
      rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      have h1 : sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj n (hT r))) (sphKProj n (hT r)) =
          ((∫ z, ‖sphKProj n (hT r) z‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
        unfold sphInner; rw [← integral_complex_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only
        rw [psActSph_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re]
    have hAC_nn {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
        0 ≤ (sphInner (compIntertwiner s (sphKProj m (fC s))) (sphKProj m (fC s))).re := by
      rcases Nat.even_or_odd m with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
      · rw [← two_mul ℓ]; unfold sphInner
        have h1 : (∫ z, star (compIntertwiner s (sphKProj (2 * ℓ) (fC s)) z) * sphKProj (2 * ℓ) (fC s) z ∂liftSphereProb) =
            ((compEig s ℓ * ∫ z, ‖sphKProj (2 * ℓ) (fC s) z‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
          simp_rw [compIntertwiner_on_sphKProj hs1 hs2 ℓ (hfCc s), star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [mul_comm (starRingEnd ℂ (sphKProj (2 * ℓ) (fC s) z)) (compEig s ℓ : ℂ), mul_assoc,
            Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, Complex.ofReal_re]; exact mul_nonneg (compEig_pos hs1 hs2 ℓ).le (integral_nonneg fun _ => sq_nonneg _)
      · have h0 : sphKProj (2 * ℓ + 1) (fC s) = 0 := funext fun z => sphKProj_odd_eq_zero ℓ (hfCc s) z
        simp [h0, sphInner]
    have hBC_nn {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
        0 ≤ (sphInner (compIntertwiner s (sphKProj n (hC s))) (sphKProj n (hC s))).re := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul k]; unfold sphInner
        have h1 : (∫ z, star (compIntertwiner s (sphKProj (2 * k) (hC s)) z) * sphKProj (2 * k) (hC s) z ∂liftSphereProb) =
            ((compEig s k * ∫ z, ‖sphKProj (2 * k) (hC s) z‖ ^ 2 ∂liftSphereProb : ℝ) : ℂ) := by
          simp_rw [compIntertwiner_on_sphKProj hs1 hs2 k (hhCc s), star_mul, Complex.star_def, Complex.conj_ofReal]
          rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [mul_comm (starRingEnd ℂ (sphKProj (2 * k) (hC s) z)) (compEig s k : ℂ), mul_assoc,
            Complex.conj_mul', Complex.ofReal_pow]
        rw [h1, Complex.ofReal_re]; exact mul_nonneg (compEig_pos hs1 hs2 k).le (integral_nonneg fun _ => sq_nonneg _)
      · have h0 : sphKProj (2 * k + 1) (hC s) = 0 := funext fun z => sphKProj_odd_eq_zero k (hhCc s) z
        simp [h0, sphInner]
    -- Integrability and Cauchy–Schwarz over `rep.ν_temp` and `rep.ν_comp`
    have hAT_int : Integrable (fun r => AT r ^ 2) rep.ν_temp := by
      have h1 : (fun r => AT r ^ 2) = fun r : ℝ => (sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj m (fT r))) (sphKProj m (fT r))).re :=
        funext hAT_sq
      rw [h1]; exact htr_v.2.1.re
    have hBT_int : Integrable (fun r => BT r ^ 2) rep.ν_temp := by
      have h1 : (fun r => BT r ^ 2) = fun r : ℝ => (sphInner (psActSph (1 + (r : ℂ) * Complex.I) 1 (sphKProj n (hT r))) (sphKProj n (hT r))).re :=
        funext hBT_sq
      rw [h1]; exact htr_w.2.1.re
    have hAC_sq : (fun s => AC s ^ 2) =ᵐ[rep.ν_comp]
        fun s => (sphInner (compIntertwiner s (psActSph (s : ℂ) 1 (sphKProj m (fC s)))) (sphKProj m (fC s))).re := by
      filter_upwards [hae_comp] with s hs
      have h1 : psActSph (s : ℂ) 1 (sphKProj m (fC s)) = sphKProj m (fC s) := funext fun z => psActSph_one _ _ z
      rw [h1]; exact Real.sq_sqrt (hAC_nn hs.1 (hs.2.trans_lt hs₀2))
    have hBC_sq : (fun s => BC s ^ 2) =ᵐ[rep.ν_comp]
        fun s => (sphInner (compIntertwiner s (psActSph (s : ℂ) 1 (sphKProj n (hC s)))) (sphKProj n (hC s))).re := by
      filter_upwards [hae_comp] with s hs
      have h1 : psActSph (s : ℂ) 1 (sphKProj n (hC s)) = sphKProj n (hC s) := funext fun z => psActSph_one _ _ z
      rw [h1]; exact Real.sq_sqrt (hBC_nn hs.1 (hs.2.trans_lt hs₀2))
    have hAC_int : Integrable (fun s => AC s ^ 2) rep.ν_comp := (htr_v.2.2.re).congr hAC_sq.symm
    have hBC_int : Integrable (fun s => BC s ^ 2) rep.ν_comp := (htr_w.2.2.re).congr hBC_sq.symm
    have hAT_meas : AEStronglyMeasurable AT rep.ν_temp := by
      have : AT = fun r => Real.sqrt (AT r ^ 2) := funext fun r => (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [this]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hAT_int.aestronglyMeasurable
    have hBT_meas : AEStronglyMeasurable BT rep.ν_temp := by
      have : BT = fun r => Real.sqrt (BT r ^ 2) := funext fun r => (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [this]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hBT_int.aestronglyMeasurable
    have hAC_meas : AEStronglyMeasurable AC rep.ν_comp := by
      have : AC = fun s => Real.sqrt (AC s ^ 2) := funext fun s => (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [this]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hAC_int.aestronglyMeasurable
    have hBC_meas : AEStronglyMeasurable BC rep.ν_comp := by
      have : BC = fun s => Real.sqrt (BC s ^ 2) := funext fun s => (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      rw [this]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hBC_int.aestronglyMeasurable
    have hAT_lp : MemLp AT 2 rep.ν_temp := (memLp_two_iff_integrable_sq hAT_meas).mpr hAT_int
    have hBT_lp : MemLp BT 2 rep.ν_temp := (memLp_two_iff_integrable_sq hBT_meas).mpr hBT_int
    have hAC_lp : MemLp AC 2 rep.ν_comp := (memLp_two_iff_integrable_sq hAC_meas).mpr hAC_int
    have hBC_lp : MemLp BC 2 rep.ν_comp := (memLp_two_iff_integrable_sq hBC_meas).mpr hBC_int
    have hCS_T : (∫ r, AT r * BT r ∂rep.ν_temp) ≤
        Real.sqrt (∫ r, AT r ^ 2 ∂rep.ν_temp) * Real.sqrt (∫ r, BT r ^ 2 ∂rep.ν_temp) := by
      have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (by constructor <;> norm_num)
        (Filter.Eventually.of_forall fun r => show 0 ≤ AT r from Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun r => show 0 ≤ BT r from Real.sqrt_nonneg _) (by simpa using hAT_lp) (by simpa using hBT_lp)
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
    have hCS_C : (∫ s, AC s * BC s ∂rep.ν_comp) ≤
        Real.sqrt (∫ s, AC s ^ 2 ∂rep.ν_comp) * Real.sqrt (∫ s, BC s ^ 2 ∂rep.ν_comp) := by
      have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
        (by constructor <;> norm_num)
        (Filter.Eventually.of_forall fun r => show 0 ≤ AC r from Real.sqrt_nonneg _)
        (Filter.Eventually.of_forall fun r => show 0 ≤ BC r from Real.sqrt_nonneg _) (by simpa using hAC_lp) (by simpa using hBC_lp)
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
    have hAB_T_int : Integrable (fun r => AT r * BT r) rep.ν_temp := hAT_lp.integrable_mul hBT_lp
    have hAB_C_int : Integrable (fun s => AC s * BC s) rep.ν_comp := hAC_lp.integrable_mul hBC_lp
    have hIT_le : ‖∫ r, sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r))) (sphKProj n (hT r)) ∂rep.ν_temp‖ ≤
        D * ∫ r, AT r * BT r ∂rep.ν_temp := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hAB_T_int.const_mul D)
        (Filter.Eventually.of_forall fun r => ?_))
      have h1 := model_temp_ktype_bound r m n (hfTc r) (hhTc r) g
      have h2 := htemp g
      calc ‖sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r))) (sphKProj n (hT r))‖
          ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * AT r * BT r * bkHarishChandraXi g := h1
        _ ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * AT r * BT r * (C₀ * bkMixingDecay θ g) := by
              gcongr
        _ = D * (AT r * BT r) := by dsimp [D]; ring
    have hIC_le : ‖∫ s, sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s)))) (sphKProj n (hC s)) ∂rep.ν_comp‖ ≤
        D * ∫ s, AC s * BC s ∂rep.ν_comp := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (htr_g.2.2.norm) (hAB_C_int.const_mul D) ?_)
      filter_upwards [hae_comp] with s hs
      have h1 := model_comp_ktype_bound hs.1 (hs.2.trans_lt hs₀2) m n (hfCc s) (hhCc s) g
      have h2 : (bkSphericalCoefficient s g).re ≤ C₀ * bkMixingDecay θ g :=
        (Complex.re_le_norm _).trans (hcomp s hs.1.le hs.2 g)
      calc ‖sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s)))) (sphKProj n (hC s))‖
          ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * AC s * BC s * (bkSphericalCoefficient s g).re := h1
        _ ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) * AC s * BC s * (C₀ * bkMixingDecay θ g) := by
              gcongr
        _ = D * (AC s * BC s) := by dsimp [D]; ring
    have hv_norm_sq : ‖sphProj ρ m v0‖ ^ 2 =
        (∫ r, AT r ^ 2 ∂rep.ν_temp) + (∫ s, AC s ^ 2 ∂rep.ν_comp) := by
      have hre := congrArg Complex.re htr_v.1
      change RCLike.re ⟪sphProj ρ m v0, sphProj ρ m v0⟫_ℂ = _ at hre
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
      simp only [Complex.add_re] at hre
      have hT := Complex.reCLM.integral_comp_comm htr_v.2.1
      have hC := Complex.reCLM.integral_comp_comm htr_v.2.2
      simp only [Complex.reCLM_apply] at hT hC
      rw [← hT, ← hC] at hre
      rw [hre]; congr 1
      · exact integral_congr_ae (Filter.Eventually.of_forall fun r => (hAT_sq r).symm)
      · exact integral_congr_ae (hAC_sq.symm)
    have hw_norm_sq : ‖sphProj ρ n w0‖ ^ 2 =
        (∫ r, BT r ^ 2 ∂rep.ν_temp) + (∫ s, BC s ^ 2 ∂rep.ν_comp) := by
      have hre := congrArg Complex.re htr_w.1
      change RCLike.re ⟪sphProj ρ n w0, sphProj ρ n w0⟫_ℂ = _ at hre
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
      simp only [Complex.add_re] at hre
      have hT := Complex.reCLM.integral_comp_comm htr_w.2.1
      have hC := Complex.reCLM.integral_comp_comm htr_w.2.2
      simp only [Complex.reCLM_apply] at hT hC
      rw [← hT, ← hC] at hre
      rw [hre]; congr 1
      · exact integral_congr_ae (Filter.Eventually.of_forall fun r => (hBT_sq r).symm)
      · exact integral_congr_ae (hBC_sq.symm)
    set a₁ := ∫ r, AT r ^ 2 ∂rep.ν_temp; set a₂ := ∫ s, AC s ^ 2 ∂rep.ν_comp
    set b₁ := ∫ r, BT r ^ 2 ∂rep.ν_temp; set b₂ := ∫ s, BC s ^ 2 ∂rep.ν_comp
    have ha₁ : 0 ≤ a₁ := integral_nonneg fun _ => sq_nonneg _
    have ha₂ : 0 ≤ a₂ := integral_nonneg fun _ => sq_nonneg _
    have hb₁ : 0 ≤ b₁ := integral_nonneg fun _ => sq_nonneg _
    have hb₂ : 0 ≤ b₂ := integral_nonneg fun _ => sq_nonneg _
    have h2cs : Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂ ≤
        Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂) := by
      have hsq : (Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂) ^ 2 ≤
          (Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        have h1 := Real.sq_sqrt ha₁; have h2 := Real.sq_sqrt ha₂
        have h3 := Real.sq_sqrt hb₁; have h4 := Real.sq_sqrt hb₂
        nlinarith [sq_nonneg (Real.sqrt a₁ * Real.sqrt b₂ - Real.sqrt a₂ * Real.sqrt b₁)]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc ‖⟪ρ.operator g (sphProj ρ m v0), sphProj ρ n w0⟫_ℂ‖
        ≤ ‖∫ r, sphInner (psActSph (1 + (r : ℂ) * Complex.I) g (sphKProj m (fT r))) (sphKProj n (hT r)) ∂rep.ν_temp‖ +
          ‖∫ s, sphInner (compIntertwiner s (psActSph (s : ℂ) g (sphKProj m (fC s)))) (sphKProj n (hC s)) ∂rep.ν_comp‖ := by
            rw [htr_g.1]; exact norm_add_le _ _
      _ ≤ D * (∫ r, AT r * BT r ∂rep.ν_temp) + D * (∫ s, AC s * BC s ∂rep.ν_comp) := add_le_add hIT_le hIC_le
      _ ≤ D * (Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂) := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hCS_T hCS_C) hD_nn
      _ ≤ D * (Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂)) := mul_le_mul_of_nonneg_left h2cs hD_nn
      _ = D * ‖sphProj ρ m v0‖ * ‖sphProj ρ n w0‖ := by
            rw [← hv_norm_sq, ← hw_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring
  -- Extend from `bkCyclicSpan ρ u` to `bkCyclicSubspace ρ u` by continuity
  have hv_cl : v ∈ closure (bkCyclicSpan ρ u : Set V) := hv
  have hw_cl : w ∈ closure (bkCyclicSpan ρ u : Set V) := hw
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp hv_cl
  obtain ⟨wn, hwn_mem, hwn_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl
  have hlhs_t : Tendsto (fun k => ‖⟪ρ.operator g (sphProj ρ m (vn k)), sphProj ρ n (wn k)⟫_ℂ‖)
      atTop (𝓝 ‖⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ‖) :=
    (((((ρ.operator g).continuous.tendsto _).comp (((sphProj ρ m).continuous.tendsto _).comp hvn_lim)).inner
      (((sphProj ρ n).continuous.tendsto _).comp hwn_lim)).norm)
  have hrhs_t : Tendsto (fun k => D * ‖sphProj ρ m (vn k)‖ * ‖sphProj ρ n (wn k)‖)
      atTop (𝓝 (D * ‖sphProj ρ m v‖ * ‖sphProj ρ n w‖)) :=
    (tendsto_const_nhds.mul ((((sphProj ρ m).continuous.tendsto _).comp hvn_lim).norm)).mul
      ((((sphProj ρ n).continuous.tendsto _).comp hwn_lim).norm)
  exact (le_of_tendsto_of_tendsto hlhs_t hrhs_t (Filter.Eventually.of_forall fun k =>
    hspan_bound (vn k) (hvn_mem k) (wn k) (hwn_mem k))).trans_eq (by dsimp [D]; ring)

theorem bkSpherical_zorn_decomp {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) :
    ∃ S : Set V, (∀ u ∈ S, u ∈ bkKFixedSubspace ρ) ∧
      (∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        ∀ x ∈ bkCyclicSubspace ρ u₁, ∀ y ∈ bkCyclicSubspace ρ u₂, ⟪x, y⟫_ℂ = 0) ∧
      (⨆ u ∈ S, bkCyclicSubspace ρ u).topologicalClosure = bkSphericalSubspace ρ := by
  let ℱ : Set (Set V) := {S | (∀ u ∈ S, u ∈ bkKFixedSubspace ρ ∧ u ≠ 0) ∧
    ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      ∀ x ∈ bkCyclicSubspace ρ u₁, ∀ y ∈ bkCyclicSubspace ρ u₂, ⟪x, y⟫_ℂ = 0}
  have hchain : ∀ c ⊆ ℱ, IsChain (· ⊆ ·) c → ∃ ub ∈ ℱ, ∀ s ∈ c, s ⊆ ub := fun c hc hch => by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · rintro u ⟨s, hsc, hus⟩; exact (hc hsc).1 u hus
    · rintro u₁ ⟨s₁, hs₁, hu₁⟩ u₂ ⟨s₂, hs₂, hu₂⟩ hne x hx y hy
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 u₁ (h12 hu₁) u₂ hu₂ hne x hx y hy
      · exact (hc hs₁).2 u₁ hu₁ u₂ (h21 hu₂) hne x hx y hy
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset ℱ hchain
  refine ⟨S, fun u hu => (hS_mem.1 u hu).1, hS_mem.2, ?_⟩
  set W := (⨆ u ∈ S, bkCyclicSubspace ρ u).topologicalClosure
  have hWc : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
  have hW_le : W ≤ bkSphericalSubspace ρ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun u hu => ?_) (bkSphericalSubspace_isClosed ρ)
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (bkSphericalSubspace_isClosed ρ)
    rintro _ ⟨g, rfl⟩
    exact bkSphericalSubspace_invariant ρ g (mem_bkSphericalSubspace_of_kFixed ρ (hS_mem.1 u hu).1)
  have hW_inv (g : BKSpinGroup) {x : V} (hx : x ∈ W) : ρ.operator g x ∈ W := by
    have hsup : ∀ y ∈ ⨆ u ∈ S, bkCyclicSubspace ρ u, ρ.operator g y ∈ ⨆ u ∈ S, bkCyclicSubspace ρ u := by
      intro y hy
      have hy' : y ∈ ⨆ u : S, bkCyclicSubspace ρ u.1 := by
        simpa only [iSup_subtype'] using hy
      refine Submodule.iSup_induction (fun u : S => bkCyclicSubspace ρ u.1)
        (motive := fun y => ρ.operator g y ∈ ⨆ u ∈ S, bkCyclicSubspace ρ u) hy'
        (fun u y hy => ?_) (by simp) (fun _ _ h1 h2 => by simpa only [map_add] using add_mem h1 h2)
      exact Submodule.mem_iSup_of_mem u.1 (Submodule.mem_iSup_of_mem u.2
        (bkCyclicSubspace_invariant ρ u.1 g hy))
    have hsub := image_closure_subset_closure_image (f := ρ.operator g) (ρ.operator g).continuous
      (s := ((⨆ u ∈ S, bkCyclicSubspace ρ u : Submodule ℂ V) : Set V))
    refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩; exact hsup y hy
  have hWperp_inv (g : BKSpinGroup) {z : V} (hz : z ∈ Wᗮ) : ρ.operator g z ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal] at hz ⊢
    intro x hx
    rw [show ⟪x, ρ.operator g z⟫_ℂ = ⟪ρ.operator g⁻¹ x, z⟫_ℂ by simpa [inv_inv] using (bkUnitaryAction_inner_inv ρ g⁻¹ x z).symm]
    exact hz _ (hW_inv g⁻¹ hx)
  have hkFixed_le : bkKFixedSubspace ρ ≤ W := fun x hx => by
    have : CompleteSpace W := hWc.completeSpace_coe
    set w := (W.orthogonalProjectionOnto x : V)
    set z := x - w
    have hz_perp : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal (K := W) x
    have hz_k : z ∈ bkKFixedSubspace ρ := fun k => by
      have hw1 : ρ.operator k.val w ∈ W := hW_inv k.val (W.orthogonalProjectionOnto x).2
      have hz1 : ρ.operator k.val z ∈ Wᗮ := hWperp_inv k.val hz_perp
      have hdiff : ρ.operator k.val z - z = w - ρ.operator k.val w := by
        have hkx : ρ.operator k.val w + ρ.operator k.val z = x := by
          rw [← map_add]; simpa [z] using hx k
        have hxw : w + z = x := by simp [z]
        calc
          _ = (ρ.operator k.val w + ρ.operator k.val z) - (w + z) +
              (w - ρ.operator k.val w) := by abel
          _ = _ := by rw [hkx, hxw, sub_self, zero_add]
      have hmem1 : ρ.operator k.val z - z ∈ Wᗮ := sub_mem hz1 hz_perp
      have hmem2 : ρ.operator k.val z - z ∈ W := by rw [hdiff]; exact sub_mem (W.orthogonalProjectionOnto x).2 hw1
      exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hmem1 _ hmem2))
    by_cases hz0 : z = 0
    · rw [sub_eq_zero.mp hz0]; exact (W.orthogonalProjectionOnto x).2
    · exfalso
      have hcyc_perp : bkCyclicSubspace ρ z ≤ Wᗮ := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (Submodule.isClosed_orthogonal W)
        rintro _ ⟨g, rfl⟩; exact hWperp_inv g hz_perp
      have hS'_mem : S ∪ {z} ∈ ℱ := by
        refine ⟨fun u hu => hu.elim (hS_mem.1 u) fun h => h ▸ ⟨hz_k, hz0⟩, fun u₁ hu₁ u₂ hu₂ hne a ha b hb => ?_⟩
        rcases hu₁ with hu₁ | rfl <;> rcases hu₂ with hu₂ | rfl
        · exact hS_mem.2 u₁ hu₁ u₂ hu₂ hne a ha b hb
        · have hb' : b ∈ Wᗮ := hcyc_perp hb
          have ha' : a ∈ W := Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem u₁ (Submodule.mem_iSup_of_mem hu₁ ha))
          exact (Submodule.mem_orthogonal _ _).mp hb' a ha'
        · have ha' : a ∈ Wᗮ := hcyc_perp ha
          have hb' : b ∈ W := Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem u₂ (Submodule.mem_iSup_of_mem hu₂ hb))
          rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp ha' b hb', map_zero]
        · exact (hne rfl).elim
      have hz_in_S : z ∈ S := by
        exact hS_max hS'_mem Set.subset_union_left (Set.mem_union_right S rfl)
      have hz_in_W : z ∈ W := Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem z
        (Submodule.mem_iSup_of_mem hz_in_S (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨1, (ρ.map_one z).symm⟩))))
      exact hz0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hz_perp z hz_in_W))
  refine le_antisymm hW_le (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hWc)
  rintro _ ⟨g, x, hx, rfl⟩; exact hW_inv g (hkFixed_le hx)

theorem bkSpherical_ktype_mixing_bound {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (s₀ θ C₀ : ℝ)
    (hs₀ : 1 < s₀) (hs₀2 : s₀ < 2) (hC₀ : 0 ≤ C₀)
    (hexcl : ∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬ bkWeaklyContainsSpherical ρ s)
    (htemp : ∀ g : BKSpinGroup, bkHarishChandraXi g ≤ C₀ * bkMixingDecay θ g)
    (hcomp : ∀ s : ℝ, 1 ≤ s → s ≤ s₀ → ∀ g : BKSpinGroup,
      ‖bkSphericalCoefficient s g‖ ≤ C₀ * bkMixingDecay θ g)
    (m n : ℕ) {v w : V} (hv : v ∈ bkSphericalSubspace ρ) (hw : w ∈ bkSphericalSubspace ρ)
    (g : BKSpinGroup) :
    ‖⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ‖ ≤
      C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖sphProj ρ m v‖ * ‖sphProj ρ n w‖ *
        bkMixingDecay θ g := by
  obtain ⟨S, hSk, hSorth, hSdense⟩ := bkSpherical_zorn_decomp ρ
  have hcyc_bound (u : V) (hu : u ∈ S) {x y : V} (hx : x ∈ bkCyclicSubspace ρ u) (hy : y ∈ bkCyclicSubspace ρ u) :
      ‖⟪ρ.operator g (sphProj ρ m x), sphProj ρ n y⟫_ℂ‖ ≤
        C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) * ‖sphProj ρ m x‖ * ‖sphProj ρ n y‖ * bkMixingDecay θ g := by
    obtain ⟨rep, hrep⟩ := bk_spherical_spectral_rep_exists ρ u (hSk u hu) s₀ hs₀ hexcl
    exact bkCyclic_ktype_mixing_bound ρ s₀ θ C₀ hs₀ hs₀2 hC₀ htemp hcomp rep hrep m n hx hy g
  have hdec_nn : 0 ≤ bkMixingDecay θ g := by unfold bkMixingDecay bkFrobenius; positivity
  set D := C₀ * ((m : ℝ) + 1) * ((n : ℝ) + 1) * bkMixingDecay θ g
  have hD_nn : 0 ≤ D := by positivity
  -- Prove for finite sums in `U := ⨆ u ∈ S, bkCyclicSubspace ρ u`
  set U := ⨆ u ∈ S, bkCyclicSubspace ρ u
  have hU_bound : ∀ x ∈ U, ∀ y ∈ U,
      ‖⟪ρ.operator g (sphProj ρ m x), sphProj ρ n y⟫_ℂ‖ ≤ D * ‖sphProj ρ m x‖ * ‖sphProj ρ n y‖ := by
    intro x hx y hy
    have hfin (z : V) (hz : z ∈ U) : ∃ F : Finset S, ∃ c : S → V,
        (∀ u ∈ F, c u ∈ bkCyclicSubspace ρ u.1) ∧ z = ∑ u ∈ F, c u := by
      have hz' : z ∈ ⨆ u : S, bkCyclicSubspace ρ u.1 := by simpa [U, iSup_subtype'] using hz
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hz'
      exact ⟨f.support, f, fun u _ => hf u, rfl⟩
    obtain ⟨Fx, cx, hcx, rfl⟩ := hfin x hx
    obtain ⟨Fy, cy, hcy, rfl⟩ := hfin y hy
    classical
    let F := Fx ∪ Fy
    let cx' (u : S) : V := if u ∈ Fx then cx u else 0
    let cy' (u : S) : V := if u ∈ Fy then cy u else 0
    have hcx' (u : S) : cx' u ∈ bkCyclicSubspace ρ u.1 := by
      dsimp [cx']; split_ifs with h; exact hcx u h; exact zero_mem _
    have hcy' (u : S) : cy' u ∈ bkCyclicSubspace ρ u.1 := by
      dsimp [cy']; split_ifs with h; exact hcy u h; exact zero_mem _
    have hx_eq : (∑ u ∈ Fx, cx u) = ∑ u ∈ F, cx' u := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun u _ hu => by simp [cx', hu])]
      exact Finset.sum_congr rfl fun u hu => by simp [cx', hu]
    have hy_eq : (∑ u ∈ Fy, cy u) = ∑ u ∈ F, cy' u := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun u _ hu => by simp [cy', hu])]
      exact Finset.sum_congr rfl fun u hu => by simp [cy', hu]
    rw [hx_eq, hy_eq, map_sum, map_sum, map_sum]
    have hpm_mem (u : S) : sphProj ρ m (cx' u) ∈ bkCyclicSubspace ρ u.1 :=
      sphProj_mem_closed_kInvariant ρ (bkCyclicSubspace ρ u.1) (Submodule.isClosed_topologicalClosure _)
        (fun k _ hz => bkCyclicSubspace_invariant ρ u.1 k.val hz) m (hcx' u)
    have hpn_mem (u : S) : sphProj ρ n (cy' u) ∈ bkCyclicSubspace ρ u.1 :=
      sphProj_mem_closed_kInvariant ρ (bkCyclicSubspace ρ u.1) (Submodule.isClosed_topologicalClosure _)
        (fun k _ hz => bkCyclicSubspace_invariant ρ u.1 k.val hz) n (hcy' u)
    have hinner_eq : ⟪∑ u ∈ F, ρ.operator g (sphProj ρ m (cx' u)), ∑ u ∈ F, sphProj ρ n (cy' u)⟫_ℂ =
        ∑ u ∈ F, ⟪ρ.operator g (sphProj ρ m (cx' u)), sphProj ρ n (cy' u)⟫_ℂ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun u hu => ?_
      rw [inner_sum, Finset.sum_eq_single u]
      · intro v _ hvu
        exact hSorth u.1 u.2 v.1 v.2 (fun h => hvu (Subtype.ext h.symm)) _
          (bkCyclicSubspace_invariant ρ u.1 g (hpm_mem u)) _ (hpn_mem v)
      · intro hu'; exact (hu' hu).elim
    have hnorm_sq (k : ℕ) (cz : S → V) (hcz : ∀ u : S, cz u ∈ bkCyclicSubspace ρ u.1) :
        ‖∑ u ∈ F, sphProj ρ k (cz u)‖ ^ 2 = ∑ u ∈ F, ‖sphProj ρ k (cz u)‖ ^ 2 := by
      have hpk (u : S) : sphProj ρ k (cz u) ∈ bkCyclicSubspace ρ u.1 :=
        sphProj_mem_closed_kInvariant ρ (bkCyclicSubspace ρ u.1) (Submodule.isClosed_topologicalClosure _)
          (fun h _ hz => bkCyclicSubspace_invariant ρ u.1 h.val hz) k (hcz u)
      have h1 : ⟪∑ u ∈ F, sphProj ρ k (cz u), ∑ u ∈ F, sphProj ρ k (cz u)⟫_ℂ =
          ((∑ u ∈ F, ‖sphProj ρ k (cz u)‖ ^ 2 : ℝ) : ℂ) := by
        rw [sum_inner, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun u hu => ?_
        rw [inner_sum, Finset.sum_eq_single u]
        · simp [Complex.ofReal_pow]
        · intro v _ hvu; exact hSorth u.1 u.2 v.1 v.2 (fun h => hvu (Subtype.ext h.symm)) _ (hpk u) _ (hpk v)
        · intro hu'; exact (hu' hu).elim
      have h2 : ⟪∑ u ∈ F, sphProj ρ k (cz u), ∑ u ∈ F, sphProj ρ k (cz u)⟫_ℂ =
          ((‖∑ u ∈ F, sphProj ρ k (cz u)‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.ofReal_pow]
      exact Complex.ofReal_injective (h2.symm.trans h1)
    rw [hinner_eq]
    have htri : ‖∑ u ∈ F, ⟪ρ.operator g (sphProj ρ m (cx' u)), sphProj ρ n (cy' u)⟫_ℂ‖ ≤
        D * ∑ u ∈ F, ‖sphProj ρ m (cx' u)‖ * ‖sphProj ρ n (cy' u)‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
      exact (hcyc_bound u.1 u.2 (hcx' u) (hcy' u)).trans_eq (by dsimp [D]; ring)
    have hcs : (∑ u ∈ F, ‖sphProj ρ m (cx' u)‖ * ‖sphProj ρ n (cy' u)‖) ≤
        ‖∑ u ∈ F, sphProj ρ m (cx' u)‖ * ‖∑ u ∈ F, sphProj ρ n (cy' u)‖ := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq F (fun u => ‖sphProj ρ m (cx' u)‖) (fun u => ‖sphProj ρ n (cy' u)‖)
      rw [← hnorm_sq m cx' hcx', ← hnorm_sq n cy' hcy', ← mul_pow] at hsq
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact htri.trans ((mul_le_mul_of_nonneg_left hcs hD_nn).trans_eq (by ring))
  -- Extend from `U` to `U.topologicalClosure = bkSphericalSubspace ρ` by continuity
  have hv_cl : v ∈ closure (U : Set V) := by rwa [← hSdense] at hv
  have hw_cl : w ∈ closure (U : Set V) := by rwa [← hSdense] at hw
  obtain ⟨vn, hvn_mem, hvn_lim⟩ := mem_closure_iff_seq_limit.mp hv_cl
  obtain ⟨wn, hwn_mem, hwn_lim⟩ := mem_closure_iff_seq_limit.mp hw_cl
  have hlhs_t : Tendsto (fun k => ‖⟪ρ.operator g (sphProj ρ m (vn k)), sphProj ρ n (wn k)⟫_ℂ‖)
      atTop (𝓝 ‖⟪ρ.operator g (sphProj ρ m v), sphProj ρ n w⟫_ℂ‖) :=
    (((((ρ.operator g).continuous.tendsto _).comp (((sphProj ρ m).continuous.tendsto _).comp hvn_lim)).inner
      (((sphProj ρ n).continuous.tendsto _).comp hwn_lim)).norm)
  have hrhs_t : Tendsto (fun k => D * ‖sphProj ρ m (vn k)‖ * ‖sphProj ρ n (wn k)‖)
      atTop (𝓝 (D * ‖sphProj ρ m v‖ * ‖sphProj ρ n w‖)) :=
    (tendsto_const_nhds.mul ((((sphProj ρ m).continuous.tendsto _).comp hvn_lim).norm)).mul
      ((((sphProj ρ n).continuous.tendsto _).comp hwn_lim).norm)
  exact (le_of_tendsto_of_tendsto hlhs_t hrhs_t (Filter.Eventually.of_forall fun k =>
    hU_bound (vn k) (hvn_mem k) (wn k) (hwn_mem k))).trans_eq (by dsimp [D]; ring)

end CyclicTransferAndZorn

/-! ## Section 6: Final Spherical-Subspace Smooth Mixing Bound -/

/-- **Spherical-subspace mixing bound**: lifts Bochner–Godement spectral exclusion on `[s₀, 2]`
from `bkKFixedSubspace ρ` (`V^K`) to all smooth vectors in `bkSphericalSubspace ρ`. -/
public theorem bk_spherical_subspace_mixing_bound (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬ bkWeaklyContainsSpherical ρ s) →
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkSphericalSubspace ρ → w ∈ bkSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀ + slack) g := by
  obtain ⟨C₁, hC₁, htemp⟩ := bkHarishChandraXi_le_mixingDecay (s₀ + slack) (by linarith) hθ.le
  obtain ⟨C₂, hC₂, hcomp⟩ := bkSphericalCoefficient_uniform_bound s₀ (s₀ + slack) hs (by linarith) hθ
  set C₀ := max C₁ C₂
  have hC₀ : 0 < C₀ := lt_max_of_lt_left hC₁
  refine ⟨2 * C₀, by positivity, fun ρ hexcl v w g hv hw hvs hws => ?_⟩
  have hdec_nn : 0 ≤ bkMixingDecay (s₀ + slack) g := by unfold bkMixingDecay bkFrobenius; positivity
  exact bk_ktype_sum_mixing_bound ρ C₀ (s₀ + slack) hC₀.le v w
    (fun m => sphProj ρ m v) (fun n => sphProj ρ n w)
    (sphProj_pairwise_orth ρ v) (sphProj_pairwise_orth ρ w)
    (sphProj_casimir_eq ρ hvs) (sphProj_casimir_eq ρ hws)
    (sphProj_hasSum ρ v) (sphProj_hasSum ρ w) g fun m n =>
      bkSpherical_ktype_mixing_bound ρ s₀ (s₀ + slack) C₀ hs (by linarith) hC₀.le hexcl
        (fun x => (htemp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold bkMixingDecay bkFrobenius; positivity)))
        (fun s hs1 hss₀ x => (hcomp s hs1 hss₀ x).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold bkMixingDecay bkFrobenius; positivity)))
        m n hv hw g

end Kontorovich.ApollonianLocalGlobal
