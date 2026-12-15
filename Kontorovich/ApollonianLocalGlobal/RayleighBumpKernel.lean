module

public import Kontorovich.ApollonianLocalGlobal.RayleighBumpRadial
public import Kontorovich.ApollonianLocalGlobal.RayleighCompact
public import Kontorovich.ApollonianLocalGlobal.RayleighSphericalAverage
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
import Kontorovich.ApollonianLocalGlobal.GapGroundEnergy
public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Kontorovich.ApollonianLocalGlobal.RayleighScalarLift
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
public import Kontorovich.ApollonianLocalGlobal.SpinHyperbolic
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
public import Kontorovich.Vendored.DZ.MeasureTheory.Sphere.HeightDistribution
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Cartan
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spherical-kernel positivity, eigenfunction identity, Harish-Chandra / Gelfand
spherical multiplicativity, and strict negativity of the bump-Laplacian test kernel
`Φ = ψ^* * (Δψ - (s(2-s) + ε) ψ)` against `bkSphericalCoefficient s` for `1 < s`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical ContDiff ENNReal Matrix Topology
open Filter MeasureTheory Set
open Kontorovich.Vendored.DZ.ComplexFractionalInverse.RawSphereProjection

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val
    (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

/-! ### Section 1: Normalized sphere measure and `SU(2)` adjoint action on `S²` -/

theorem sphere_measurable_eq :
    (inferInstance : MeasurableSpace BisectorSphere) = Subtype.instMeasurableSpace := by
  have h1 : (inferInstance : MeasurableSpace BisectorSphere) = borel BisectorSphere := rfl
  have h2 : (Subtype.instMeasurableSpace : MeasurableSpace rawSphere) = borel rawSphere :=
    @BorelSpace.measurable_eq rawSphere _ Subtype.instMeasurableSpace (Subtype.borelSpace _)
  exact h1.trans h2.symm

def castMeasure {α : Type*} {m1 m2 : MeasurableSpace α} (hm : m1 = m2)
    (μ : @Measure α m1) : @Measure α m2 :=
  Eq.rec (motive := fun m _ => @Measure α m) μ hm

private theorem prob_of_measurableSpace_eq {α : Type*} {m1 m2 : MeasurableSpace α} (hm : m1 = m2)
    (μ : @Measure α m1) (h : @IsProbabilityMeasure α m1 μ) :
    @IsProbabilityMeasure α m2 (castMeasure hm μ) := by
  subst hm; exact h

private theorem measurePreserving_of_measurableSpace_eq {α : Type*} {m1 m2 : MeasurableSpace α}
    (hm : m1 = m2) {μ : @Measure α m1} {φ : α → α}
    (h : @MeasurePreserving α α m1 m1 φ μ μ) :
    @MeasurePreserving α α m2 m2 φ (castMeasure hm μ) (castMeasure hm μ) := by
  subst hm; exact h

private theorem map_of_measurableSpace_eq {α β : Type*} {m1 m2 : MeasurableSpace α}
    [mβ : MeasurableSpace β] (hm : m1 = m2) (μ : @Measure α m1) (φ : α → β) :
    @Measure.map α β m2 mβ φ (castMeasure hm μ) = @Measure.map α β m1 mβ φ μ := by
  subst hm; rfl

private theorem measurePreserving_smul_aux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → α} (c : ℝ≥0∞) (h : MeasurePreserving φ μ μ) :
    MeasurePreserving φ (c • μ) (c • μ) :=
  ⟨h.measurable, by rw [Measure.map_smul, h.map_eq]; exact h.measurable.aemeasurable⟩

/-- Normalized rotation-invariant probability measure on `BisectorSphere` with the
repository's `borel` measurable structure. -/
def bkSphereArea : Measure BisectorSphere :=
  castMeasure sphere_measurable_eq.symm rawSphereArea

instance bkSphereArea_prob : IsProbabilityMeasure bkSphereArea :=
  prob_of_measurableSpace_eq sphere_measurable_eq.symm rawSphereArea
    rawSphereArea_isProbabilityMeasure

private theorem bkSphereArea_rotation_preserving (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) :
    MeasurePreserving (rotation R) bkSphereArea bkSphereArea := by
  have hraw : @MeasurePreserving rawSphere rawSphere Subtype.instMeasurableSpace
      Subtype.instMeasurableSpace (rotation R) rawSphereArea rawSphereArea :=
    @measurePreserving_smul_aux rawSphere Subtype.instMeasurableSpace _ _ _ (rotation_preserving R)
  exact measurePreserving_of_measurableSpace_eq sphere_measurable_eq.symm hraw

private theorem bkSphereArea_rotation_integral (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient)
    {f : BisectorSphere → ℝ} (hf : Continuous f) :
    ∫ v : BisectorSphere, f (rotation R v) ∂bkSphereArea =
      ∫ v : BisectorSphere, f v ∂bkSphereArea := by
  have hmp := bkSphereArea_rotation_preserving R
  have hmap : Measure.map (rotation R) bkSphereArea = bkSphereArea := hmp.map_eq
  have hfm : AEStronglyMeasurable f (Measure.map (rotation R) bkSphereArea) := by
    rw [hmap]; exact hf.aestronglyMeasurable
  have hint := integral_map hmp.measurable.aemeasurable hfm
  rw [hmap] at hint
  exact hint.symm

private theorem bkSphereArea_coord_proj :
    Measure.map (fun v : BisectorSphere => (1 - v.val 0) / 2) bkSphereArea =
      (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) := by
  rw [bkSphereArea, map_of_measurableSpace_eq sphere_measurable_eq.symm rawSphereArea]
  exact normalized_coordinate_projection

private def pauliVec (v : rawAmbient) : BisectorMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) + Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) - Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

private theorem pauliVec_spinLine (v : BisectorSphere) :
    spinLine v = ((1 / 2 : ℝ) : ℂ) • (1 + pauliVec v.val) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinLine, pauliVec] <;> ring

private theorem pauliVec_trace_sq (v : rawAmbient) :
    (pauliVec v * pauliVec v).trace.re = 2 * ‖v‖ ^ 2 := by
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hn]
  simp [pauliVec, Matrix.trace, Fin.sum_univ_two]
  ring

private theorem pauliVec_hermitian (v : rawAmbient) : (pauliVec v)ᴴ = pauliVec v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliVec, Matrix.conjTranspose_apply]; ring

private theorem pauliVec_trace_zero (v : rawAmbient) : (pauliVec v).trace = 0 := by
  simp [pauliVec, Matrix.trace, Fin.sum_univ_two]

private theorem pauliVec_of_hermitian_traceless {M : BisectorMatrix}
    (hH : Mᴴ = M) (hT : M.trace = 0) :
    M = pauliVec (WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]) := by
  have h00_im : (M 0 0).im = 0 := by
    have h := congrArg (fun A : BisectorMatrix => (A 0 0).im) hH
    simp [Matrix.conjTranspose_apply] at h
    linarith
  have h00 : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
  have h11 : M 1 1 = -(M 0 0) := by
    simp [Matrix.trace, Fin.sum_univ_two] at hT
    exact eq_neg_of_add_eq_zero_right hT
  have h10 : M 1 0 = star (M 0 1) := (congrArg (fun A : BisectorMatrix => A 1 0) hH).symm
  ext i j
  fin_cases i <;> fin_cases j
  · change M 0 0 = ((M 0 0).re : ℂ)
    exact h00
  · change M 0 1 = ((M 0 1).re : ℂ) + Complex.I * ((M 0 1).im : ℂ)
    apply Complex.ext <;> simp
  · change M 1 0 = ((M 0 1).re : ℂ) - Complex.I * ((M 0 1).im : ℂ)
    rw [h10]; apply Complex.ext <;> simp
  · change M 1 1 = -((M 0 0).re : ℂ)
    rw [h11]
    exact congrArg Neg.neg h00

private def su2AdVec (k : bkRayleighCompactSubgroup) (v : rawAmbient) : rawAmbient :=
  let M : BisectorMatrix := (k.val : BisectorMatrix) * pauliVec v * (k.val : BisectorMatrix)ᴴ
  WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]

private theorem su2Ad_pauliVec (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    (k.val : BisectorMatrix) * pauliVec v * (k.val : BisectorMatrix)ᴴ =
      pauliVec (su2AdVec k v) := by
  let K : BisectorMatrix := k.val
  let M : BisectorMatrix := K * pauliVec v * Kᴴ
  have hH : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliVec_hermitian, Matrix.mul_assoc]
  have hT : M.trace = 0 := by
    calc M.trace = (pauliVec v * (Kᴴ * K)).trace := by
          rw [show M = K * (pauliVec v * Kᴴ) by simp [M, Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp [Matrix.mul_assoc]
      _ = (pauliVec v).trace := by rw [k.property, mul_one]
      _ = 0 := pauliVec_trace_zero v
  exact pauliVec_of_hermitian_traceless hH hT

private theorem su2AdVec_norm (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    ‖su2AdVec k v‖ = ‖v‖ := by
  let K : BisectorMatrix := k.val
  have hK1 : Kᴴ * K = 1 := k.property
  have hK2 : K * Kᴴ = 1 := bk_rayleigh_compact_mul_adjoint k
  have hsq : 2 * ‖su2AdVec k v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    rw [← pauliVec_trace_sq, ← pauliVec_trace_sq, ← su2Ad_pauliVec]
    have hmul : (K * pauliVec v * Kᴴ) * (K * pauliVec v * Kᴴ) =
        K * (pauliVec v * pauliVec v) * Kᴴ := by
      calc (K * pauliVec v * Kᴴ) * (K * pauliVec v * Kᴴ)
          = K * pauliVec v * (Kᴴ * K) * pauliVec v * Kᴴ := by simp only [Matrix.mul_assoc]
        _ = K * (pauliVec v * pauliVec v) * Kᴴ := by rw [hK1, mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, show K * (pauliVec v * pauliVec v) * Kᴴ = K * ((pauliVec v * pauliVec v) * Kᴴ) by
        simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, hK1, mul_one]
  nlinarith [norm_nonneg (su2AdVec k v), norm_nonneg v]

private theorem pauliVec_injective : Function.Injective pauliVec := by
  intro v w h
  have h00 := congrArg (fun M : BisectorMatrix => (M 0 0).re) h
  have h01r := congrArg (fun M : BisectorMatrix => (M 0 1).re) h
  have h01i := congrArg (fun M : BisectorMatrix => (M 0 1).im) h
  ext i
  fin_cases i
  · simpa [pauliVec] using h01r
  · simpa [pauliVec] using h01i
  · simpa [pauliVec] using h00

private theorem su2AdVec_mul (a b : bkRayleighCompactSubgroup) (v : rawAmbient) :
    su2AdVec (a * b) v = su2AdVec a (su2AdVec b v) := by
  apply pauliVec_injective
  rw [← su2Ad_pauliVec, ← su2Ad_pauliVec, ← su2Ad_pauliVec]
  simp only [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

private theorem su2AdVec_one (v : rawAmbient) : su2AdVec 1 v = v := by
  apply pauliVec_injective
  rw [← su2Ad_pauliVec]
  simp

private def su2AdIso (k : bkRayleighCompactSubgroup) : rawAmbient ≃ₗᵢ[ℝ] rawAmbient where
  toFun := su2AdVec k
  invFun := su2AdVec k⁻¹
  left_inv v := by rw [← su2AdVec_mul, inv_mul_cancel, su2AdVec_one]
  right_inv v := by rw [← su2AdVec_mul, mul_inv_cancel, su2AdVec_one]
  map_add' v w := by
    apply pauliVec_injective
    have hpa (x y : rawAmbient) : pauliVec (x + y) = pauliVec x + pauliVec y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliVec] <;> ring
    rw [hpa, ← su2Ad_pauliVec, ← su2Ad_pauliVec, ← su2Ad_pauliVec, hpa,
      Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    apply pauliVec_injective
    have hps (r : ℝ) (x : rawAmbient) : pauliVec (r • x) = (r : ℂ) • pauliVec x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliVec] <;> ring
    rw [RingHom.id_apply, hps, ← su2Ad_pauliVec, ← su2Ad_pauliVec, hps,
      Matrix.mul_smul, Matrix.smul_mul]
  norm_map' := su2AdVec_norm k

@[no_expose] def su2SphereAct (k : bkRayleighCompactSubgroup) (v : BisectorSphere) : BisectorSphere :=
  rotation (su2AdIso k) v

theorem su2SphereAct_spinLine (k : bkRayleighCompactSubgroup) (v : BisectorSphere) :
    bisectorHyperbolicAction k.val (spinLine v) = spinLine (su2SphereAct k v) := by
  rw [pauliVec_spinLine, pauliVec_spinLine]
  change (k.val : BisectorMatrix) * (((1 / 2 : ℝ) : ℂ) • (1 + pauliVec v.val)) *
    (k.val : BisectorMatrix)ᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    bk_rayleigh_compact_mul_adjoint k, su2Ad_pauliVec]
  rfl

private theorem su2SphereAct_mul (a b : bkRayleighCompactSubgroup) (v : BisectorSphere) :
    su2SphereAct (a * b) v = su2SphereAct a (su2SphereAct b v) :=
  Subtype.ext (su2AdVec_mul a b v.val)

private theorem su2SphereAct_one (v : BisectorSphere) : su2SphereAct 1 v = v :=
  Subtype.ext (su2AdVec_one v.val)

private theorem spinLine_injective : Function.Injective spinLine := by
  intro v w h
  apply Subtype.ext
  apply pauliVec_injective
  have h' : ((1 / 2 : ℝ) : ℂ) • (1 + pauliVec v.val) =
      ((1 / 2 : ℝ) : ℂ) • (1 + pauliVec w.val) := by
    rwa [← pauliVec_spinLine, ← pauliVec_spinLine]
  have h2 : (1 : BisectorMatrix) + pauliVec v.val = 1 + pauliVec w.val :=
    smul_right_injective BisectorMatrix (by norm_num : ((1 / 2 : ℝ) : ℂ) ≠ 0) h'
  exact add_left_cancel h2

private theorem su2SphereAct_continuous :
    Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => su2SphereAct p.1 p.2) := by
  have hpa : Continuous (fun v : BisectorSphere => pauliVec v.val) := by
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [pauliVec] <;> fun_prop
  have hK : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      (p.1.val : BisectorMatrix)) := by
    have h1 : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp h1
  have hKadj : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      (p.1.val : BisectorMatrix)ᴴ) :=
    continuous_matrix fun i j => continuous_star.comp ((continuous_apply_apply j i).comp hK)
  have hM : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      (p.1.val : BisectorMatrix) * pauliVec p.2.val * (p.1.val : BisectorMatrix)ᴴ) :=
    (hK.mul (hpa.comp continuous_snd)).mul hKadj
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous (fun q : bkRayleighCompactSubgroup × BisectorSphere =>
      (![((q.1.val : BisectorMatrix) * pauliVec q.2.val * (q.1.val : BisectorMatrix)ᴴ) 0 1 |>.re,
         ((q.1.val : BisectorMatrix) * pauliVec q.2.val * (q.1.val : BisectorMatrix)ᴴ) 0 1 |>.im,
         ((q.1.val : BisectorMatrix) * pauliVec q.2.val * (q.1.val : BisectorMatrix)ᴴ) 0 0 |>.re] :
        Fin 3 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp ((continuous_apply_apply 0 1).comp hM)
    · exact Complex.continuous_im.comp ((continuous_apply_apply 0 1).comp hM)
    · exact Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp hM)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hc

private def bkNorthPole : BisectorSphere :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : rawAmbient)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : rawAmbient)]⟩

private theorem eulerSection_mem_compact (x : BisectorSphere) :
    ∃ k : bkRayleighCompactSubgroup, (k.val : BisectorMatrix) = bisectorEulerSection x := by
  have hu := bisectorEulerSection_unitary x
  have hdet : (bisectorEulerSection x).det = 1 := by
    let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
    let t := Real.arccos (v 2) / 2
    let p := Complex.exp (↑((Complex.arg ⟨v 0, v 1⟩) / 2) * Complex.I)
    let a := p * (Real.cos t : ℂ)
    let b := star p * (Real.sin t : ℂ)
    change (!![a, -star b; b, star a] : BisectorMatrix).det = 1
    have h := congrArg (fun M : BisectorMatrix => M 0 0) hu.1
    change ((!![a, -star b; b, star a] : BisectorMatrix) *
      (!![a, -star b; b, star a] : BisectorMatrix)ᴴ) 0 0 = 1 at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, star_neg, star_star] at h
    rw [Matrix.det_fin_two_of]
    linear_combination h
  exact ⟨⟨Matrix.SpecialLinearGroup.mk (bisectorEulerSection x) hdet, hu.2⟩, rfl⟩

private theorem su2SphereAct_transitive (w₁ w₂ : BisectorSphere) :
    ∃ k : bkRayleighCompactSubgroup, su2SphereAct k w₁ = w₂ := by
  have hnp : spinLine bkNorthPole = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkNorthPole]
  have heq (x : BisectorSphere) : ∃ k : bkRayleighCompactSubgroup, su2SphereAct k bkNorthPole = x := by
    obtain ⟨k, hk⟩ := eulerSection_mem_compact x
    refine ⟨k, spinLine_injective ?_⟩
    rw [← su2SphereAct_spinLine, hnp]
    change (k.val : BisectorMatrix) * !![1, 0; 0, 0] * (k.val : BisectorMatrix)ᴴ = spinLine x
    rw [hk, bisectorEulerSection_projector]
  obtain ⟨k₁, hk₁⟩ := heq w₁
  obtain ⟨k₂, hk₂⟩ := heq w₂
  refine ⟨k₂ * k₁⁻¹, ?_⟩
  rw [← hk₁, ← su2SphereAct_mul, inv_mul_cancel_right, hk₂]

/-! ### Section 2: Poisson integral representation of `bkSphericalCoefficient s` -/

private theorem spinLine_det (v : BisectorSphere) : (spinLine v).det = 0 := by
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
    have hn : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have h := EuclideanSpace.real_norm_sq_eq v.val
    rw [hn, one_pow, Fin.sum_univ_three] at h
    linarith
  have hC : ((v.val 0 : ℂ) ^ 2 + (v.val 1 : ℂ) ^ 2 + (v.val 2 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hv
  rw [pauliVec_spinLine, Matrix.det_fin_two]
  simp [pauliVec]
  linear_combination -hC / 4 + (v.val 1 : ℂ) ^ 2 / 4 * Complex.I_sq

theorem orbitalPair_eq_trace_inv (g : BKSpinGroup) (v : BisectorSphere) :
    orbitalPair (spinFoot g) (spinLine v) =
      (((g⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine v *
        ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ).trace.re := by
  let A : BisectorMatrix := (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ
  have hfoot : h3Chart (spinFoot g) = A := by
    have ho : ((0, 1) : BKH3Coordinates) ∈ bkH3 := show (0 : ℝ) < 1 from zero_lt_one
    have hbase : h3Chart (0, 1) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
    change h3Chart (bkH3Act g (0, 1)) = _
    rw [h3Chart_action g ho, hbase, bisectorHyperbolicAction, mul_one]
  have hdetA : A.det = 1 := by
    simp [A, Matrix.det_mul, Matrix.det_conjTranspose, g.det_coe]
  have hdetB : (spinLine v).det = 0 := spinLine_det v
  have hAinv : ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) =
      !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    let Adj : BisectorMatrix := !![A 1 1, -A 0 1; -A 1 0, A 0 0]
    have hmul : A * Adj = 1 := by
      have hd := hdetA
      rw [Matrix.det_fin_two] at hd
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Adj, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hd
      · ring
      · ring
      · linear_combination hd
    have hinvA : ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ *
        ((g⁻¹ : BKSpinGroup) : BisectorMatrix) * A = 1 := by
      calc ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) *
            ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ)
          = ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ *
              ((((g⁻¹ : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix)) *
                (g : BisectorMatrix)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * (g : BisectorMatrix)ᴴ := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, one_mul]
        _ = 1 := by
            rw [← Matrix.conjTranspose_mul, ← Matrix.SpecialLinearGroup.coe_mul,
              mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.conjTranspose_one]
    calc ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix)
        = ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) *
            (A * Adj) := by rw [hmul, mul_one]
      _ = (((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) * A) *
            Adj := by simp only [Matrix.mul_assoc]
      _ = Adj := by rw [hinvA, one_mul]
  have htr : (((g⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine v *
      ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ).trace =
      (((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) *
        spinLine v).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [orbitalPair, hfoot, hdetA, hdetB, htr, hAinv]
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetA
  have hdb : spinLine v 0 0 * spinLine v 1 1 - spinLine v 0 1 * spinLine v 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdetB
  congr 1
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination hd + hdb

private theorem psKernel_continuous_sphere (s : ℝ) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    Continuous (fun v : BisectorSphere => psKernel s z v.val) := by
  have hdom : ∀ v : BisectorSphere, (z, v.val) ∈ psKernelDomain := fun v => ⟨hz, ps_q_pos v hz⟩
  exact (ps_kernel_smooth s).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) hdom

private theorem psPoissonIntegral_biinvariant (s : ℝ) (k l : bkRayleighCompactSubgroup)
    (g : BKSpinGroup) :
    psPoissonIntegral s bkSphereArea (spinFoot (k.val * g * l.val)) =
      psPoissonIntegral s bkSphereArea (spinFoot g) := by
  have hright : spinFoot (k.val * g * l.val) = spinFoot (k.val * g) := by
    rw [spinFoot_mul, (bk_rayleigh_compact_iff_foot_one l.val).mp l.property]
    rfl
  rw [hright, psPoissonIntegral, psPoissonIntegral]
  have hpt (v : BisectorSphere) :
      psKernel s (spinFoot (k.val * g)) v.val =
        psKernel s (spinFoot g) (su2SphereAct k⁻¹ v).val := by
    rw [← orbitalPair_ratio _ (spinFoot_mem _), ← orbitalPair_ratio _ (spinFoot_mem _)]
    congr 2
    rw [orbitalPair_eq_trace_inv, orbitalPair_eq_trace_inv, ← su2SphereAct_spinLine]
    simp only [mul_inv_rev, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.conjTranspose_mul, bisectorHyperbolicAction, Matrix.mul_assoc]
  simp_rw [hpt]
  exact bkSphereArea_rotation_integral (su2AdIso k⁻¹) (psKernel_continuous_sphere s (spinFoot_mem g))

private def swap02Iso : rawAmbient ≃ₗᵢ[ℝ] rawAmbient where
  toFun v := WithLp.toLp 2 ![v 2, v 1, v 0]
  invFun v := WithLp.toLp 2 ![v 2, v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl
  norm_map' v := by
    change ‖(WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient)‖ = ‖v‖
    have hsq : ‖(WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient)‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change v 2 ^ 2 + v 1 ^ 2 + v 0 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![v 2, v 1, v 0] : rawAmbient), norm_nonneg v]

private theorem interval_rpow_linear_integral (s t : ℝ) (hs : s ≠ 1) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..1, (u * Real.exp t + (1 - u) * Real.exp (-t)) ^ (-s)) =
      if t = 0 then 1 else Real.sinh ((s - 1) * t) / ((s - 1) * Real.sinh t) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [ite_true, Real.exp_zero, neg_zero, mul_one, add_sub_cancel, Real.one_rpow,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  · simp only [ht0, ite_false]
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set a := Real.exp t - Real.exp (-t)
    have ha_pos : 0 < a := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have h1s : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
    let L (u : ℝ) : ℝ := u * Real.exp t + (1 - u) * Real.exp (-t)
    have hLpos : ∀ u ∈ uIcc (0 : ℝ) 1, 0 < L u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1 : 0 ≤ u * Real.exp t := mul_nonneg hu.1 (Real.exp_pos _).le
      have h2 : 0 ≤ (1 - u) * Real.exp (-t) := mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos _).le
      have h3 : 0 < Real.exp (-t) := Real.exp_pos _
      have h4 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      dsimp [L]
      nlinarith
    let F (u : ℝ) : ℝ := L u ^ (1 - s) / ((1 - s) * a)
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (L u ^ (-s)) u := by
      intro u hu
      have hLd : HasDerivAt L a u := by
        have h1 : HasDerivAt (fun x : ℝ => x * Real.exp t) (1 * Real.exp t) u :=
          (hasDerivAt_id u).mul_const (Real.exp t)
        have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.exp (-t)) ((0 - 1) * Real.exp (-t)) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const (Real.exp (-t))
        exact (h1.add h2).congr_deriv (by dsimp [a]; ring)
      have hp := (hLd.rpow_const (p := 1 - s) (Or.inl (hLpos u hu).ne')).div_const ((1 - s) * a)
      refine hp.congr_deriv ?_
      have hexp : (1 - s) - 1 = -s := by ring
      rw [hexp]
      field_simp [h1s, ha_pos.ne']
    have hint : IntervalIntegrable (fun u => L u ^ (-s)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.rpow_const ?_ (fun u hu => Or.inl (hLpos u (by
        rwa [Set.uIcc_of_le zero_le_one])).ne')
      exact ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hL1 : L 1 = Real.exp t := by simp [L]
    have hL0 : L 0 = Real.exp (-t) := by simp [L]
    dsimp [F]
    rw [hL1, hL0, ← Real.exp_mul, ← Real.exp_mul, ← sub_div, Real.sinh_eq, Real.sinh_eq]
    have hmul1 : t * (1 - s) = -((s - 1) * t) := by ring
    have hmul2 : -t * (1 - s) = (s - 1) * t := by ring
    rw [hmul1, hmul2]
    have hsh : Real.exp t - Real.exp (-t) ≠ 0 := ha_pos.ne'
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    dsimp [a]
    field_simp [h1s, hs1, hsh]
    ring

private theorem psPoissonIntegral_diag (s t : ℝ) (hs : s ≠ 1) (ht : 0 ≤ t) :
    psPoissonIntegral s bkSphereArea (0, Real.exp t) =
      if t = 0 then 1 else Real.sinh ((s - 1) * t) / ((s - 1) * Real.sinh t) := by
  have hz : ((0, Real.exp t) : BKH3Coordinates) ∈ bkH3 := Real.exp_pos t
  let g : ℝ → ℝ := fun u => (u * Real.exp t + (1 - u) * Real.exp (-t)) ^ (-s)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.rpow_const ?_ fun u hu => Or.inl ?_
    · exact ((continuous_id.mul continuous_const).add
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
    · have h1 : 0 < Real.exp (-t) := Real.exp_pos _
      have h2 : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      nlinarith [hu.1, hu.2]
  have hker (v : BisectorSphere) :
      psKernel s (0, Real.exp t) v.val = g ((1 - v.val 2) / 2) := by
    rw [ps_kernel_rpow s v hz]
    have hq : psQ (0, Real.exp t) v.val / Real.exp t =
        ((1 - v.val 2) / 2) * Real.exp t + (1 - (1 - v.val 2) / 2) * Real.exp (-t) := by
      simp [psQ, psCoord]
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos t).ne']
      ring
    have hpos : 0 < psQ (0, Real.exp t) v.val / Real.exp t :=
      div_pos (ps_q_pos v hz) (Real.exp_pos t)
    rw [← inv_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, hq]
  have hstep1 : psPoissonIntegral s bkSphereArea (0, Real.exp t) =
      ∫ v : BisectorSphere, g ((1 - v.val 0) / 2) ∂bkSphereArea := by
    rw [psPoissonIntegral, ← bkSphereArea_rotation_integral swap02Iso
      (psKernel_continuous_sphere s hz)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [hker]
    rfl
  rw [hstep1]
  have hproj : Measurable (fun v : BisectorSphere => (1 - v.val 0) / 2) :=
    (show Continuous (fun v : BisectorSphere => (1 - v.val 0) / 2) by fun_prop).measurable
  have hgm : AEStronglyMeasurable g
      (Measure.map (fun v : BisectorSphere => (1 - v.val 0) / 2) bkSphereArea) := by
    rw [bkSphereArea_coord_proj]
    exact hg_cont.aestronglyMeasurable measurableSet_Icc
  have hmap := integral_map hproj.aemeasurable hgm
  rw [bkSphereArea_coord_proj] at hmap
  rw [← hmap, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact interval_rpow_linear_integral s t hs ht

private def bkDiag (t : ℝ) : BKSpinGroup := by
  refine Matrix.SpecialLinearGroup.mk (bisectorCartanDiagonal t) ?_
  rw [bisectorCartanDiagonal, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]

private theorem bkDiag_foot (t : ℝ) : spinFoot (bkDiag t) = (0, Real.exp t) := by
  change bkH3Act (bkDiag t) (0, 1) = (0, Real.exp t)
  simp [bkH3Act, bkDiag, bisectorCartanDiagonal, Complex.norm_exp]
  rw [sq, ← Real.exp_add, ← Real.exp_neg]
  congr 1
  ring

private theorem bkSphericalCoefficient_diag (s t : ℝ) (ht : 0 ≤ t) :
    bkSphericalCoefficient s (bkDiag t) =
      if t = 0 then 1 else ((Real.sinh ((s - 1) * t) / ((s - 1) * Real.sinh t) : ℝ) : ℂ) := by
  have hf : bkFrobenius (bkDiag t) ^ 2 / 2 = Real.cosh t := by
    have hnn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖(bkDiag t : BisectorMatrix) i j‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [bkFrobenius, Real.sq_sqrt hnn]
    simp [Fin.sum_univ_two, bkDiag, bisectorCartanDiagonal, Complex.norm_exp]
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, add_halves,
      show -t / 2 + -t / 2 = -t by ring, Real.cosh_eq]
  have hlog : Real.log (Real.cosh t + Real.sqrt (Real.cosh t ^ 2 - 1)) = t := by
    have hsh : Real.cosh t ^ 2 - 1 = Real.sinh t ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hsh_nn : 0 ≤ Real.sinh t := by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    rw [hsh, Real.sqrt_sq hsh_nn, Real.cosh_add_sinh, Real.log_exp]
  unfold bkSphericalCoefficient
  dsimp only
  rw [hf, hlog]

private theorem bk_cartan_factor (g : BKSpinGroup) :
    ∃ (k₁ k₂ : bkRayleighCompactSubgroup) (t : ℝ), 0 ≤ t ∧
      g = k₁.val * bkDiag t * k₂.val := by
  obtain ⟨d, ⟨hd, hanti, hprod, U, V, hg⟩, _⟩ :=
    Matrix.SpecialLinearGroup.existsUnique_pos_antitone_and_eq_specialUnitary_mul_diagonal_mul_specialUnitary g
  rw [Fin.prod_univ_two] at hprod
  have hd0 : 1 ≤ d 0 := by
    have h := mul_le_mul_of_nonneg_left (hanti (show (0 : Fin 2) ≤ 1 by decide)) (hd 0).le
    exact (sq_le_sq₀ zero_le_one (hd 0).le).mp (by nlinarith)
  let t := 2 * Real.log (d 0)
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg hd0)
  have ht0 : Real.exp (t / 2) = d 0 := by
    rw [show t / 2 = Real.log (d 0) by dsimp [t]; ring, Real.exp_log (hd 0)]
  have ht1 : Real.exp (-t / 2) = d 1 := by
    rw [show -t / 2 = -Real.log (d 0) by dsimp [t]; ring, Real.exp_neg, Real.exp_log (hd 0),
      ← one_div, div_eq_iff (hd 0).ne', mul_comm, hprod]
  let k₁ : bkRayleighCompactSubgroup := ⟨⟨U.val, U.2.2⟩, U.2.1.1⟩
  let k₂ : bkRayleighCompactSubgroup := ⟨⟨V.val, V.2.2⟩, V.2.1.1⟩
  refine ⟨k₁, k₂, t, ht, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hD : (Matrix.diagonal (fun m : Fin 2 => (d m : ℂ))) = (bkDiag t : BisectorMatrix) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [bkDiag, bisectorCartanDiagonal, ht0, ht1]
  have hk1 : (k₁.val : BisectorMatrix) = (U : BisectorMatrix) := rfl
  have hk2 : (k₂.val : BisectorMatrix) = (V : BisectorMatrix) := rfl
  have hg' : (g : BisectorMatrix) =
      (k₁.val : BisectorMatrix) * (bkDiag t : BisectorMatrix) * (k₂.val : BisectorMatrix) := by
    rw [hk1, hk2, ← hD]
    exact hg
  exact congrArg (fun M : BisectorMatrix => M i j) hg'

/-- Exact Poisson-integral representation of `bkSphericalCoefficient s` on `SL₂(ℂ)` for `s ≠ 1`. -/
theorem bkSphericalCoefficient_eq_poisson {s : ℝ} (hs : s ≠ 1) (g : BKSpinGroup) :
    bkSphericalCoefficient s g = (psPoissonIntegral s bkSphereArea (spinFoot g) : ℂ) := by
  obtain ⟨k₁, k₂, t, ht, rfl⟩ := bk_cartan_factor g
  have hbi : bkSphericalCoefficient s (k₁.val * bkDiag t * k₂.val) =
      bkSphericalCoefficient s (bkDiag t) := by
    simpa only [Subgroup.coe_inv, inv_inv] using
      bk_rayleigh_spherical_biinvariant s (bkDiag t) k₁⁻¹ k₂
  rw [hbi, psPoissonIntegral_biinvariant, bkDiag_foot, bkSphericalCoefficient_diag s t ht,
    psPoissonIntegral_diag s t hs ht]
  split <;> simp

theorem bkSphericalCoefficient_im (s : ℝ) (g : BKSpinGroup) :
    (bkSphericalCoefficient s g).im = 0 := by
  unfold bkSphericalCoefficient
  dsimp only
  split
  · exact Complex.one_im
  · exact Complex.ofReal_im _

theorem bkSphericalCoefficient_re_pos {s : ℝ} (hs : 1 < s) (g : BKSpinGroup) :
    0 < (bkSphericalCoefficient s g).re := by
  rw [bkSphericalCoefficient_eq_poisson hs.ne', Complex.ofReal_re]
  exact ps_poisson_integral_pos s bkSphereArea (IsProbabilityMeasure.ne_zero _) (spinFoot_mem g)

theorem continuous_spinFoot : Continuous spinFoot := by
  have hd (g : BKSpinGroup) : ‖(g : BisectorMatrix) 1 0 * (0 : ℂ) + (g : BisectorMatrix) 1 1‖ ^ 2 +
      ‖(g : BisectorMatrix) 1 0‖ ^ 2 * (1 : ℝ) ^ 2 ≠ 0 :=
    (bkH3_denom_pos g (z := (0, 1)) (show (0 : ℝ) < 1 from zero_lt_one)).ne'
  have hdC (g : BKSpinGroup) :
      ((‖(g : BisectorMatrix) 1 0 * (0 : ℂ) + (g : BisectorMatrix) 1 1‖ ^ 2 +
        ‖(g : BisectorMatrix) 1 0‖ ^ 2 * (1 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hd g
  unfold spinFoot bkH3Act
  dsimp only
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.div (by fun_prop) (by fun_prop) hdC
  · exact Continuous.div continuous_const (by fun_prop) hd

theorem bkSphericalCoefficient_continuous {s : ℝ} (hs : s ≠ 1) :
    Continuous (bkSphericalCoefficient s) := by
  have heq : bkSphericalCoefficient s =
      fun g => (psPoissonIntegral s bkSphereArea (spinFoot g) : ℂ) :=
    funext (bkSphericalCoefficient_eq_poisson hs)
  rw [heq]
  exact Complex.continuous_ofReal.comp
    ((ps_poisson_integral_smooth s bkSphereArea).continuousOn.comp_continuous
      continuous_spinFoot spinFoot_mem)

/-- Upper half-space descent of the spherical function `bkSphericalCoefficient s`. -/
def bkSphericalH3 (s : ℝ) (z : BKH3Coordinates) : ℝ :=
  if hz : z ∈ bkH3 then (bkSphericalCoefficient s (spinSimilarity z.1 z.2 hz)).re else 0

private theorem bkSphericalH3_eq_poisson {s : ℝ} (hs : s ≠ 1) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkSphericalH3 s z = psPoissonIntegral s bkSphereArea z := by
  simp only [bkSphericalH3, hz, dite_true, bkSphericalCoefficient_eq_poisson hs,
    Complex.ofReal_re, bk_rayleigh_scalar_section z hz]

theorem bkSphericalH3_eq_re {s : ℝ} (hs : s ≠ 1) (g : BKSpinGroup) :
    bkSphericalH3 s (spinFoot g) = (bkSphericalCoefficient s g).re := by
  rw [bkSphericalH3_eq_poisson hs (spinFoot_mem g), bkSphericalCoefficient_eq_poisson hs,
    Complex.ofReal_re]

theorem bkSphericalH3_smooth {s : ℝ} (hs : s ≠ 1) :
    ContDiffOn ℝ ∞ (bkSphericalH3 s) bkH3 :=
  (ps_poisson_integral_smooth s bkSphereArea).congr fun _ hz => bkSphericalH3_eq_poisson hs hz

theorem bkSphericalH3_eigen {s : ℝ} (hs : s ≠ 1) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Laplace (bkSphericalH3 s) z = s * (2 - s) * bkSphericalH3 s z := by
  have hp1 (j : Fin 3) :
      bkH3Partial j (bkSphericalH3 s) =ᶠ[𝓝 z]
        bkH3Partial j (psPoissonIntegral s bkSphereArea) := by
    filter_upwards [bkH3_isOpen.mem_nhds hz] with w hw
    have hew : bkSphericalH3 s =ᶠ[𝓝 w] psPoissonIntegral s bkSphereArea := by
      filter_upwards [bkH3_isOpen.mem_nhds hw] with u hu
      exact bkSphericalH3_eq_poisson hs hu
    unfold bkH3Partial
    rw [hew.fderiv_eq]
  have hp2 (j : Fin 3) :
      bkH3Partial j (bkH3Partial j (bkSphericalH3 s)) z =
        bkH3Partial j (bkH3Partial j (psPoissonIntegral s bkSphereArea)) z := by
    unfold bkH3Partial
    (erw [(hp1 j).fderiv_eq]; (expose_names; exact DFunLike.congr_fun rfl (bkH3Basis j)))
  rw [bkH3Laplace, bkSphericalH3_eq_poisson hs hz, ← ps_poisson_integral_laplace s bkSphereArea hz,
    bkH3Laplace, (hp1 2).eq_of_nhds]
  congr 2
  exact Finset.sum_congr rfl fun j _ => hp2 j

/-! ### Section 3: Spherical multiplicativity (Harish-Chandra / Gelfand functional equation) -/

private theorem spinLine_cocycle (g : BKSpinGroup) (v : BisectorSphere) :
    ∃ w : BisectorSphere,
      ((g⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine v *
        ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ =
        (orbitalPair (spinFoot g) (spinLine v) : ℂ) • spinLine w := by
  let G : BisectorMatrix := (g⁻¹ : BKSpinGroup)
  let X : BisectorMatrix := G * spinLine v * Gᴴ
  let t : ℝ := orbitalPair (spinFoot g) (spinLine v)
  have ht_pos : 0 < t := by
    dsimp [t]
    rw [orbitalPair_line _ (spinFoot_mem g)]
    exact div_pos (ps_q_pos v (spinFoot_mem g)) (spinFoot_mem g)
  have hX_herm : Xᴴ = X := by
    have hS : (spinLine v)ᴴ = spinLine v := by
      rw [pauliVec_spinLine, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, pauliVec_hermitian]; simp
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS,
      Matrix.mul_assoc]
  have hX_tr : X.trace = (t : ℂ) := by
    have htr_re : X.trace.re = t := (orbitalPair_eq_trace_inv g v).symm
    have htr_im : X.trace.im = 0 := by
      have h00 : (X 0 0).im = 0 := by
        have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hX_herm
        simp [Matrix.conjTranspose_apply] at h; linarith
      have h11 : (X 1 1).im = 0 := by
        have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hX_herm
        simp [Matrix.conjTranspose_apply] at h; linarith
      simp [Matrix.trace, Fin.sum_univ_two, h00, h11]
    exact Complex.ext htr_re (by simp [htr_im])
  have hX_det : X.det = 0 := by
    simp [X, Matrix.det_mul, spinLine_det v]
  let Y : BisectorMatrix := ((t⁻¹ : ℝ) : ℂ) • X
  let M : BisectorMatrix := (2 : ℂ) • Y - 1
  have hM_herm : Mᴴ = M := by
    simp [M, Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX_herm]
  have hM_tr : M.trace = 0 := by
    simp only [M, Y, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      hX_tr, smul_eq_mul]
    push_cast
    field_simp [ht_pos.ne']
    ring
  let u : rawAmbient := WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]
  have hMu : M = pauliVec u := pauliVec_of_hermitian_traceless hM_herm hM_tr
  have hY_det : Y.det = 0 := by simp [Y, hX_det]
  have hY_tr : Y.trace = 1 := by
    simp only [Y, Matrix.trace_smul, hX_tr, smul_eq_mul]
    exact_mod_cast inv_mul_cancel₀ ht_pos.ne'
  have hu_norm : ‖u‖ = 1 := by
    have hM_det : M.det = -1 := by
      have h1 : M = (2 : ℂ) • Y - 1 := rfl
      rw [h1, Matrix.det_fin_two]
      rw [Matrix.det_fin_two] at hY_det
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at hY_tr
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_true, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ite_false,
        sub_zero]
      linear_combination 4 * hY_det - 2 * hY_tr
    have hP_det : (pauliVec u).det = -((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two]
      simp only [pauliVec, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one]
      push_cast
      linear_combination (u 1 : ℂ) ^ 2 * Complex.I_sq
    rw [hMu, hP_det] at hM_det
    have hre := congrArg Complex.re hM_det
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith
    nlinarith [norm_nonneg u]
  let w : BisectorSphere := ⟨u, mem_sphere_zero_iff_norm.mpr hu_norm⟩
  refine ⟨w, ?_⟩
  have hYw : Y = spinLine w := by
    rw [pauliVec_spinLine, ← hMu]
    change Y = ((1 / 2 : ℝ) : ℂ) • (1 + ((2 : ℂ) • Y - 1))
    simp only [add_sub_cancel, smul_smul]
    norm_num
  rw [← hYw]
  simp only [Y, smul_smul]
  have ht1 : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht_pos.ne'
  rw [ht1, one_smul]

private theorem orbitalPair_mul_compact (x y : BKSpinGroup) (v : BisectorSphere) :
    ∃ w : BisectorSphere, ∀ k : bkRayleighCompactSubgroup,
      orbitalPair (spinFoot (x * k.val * y)) (spinLine v) =
        orbitalPair (spinFoot x) (spinLine v) *
          orbitalPair (spinFoot y) (spinLine (su2SphereAct k⁻¹ w)) := by
  obtain ⟨w, hw⟩ := spinLine_cocycle x v
  refine ⟨w, fun k => ?_⟩
  rw [orbitalPair_eq_trace_inv (x * k.val * y) v, orbitalPair_eq_trace_inv y (su2SphereAct k⁻¹ w)]
  have hinv : (((x * k.val * y)⁻¹ : BKSpinGroup) : BisectorMatrix) =
      ((y⁻¹ : BKSpinGroup) : BisectorMatrix) * ((k⁻¹.val : BKSpinGroup) : BisectorMatrix) *
        ((x⁻¹ : BKSpinGroup) : BisectorMatrix) := by
    simp only [mul_inv_rev, Subgroup.coe_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  rw [hinv]
  have hstep :
      (((y⁻¹ : BKSpinGroup) : BisectorMatrix) * ((k⁻¹.val : BKSpinGroup) : BisectorMatrix) *
          ((x⁻¹ : BKSpinGroup) : BisectorMatrix)) * spinLine v *
        (((y⁻¹ : BKSpinGroup) : BisectorMatrix) * ((k⁻¹.val : BKSpinGroup) : BisectorMatrix) *
          ((x⁻¹ : BKSpinGroup) : BisectorMatrix))ᴴ =
      (orbitalPair (spinFoot x) (spinLine v) : ℂ) •
        (((y⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine (su2SphereAct k⁻¹ w) *
          ((y⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have h1 : ((x⁻¹ : BKSpinGroup) : BisectorMatrix) * (spinLine v *
        (((x⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * (((k⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ *
          ((y⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ))) =
        (((x⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine v *
          ((x⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ) *
        (((k⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ * ((y⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hw, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
    congr 1
    have h2 : ((k⁻¹.val : BKSpinGroup) : BisectorMatrix) *
        (spinLine w * (((k⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ *
          ((y⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ)) =
        bisectorHyperbolicAction k⁻¹.val (spinLine w) * ((y⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ := by
      simp only [bisectorHyperbolicAction, Matrix.mul_assoc]
    rw [h2, su2SphereAct_spinLine]
  rw [hstep, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem su2_sphere_avg_eq_sphere_integral
    (μK : Measure bkRayleighCompactSubgroup) [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
    {h : BisectorSphere → ℝ} (hh : Continuous h) (w : BisectorSphere) :
    (∫ k : bkRayleighCompactSubgroup, h (su2SphereAct k⁻¹ w) ∂μK) =
      ∫ u : BisectorSphere, h u ∂bkSphereArea := by
  let _ : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let _ : CompactSpace BisectorSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let I (u : BisectorSphere) : ℝ := ∫ k : bkRayleighCompactSubgroup, h (su2SphereAct k⁻¹ u) ∂μK
  have hconst (u : BisectorSphere) : I u = I w := by
    obtain ⟨k₀, hk₀⟩ := su2SphereAct_transitive w u
    dsimp [I]
    rw [← hk₀]
    have hrew (k : bkRayleighCompactSubgroup) :
        su2SphereAct k⁻¹ (su2SphereAct k₀ w) = su2SphereAct (k₀⁻¹ * k)⁻¹ w := by
      rw [← su2SphereAct_mul, mul_inv_rev, inv_inv]
    simp_rw [hrew]
    exact integral_mul_left_eq_self (μ := μK) (fun k => h (su2SphereAct k⁻¹ w)) k₀⁻¹
  have hjoint : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      h (su2SphereAct p.1⁻¹ p.2)) := by
    have h1 : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => (p.1⁻¹, p.2)) :=
      (continuous_inv.comp continuous_fst).prodMk continuous_snd
    have h2 : Continuous ((fun p : bkRayleighCompactSubgroup × BisectorSphere => su2SphereAct p.1 p.2) ∘
        (fun p : bkRayleighCompactSubgroup × BisectorSphere => (p.1⁻¹, p.2))) :=
      su2SphereAct_continuous.comp h1
    exact hh.comp h2
  have hint : Integrable (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      h (su2SphereAct p.1⁻¹ p.2)) (μK.prod bkSphereArea) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc I w = ∫ _ : BisectorSphere, I w ∂bkSphereArea := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ u : BisectorSphere, I u ∂bkSphereArea :=
        integral_congr_ae (Filter.Eventually.of_forall fun u => (hconst u).symm)
    _ = ∫ k : bkRayleighCompactSubgroup, (∫ u : BisectorSphere, h (su2SphereAct k⁻¹ u) ∂bkSphereArea) ∂μK :=
        (integral_integral_swap hint).symm
    _ = ∫ _ : bkRayleighCompactSubgroup, (∫ u : BisectorSphere, h u ∂bkSphereArea) ∂μK :=
        integral_congr_ae (Filter.Eventually.of_forall fun k =>
          bkSphereArea_rotation_integral (su2AdIso k⁻¹) hh)
    _ = ∫ u : BisectorSphere, h u ∂bkSphereArea := by
        rw [integral_const, probReal_univ, one_smul]

/-- Compact averaging on the right works for every boundary probability.
Only the factor evaluated at the second argument uses spherical area. -/
theorem psPoissonIntegral_compact_mean
    (μK : Measure bkRayleighCompactSubgroup) [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν] (s : ℝ) (x y : BKSpinGroup) :
    (∫ k : bkRayleighCompactSubgroup, psPoissonIntegral s ν (spinFoot (x * k.val * y)) ∂μK) =
      psPoissonIntegral s ν (spinFoot x) * psPoissonIntegral s bkSphereArea (spinFoot y) := by
  let _ : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let _ : CompactSpace BisectorSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : bkRayleighCompactSubgroup × BisectorSphere → ℝ :=
    fun p => psKernel s (spinFoot (x * p.1.val * y)) p.2.val
  have hFcont : Continuous F := by
    have hfoot : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
        spinFoot (x * p.1.val * y)) :=
      continuous_spinFoot.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
    exact (ps_kernel_smooth s).continuousOn.comp_continuous
      (hfoot.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨spinFoot_mem _, ps_q_pos p.2 (spinFoot_mem _)⟩)
  have hFint : Integrable F (μK.prod ν) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ k, (∫ v, F (k, v) ∂ν) ∂μK = _
  rw [integral_integral_swap hFint]
  have hinner (v : BisectorSphere) :
      (∫ k : bkRayleighCompactSubgroup, F (k, v) ∂μK) =
        psKernel s (spinFoot x) v.val * psPoissonIntegral s bkSphereArea (spinFoot y) := by
    obtain ⟨w, hw⟩ := orbitalPair_mul_compact x y v
    have hpt (k : bkRayleighCompactSubgroup) :
        F (k, v) = psKernel s (spinFoot x) v.val *
          psKernel s (spinFoot y) (su2SphereAct k⁻¹ w).val := by
      dsimp [F]
      rw [← orbitalPair_ratio _ (spinFoot_mem _), ← orbitalPair_ratio _ (spinFoot_mem _),
        ← orbitalPair_ratio _ (spinFoot_mem _), hw k, abs_mul,
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [hpt, integral_const_mul]
    rw [su2_sphere_avg_eq_sphere_integral μK (psKernel_continuous_sphere s (spinFoot_mem y)) w]
    rfl
  simp_rw [hinner, integral_mul_const]
  rfl

/-- Harish-Chandra / Gelfand spherical multiplicativity on `SL₂(ℂ)/SU(2)` for `s ≠ 1`. -/
theorem bkSphericalCoefficient_multiplicative
    (μK : Measure bkRayleighCompactSubgroup) [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
    {s : ℝ} (hs : s ≠ 1) (x y : BKSpinGroup) :
    (∫ k : bkRayleighCompactSubgroup, bkSphericalCoefficient s (x * k.val * y) ∂μK) =
      bkSphericalCoefficient s x * bkSphericalCoefficient s y := by
  let _ : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let _ : CompactSpace BisectorSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  simp_rw [bkSphericalCoefficient_eq_poisson hs]
  conv_rhs => rw [← Complex.ofReal_mul]
  erw [Complex.ofRealCLM.integral_comp_comm]
  · change ((∫ k : bkRayleighCompactSubgroup,
        psPoissonIntegral s bkSphereArea (spinFoot (x * k.val * y)) ∂μK : ℝ) : ℂ) = _
    congr 1
    let F : bkRayleighCompactSubgroup × BisectorSphere → ℝ :=
      fun p => psKernel s (spinFoot (x * p.1.val * y)) p.2.val
    have hFcont : Continuous F := by
      have hfoot : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
          spinFoot (x * p.1.val * y)) :=
        continuous_spinFoot.comp
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
      exact (ps_kernel_smooth s).continuousOn.comp_continuous
        (hfoot.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => ⟨spinFoot_mem _, ps_q_pos p.2 (spinFoot_mem _)⟩)
    have hFint : Integrable F (μK.prod bkSphereArea) :=
      hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ k, (∫ v, F (k, v) ∂bkSphereArea) ∂μK = _
    rw [integral_integral_swap hFint]
    have hinner (v : BisectorSphere) :
        (∫ k : bkRayleighCompactSubgroup, F (k, v) ∂μK) =
          psKernel s (spinFoot x) v.val * psPoissonIntegral s bkSphereArea (spinFoot y) := by
      obtain ⟨w, hw⟩ := orbitalPair_mul_compact x y v
      have hpt (k : bkRayleighCompactSubgroup) :
          F (k, v) = psKernel s (spinFoot x) v.val *
            psKernel s (spinFoot y) (su2SphereAct k⁻¹ w).val := by
        dsimp [F]
        rw [← orbitalPair_ratio _ (spinFoot_mem _), ← orbitalPair_ratio _ (spinFoot_mem _),
          ← orbitalPair_ratio _ (spinFoot_mem _), hw k, abs_mul,
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      simp_rw [hpt, integral_const_mul]
      rw [su2_sphere_avg_eq_sphere_integral μK (psKernel_continuous_sphere s (spinFoot_mem y)) w]
      rfl
    simp_rw [hinner, integral_mul_const]
    rfl
  · have hcont : Continuous (fun k : bkRayleighCompactSubgroup =>
        psPoissonIntegral s bkSphereArea (spinFoot (x * k.val * y))) :=
      (ps_poisson_integral_smooth s bkSphereArea).continuousOn.comp_continuous
        (continuous_spinFoot.comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const))
        (fun _ => spinFoot_mem _)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Section 4: Green's symmetry on `bkH3` and spin-to-H3 integral transfer -/

private theorem bkH3_contDiff_of_tsupport {g : BKH3Coordinates → ℝ}
    (hg : ContDiffOn ℝ ∞ g bkH3) (hs : tsupport g ⊆ bkH3) : ContDiff ℝ ∞ g := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ bkH3
  · exact hg.contDiffAt (bkH3_isOpen.mem_nhds hz)
  · have hn : z ∉ tsupport g := fun hz' => hz (hs hz')
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

private def bkH3GreenFlux (u v : BKH3Coordinates → ℝ) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  (bkH3Partial j u z * v z - u z * bkH3Partial j v z) / z.2

private theorem bkH3Partial_mul' {f g : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 3) :
    bkH3Partial j (fun w => f w * g w) z =
      bkH3Partial j f z * g z + f z * bkH3Partial j g z := by
  simp only [bkH3Partial, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem bkH3Partial_div_height' {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hf : DifferentiableAt ℝ f z) (hz : z ∈ bkH3) (j : Fin 3) :
    bkH3Partial j (fun w => f w / w.2) z =
      bkH3Partial j f z / z.2 - (if j = 2 then f z / z.2 ^ 2 else 0) := by
  have hn : z.2 ≠ 0 := ne_of_gt hz
  have hi : HasFDerivAt (fun w : BKH3Coordinates => w.2⁻¹)
      (-(z.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ) z :=
    (hasDerivAt_inv hn).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  simp only [div_eq_mul_inv]
  rw [bkH3Partial_mul' hf hi.differentiableAt]
  unfold bkH3Partial
  rw [hi.fderiv]
  have hb : (bkH3Basis j).2 = if j = 2 then 1 else 0 := by
    fin_cases j <;> norm_num [bkH3Basis]
  simp only [smul_apply, smul_eq_mul]
  change _ + f z * (-(z.2 ^ 2)⁻¹ * (bkH3Basis j).2) = _
  rw [hb]
  split <;> ring

private theorem bkH3_green_flux_div {u v : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3) (hv : ContDiffOn ℝ ∞ v bkH3)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    -∑ j : Fin 3, bkH3Partial j (bkH3GreenFlux u v j) z =
      bkH3Laplace u z * v z / z.2 ^ 3 - u z * bkH3Laplace v z / z.2 ^ 3 := by
  have hn : z.2 ≠ 0 := ne_of_gt hz
  have hud := (hu.contDiffAt (bkH3_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hvd := (hv.contDiffAt (bkH3_isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hcoord (j : Fin 3) :
      bkH3Partial j (bkH3GreenFlux u v j) z =
        (bkH3Partial j (bkH3Partial j u) z * v z - u z * bkH3Partial j (bkH3Partial j v) z) / z.2 -
          (if j = 2 then (bkH3Partial 2 u z * v z - u z * bkH3Partial 2 v z) / z.2 ^ 2 else 0) := by
    have hdu := ((bkH3_contDiffOn_partial j hu).contDiffAt
      (bkH3_isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hdv := ((bkH3_contDiffOn_partial j hv).contDiffAt
      (bkH3_isOpen.mem_nhds hz)).differentiableAt (by simp)
    have hnum : DifferentiableAt ℝ (fun w => bkH3Partial j u w * v w - u w * bkH3Partial j v w) z :=
      (hdu.mul hvd).sub (hud.mul hdv)
    unfold bkH3GreenFlux
    rw [bkH3Partial_div_height' hnum hz]
    have hsub : bkH3Partial j (fun w => bkH3Partial j u w * v w - u w * bkH3Partial j v w) z =
        bkH3Partial j (fun w => bkH3Partial j u w * v w) z -
          bkH3Partial j (fun w => u w * bkH3Partial j v w) z := by
      have h1 : DifferentiableAt ℝ (fun w => bkH3Partial j u w * v w) z := hdu.mul hvd
      have h2 : DifferentiableAt ℝ (fun w => u w * bkH3Partial j v w) z := hud.mul hdv
      change (fderiv ℝ (fun w => bkH3Partial j u w * v w - u w * bkH3Partial j v w) z) (bkH3Basis j) = _
      rw [fderiv_fun_sub h1 h2]
      rfl
    rw [hsub, bkH3Partial_mul' hdu hvd, bkH3Partial_mul' hud hdv]
    by_cases hj : j = 2
    · subst j; simp only [ite_true]; ring
    · simp only [hj, ite_false]; ring
  simp only [hcoord, bkH3Laplace, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  field_simp [hn]
  ring

private theorem bkH3_green_flux_integral_zero {u v : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3) (hv : ContDiffOn ℝ ∞ v bkH3)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ bkH3) (j : Fin 3) :
    IntegrableOn (bkH3Partial j (bkH3GreenFlux u v j)) bkH3 ∧
      (∫ z in bkH3, bkH3Partial j (bkH3GreenFlux u v j) z) = 0 := by
  let g := bkH3GreenFlux u v j
  have hg : ContDiffOn ℝ ∞ g bkH3 :=
    (((bkH3_contDiffOn_partial j hu).mul hv).sub (hu.mul (bkH3_contDiffOn_partial j hv))).div
      contDiffOn_snd (fun z hz => ne_of_gt hz)
  have hgs : tsupport g ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    have hu0 : u z = 0 := Function.notMem_support.mp fun h => hn (subset_closure h)
    have hdu0 : bkH3Partial j u z = 0 := by
      unfold bkH3Partial; rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]; rfl
    exact hz (by simp [g, bkH3GreenFlux, hu0, hdu0])
  have hg' := bkH3_contDiff_of_tsupport hg (hgs.trans hus)
  have hgc : HasCompactSupport g := huc.of_isClosed_subset (isClosed_tsupport _) hgs
  have hi : Integrable (fun z => fderiv ℝ g z (bkH3Basis j)) :=
    ((hg'.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) (bkH3Basis j))
  refine ⟨hi.integrableOn, ?_⟩
  change (∫ z in bkH3, fderiv ℝ g z (bkH3Basis j)) = 0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod.instIsAddHaarMeasure _ _
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (f := fun _ : BKH3Coordinates => (1 : ℝ)) (g := g)
      (v := bkH3Basis j)
      (by simp) (by simpa only [one_smul] using hi)
      (by simpa only [one_smul] using hg'.continuous.integrable_of_hasCompactSupport hgc)
      (fun _ _ => differentiableAt_const _) (fun _ _ => (hg'.differentiable (by simp)).differentiableAt)
    simpa using h
  · intro z hz
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := g) (fun h => hz (hus (hgs h)))]
    rfl

private theorem bkH3_green_symmetry {u v : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3) (hv : ContDiffOn ℝ ∞ v bkH3)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ bkH3) :
    (∫ z in bkH3, bkH3Laplace u z * v z / z.2 ^ 3) =
      ∫ z in bkH3, u z * bkH3Laplace v z / z.2 ^ 3 := by
  have hInt (g : BKH3Coordinates → ℝ) (hg : ContDiffOn ℝ ∞ g bkH3)
      (hgs : Function.support g ⊆ tsupport u) : IntegrableOn g bkH3 := by
    have hs : tsupport g ⊆ tsupport u := closure_minimal hgs (isClosed_tsupport _)
    have hc : HasCompactSupport g := huc.of_isClosed_subset (isClosed_tsupport _) hs
    exact ((bkH3_contDiff_of_tsupport hg (hs.trans hus)).continuous.integrable_of_hasCompactSupport
      hc).integrableOn
  have hlap_sm (f : BKH3Coordinates → ℝ) (hf : ContDiffOn ℝ ∞ f bkH3) :
      ContDiffOn ℝ ∞ (bkH3Laplace f) bkH3 := by
    unfold bkH3Laplace
    exact (((contDiffOn_snd.pow 2).neg).mul (ContDiffOn.sum fun j _ =>
      bkH3_contDiffOn_partial j (bkH3_contDiffOn_partial j hf))).add
      (contDiffOn_snd.mul (bkH3_contDiffOn_partial 2 hf))
  have hI1 : IntegrableOn (fun z => bkH3Laplace u z * v z / z.2 ^ 3) bkH3 := by
    refine hInt _ (((hlap_sm u hu).mul hv).div (contDiffOn_snd.pow 3)
      (fun z hz => pow_ne_zero 3 (ne_of_gt hz))) fun z hz => ?_
    by_contra hn
    have h1 (j : Fin 3) : bkH3Partial j u z = 0 := by
      unfold bkH3Partial; rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]; rfl
    have h2 (j : Fin 3) : bkH3Partial j (bkH3Partial j u) z = 0 := by
      have hev : bkH3Partial j u =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hn] with w hw
        unfold bkH3Partial; rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hw]; rfl
      change (fderiv ℝ (bkH3Partial j u) z) (bkH3Basis j) = 0
      rw [hev.fderiv_eq]; simp
    exact hz (by simp [bkH3Laplace, h1, h2])
  have hI2 : IntegrableOn (fun z => u z * bkH3Laplace v z / z.2 ^ 3) bkH3 := by
    refine hInt _ ((hu.mul (hlap_sm v hv)).div (contDiffOn_snd.pow 3)
      (fun z hz => pow_ne_zero 3 (ne_of_gt hz))) fun z hz => ?_
    by_contra hn
    have hu0 : u z = 0 := Function.notMem_support.mp fun h => hn (subset_closure h)
    exact hz (by simp [hu0])
  have hfl (j : Fin 3) := bkH3_green_flux_integral_zero hu hv huc hus j
  have hsub : (∫ z in bkH3, bkH3Laplace u z * v z / z.2 ^ 3) -
      (∫ z in bkH3, u z * bkH3Laplace v z / z.2 ^ 3) = 0 := by
    rw [← integral_sub hI1 hI2,
      setIntegral_congr_fun bkH3_isOpen.measurableSet (fun z hz => (bkH3_green_flux_div hu hv hz).symm),
      integral_neg, integral_finsetSum _ (fun j _ => (hfl j).1)]
    simp [(hfl _).2]
  linarith

private def bkBumpPsiH3Ext (z : BKH3Coordinates) : ℝ :=
  if z ∈ bkH3 then bkBumpPsiH3 z else 0

private theorem bkBumpPsiH3Ext_compact_in_h3 :
    HasCompactSupport bkBumpPsiH3Ext ∧ tsupport bkBumpPsiH3Ext ⊆ bkH3 := by
  let K : Set BKH3Coordinates :=
    Metric.closedBall (0 : ℂ) 3 ×ˢ Set.Icc (1 / 3 : ℝ) 3
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 3).prod isCompact_Icc
  have hK_sub : K ⊆ bkH3 := fun z hz => by
    change 0 < z.2; linarith [hz.2.1]
  have hsupp : Function.support bkBumpPsiH3Ext ⊆ K := by
    intro z hz
    have hmem : z ∈ bkH3 := by
      by_contra h; exact hz (by simp [bkBumpPsiH3Ext, h])
    have hne : bkBumpPsiH3 z ≠ 0 := by simpa [bkBumpPsiH3Ext, hmem] using hz
    obtain ⟨h1, h2, h3⟩ := bkBumpPsiH3_support hmem hne
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h1, h2, h3⟩
  have htsupp : tsupport bkBumpPsiH3Ext ⊆ K := closure_minimal hsupp hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hsupp, htsupp.trans hK_sub⟩

private theorem bkBumpPsiH3Ext_laplace_eq {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Laplace bkBumpPsiH3Ext z = bkH3Laplace bkBumpPsiH3 z := by
  have hp1 (j : Fin 3) : bkH3Partial j bkBumpPsiH3Ext =ᶠ[𝓝 z] bkH3Partial j bkBumpPsiH3 := by
    filter_upwards [bkH3_isOpen.mem_nhds hz] with w hw
    have hew : bkBumpPsiH3Ext =ᶠ[𝓝 w] bkBumpPsiH3 := by
      filter_upwards [bkH3_isOpen.mem_nhds hw] with u hu
      simp [bkBumpPsiH3Ext, hu]
    unfold bkH3Partial
    rw [hew.fderiv_eq]
  rw [bkH3Laplace, bkH3Laplace, (hp1 2).eq_of_nhds]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by
    change (fderiv ℝ (bkH3Partial j bkBumpPsiH3Ext) z) (bkH3Basis j) =
      (fderiv ℝ (bkH3Partial j bkBumpPsiH3) z) (bkH3Basis j)
    rw [(hp1 j).fderiv_eq]

/-- Self-adjointness of the radial Laplacian on `bkBumpPsi` paired against `bkSphericalCoefficient s`. -/
theorem bkBumpLapPsi_spherical_integral (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s : ℝ} (hs : s ≠ 1) :
    (∫ g, bkBumpLapPsi g * (bkSphericalCoefficient s g).re ∂μ) =
      s * (2 - s) * (∫ g, bkBumpPsi g * (bkSphericalCoefficient s g).re ∂μ) := by
  obtain ⟨c, hc0, hctop, hmap⟩ := spinFoot_density μ
  have hsf : Continuous spinFoot := continuous_spinFoot
  have htransfer (F : BKH3Coordinates → ℝ) (hFc : ContinuousOn F bkH3) :
      (∫ g, F (spinFoot g) ∂μ) = c.toReal * ∫ z in bkH3, F z / z.2 ^ 3 := by
    have hFm : AEStronglyMeasurable F (Measure.map spinFoot μ) := by
      rw [hmap]
      exact (hFc.aestronglyMeasurable (μ := spinScalar) bkH3_isOpen.measurableSet).smul_measure c
    have h1 : (∫ g, F (spinFoot g) ∂μ) = ∫ z, F z ∂(Measure.map spinFoot μ) :=
      (integral_map hsf.measurable.aemeasurable hFm).symm
    rw [hmap, integral_smul_measure, smul_eq_mul] at h1
    rw [h1]
    congr 1
    have hden : Measurable spinDensity := by unfold spinDensity; fun_prop
    rw [spinScalar, restrict_withDensity bkH3_isOpen.measurableSet,
      integral_withDensity_eq_integral_toReal_smul hden
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => ?_
    have hy : 0 < z.2 := hz
    simp only [spinDensity, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / z.2 ^ 3),
      smul_eq_mul]
    ring
  let φ := bkSphericalH3 s
  have hφs : ContDiffOn ℝ ∞ φ bkH3 := bkSphericalH3_smooth hs
  have hlap_sm : ContDiffOn ℝ ∞ (bkH3Laplace bkBumpPsiH3) bkH3 := by
    unfold bkH3Laplace
    exact (((contDiffOn_snd.pow 2).neg).mul (ContDiffOn.sum fun j _ =>
      bkH3_contDiffOn_partial j (bkH3_contDiffOn_partial j bkBumpPsiH3_smooth))).add
      (contDiffOn_snd.mul (bkH3_contDiffOn_partial 2 bkBumpPsiH3_smooth))
  have hLHS : (∫ g, bkBumpLapPsi g * (bkSphericalCoefficient s g).re ∂μ) =
      c.toReal * ∫ z in bkH3, bkH3Laplace bkBumpPsiH3 z * φ z / z.2 ^ 3 := by
    have hpt (g : BKSpinGroup) :
        bkBumpLapPsi g * (bkSphericalCoefficient s g).re =
          (fun z => bkH3Laplace bkBumpPsiH3 z * φ z) (spinFoot g) := by
      dsimp only [φ]
      rw [bkBumpLapPsi_eq_laplace, bkSphericalH3_eq_re hs]
    simp_rw [hpt]
    exact htransfer _ (hlap_sm.continuousOn.mul hφs.continuousOn)
  have hRHS : (∫ g, bkBumpPsi g * (bkSphericalCoefficient s g).re ∂μ) =
      c.toReal * ∫ z in bkH3, bkBumpPsiH3 z * φ z / z.2 ^ 3 := by
    have hpt (g : BKSpinGroup) :
        bkBumpPsi g * (bkSphericalCoefficient s g).re =
          (fun z => bkBumpPsiH3 z * φ z) (spinFoot g) := by
      dsimp only [φ]
      rw [bkBumpPsi_eq_foot, bkSphericalH3_eq_re hs]
    simp_rw [hpt]
    exact htransfer _ (bkBumpPsiH3_smooth.continuousOn.mul hφs.continuousOn)
  rw [hLHS, hRHS]
  have hExt_sm : ContDiffOn ℝ ∞ bkBumpPsiH3Ext bkH3 :=
    bkBumpPsiH3_smooth.congr fun _ hz => by simp [bkBumpPsiH3Ext, hz]
  obtain ⟨hExt_c, hExt_s⟩ := bkBumpPsiH3Ext_compact_in_h3
  have hgreen := bkH3_green_symmetry hExt_sm hφs hExt_c hExt_s
  have hg1 : (∫ z in bkH3, bkH3Laplace bkBumpPsiH3 z * φ z / z.2 ^ 3) =
      ∫ z in bkH3, bkH3Laplace bkBumpPsiH3Ext z * φ z / z.2 ^ 3 :=
    setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => by
      rw [bkBumpPsiH3Ext_laplace_eq hz]
  have hg2 : (∫ z in bkH3, bkBumpPsiH3Ext z * bkH3Laplace φ z / z.2 ^ 3) =
      s * (2 - s) * ∫ z in bkH3, bkBumpPsiH3 z * φ z / z.2 ^ 3 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => ?_
    simp only [bkBumpPsiH3Ext, hz, ite_true, φ, bkSphericalH3_eigen hs hz]
    ring
  rw [hg1, hgreen, hg2]
  ring

theorem bkBumpPsi_spherical_integral_pos (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s : ℝ} (hs : 1 < s) :
    0 < ∫ g, bkBumpPsi g * (bkSphericalCoefficient s g).re ∂μ := by
  let f : BKSpinGroup → ℝ := fun g => bkBumpPsi g * (bkSphericalCoefficient s g).re
  have hfc : Continuous f :=
    bkBumpPsi_continuous.mul (Complex.continuous_re.comp (bkSphericalCoefficient_continuous hs.ne'))
  have hfk : HasCompactSupport f := bkBumpPsi_compact.mul_right
  have hf_int : Integrable f μ := hfc.integrable_of_hasCompactSupport hfk
  have hf_nn : ∀ g, 0 ≤ f g := fun g =>
    mul_nonneg (bkBumpPsi_nonneg g) (bkSphericalCoefficient_re_pos hs g).le
  have hf1 : 0 < f 1 := mul_pos bkBumpPsi_one_pos (bkSphericalCoefficient_re_pos hs 1)
  rw [integral_pos_iff_support_of_nonneg hf_nn hf_int]
  have hopen : IsOpen (Function.support f) := isOpen_ne_fun hfc continuous_const
  exact hopen.measure_pos μ ⟨1, hf1.ne'⟩

/-! ### Section 5: The bump-Laplacian test kernel and strict negativity -/

/-- Compactly supported continuous bi-`K`-invariant test kernel
`Φ = ψ^* * (Δψ - (s(2-s) + ε) ψ)` on `BKSpinGroup`. -/
def bkBumpTestKernel (μ : Measure BKSpinGroup) (s ε : ℝ) (g : BKSpinGroup) : ℝ :=
  ∫ h, bkBumpPsi h⁻¹ *
    (bkBumpLapPsi (h⁻¹ * g) - (s * (2 - s) + ε) * bkBumpPsi (h⁻¹ * g)) ∂μ

private theorem bkBump_conv_compact {f₁ f₂ : BKSpinGroup → ℝ}
    (hf₁ : HasCompactSupport f₁) (hf₂ : HasCompactSupport f₂) (μ : Measure BKSpinGroup) :
    HasCompactSupport (fun g => ∫ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) ∂μ) := by
  let K : Set BKSpinGroup := (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹ * p.2) ''
    (tsupport f₁ ×ˢ tsupport f₂)
  have hK : IsCompact K := (hf₁.prod hf₂).image ((continuous_inv.comp continuous_fst).mul continuous_snd)
  refine HasCompactSupport.of_support_subset_isCompact hK fun g hg => ?_
  by_contra hnot
  apply hg
  have hzero : ∀ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) = 0 := by
    intro h
    by_cases h1 : h⁻¹ ∈ tsupport f₁
    · by_cases h2 : h⁻¹ * g ∈ tsupport f₂
      · exfalso; apply hnot
        refine ⟨(h⁻¹, h⁻¹ * g), ⟨h1, h2⟩, ?_⟩
        simp
      · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
  simp [hzero]

theorem bkBumpTestKernel_compact (μ : Measure BKSpinGroup) (s ε : ℝ) :
    HasCompactSupport (bkBumpTestKernel μ s ε) := by
  have hf₂ : HasCompactSupport (fun a => bkBumpLapPsi a - (s * (2 - s) + ε) * bkBumpPsi a) :=
    bkBumpLapPsi_compact.sub bkBumpPsi_compact.mul_left
  exact bkBump_conv_compact bkBumpPsi_compact hf₂ μ

private theorem bkBump_conv_continuous (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {f₁ f₂ : BKSpinGroup → ℝ}
    (hf₁c : Continuous f₁) (hf₁k : HasCompactSupport f₁)
    (hf₂c : Continuous f₂) (hf₂k : HasCompactSupport f₂) :
    Continuous (fun g => ∫ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) ∂μ) := by
  obtain ⟨M₂, hM₂⟩ := hf₂k.exists_bound_of_continuous hf₂c
  let bound (h : BKSpinGroup) : ℝ := |f₁ h⁻¹| * M₂
  have hbc : Continuous bound := (hf₁c.comp continuous_inv).abs.mul continuous_const
  have hbk : HasCompactSupport bound :=
    ((hf₁k.comp_homeomorph (Homeomorph.inv BKSpinGroup)).comp_left abs_zero).mul_right
  have hbi : Integrable bound μ := hbc.integrable_of_hasCompactSupport hbk
  refine continuous_of_dominated (bound := bound) ?_ ?_ hbi ?_
  · intro g
    exact ((hf₁c.comp continuous_inv).mul
      (hf₂c.comp (continuous_inv.mul continuous_const))).aestronglyMeasurable
  · intro g
    refine Filter.Eventually.of_forall fun h => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM₂ (h⁻¹ * g)) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun h => ?_
    exact continuous_const.mul (hf₂c.comp (continuous_const.mul continuous_id))

theorem bkBumpTestKernel_continuous (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (s ε : ℝ) :
    Continuous (bkBumpTestKernel μ s ε) :=
  bkBump_conv_continuous μ bkBumpPsi_continuous bkBumpPsi_compact
    (bkBumpLapPsi_continuous.sub (continuous_const.mul bkBumpPsi_continuous))
    (bkBumpLapPsi_compact.sub bkBumpPsi_compact.mul_left)

theorem bkBumpTestKernel_biinvariant (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (s ε : ℝ) (k l : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
    bkBumpTestKernel μ s ε (k.val * g * l.val) = bkBumpTestKernel μ s ε g := by
  let η (a : BKSpinGroup) : ℝ := bkBumpLapPsi a - (s * (2 - s) + ε) * bkBumpPsi a
  have hη (a : BKSpinGroup) : η (a * l.val) = η a := by
    have h1 := bkBumpLapPsi_biinvariant 1 l a
    have h2 := bkBumpPsi_biinvariant 1 l a
    simp only [Subgroup.coe_one, one_mul] at h1 h2
    simp only [η, h1, h2]
  have hψ (a : BKSpinGroup) : bkBumpPsi (a⁻¹ * k.val⁻¹) = bkBumpPsi a⁻¹ := by
    have h := bkBumpPsi_biinvariant 1 k⁻¹ a⁻¹
    simpa only [Subgroup.coe_one, one_mul, Subgroup.coe_inv] using h
  change (∫ h, bkBumpPsi h⁻¹ * η (h⁻¹ * (k.val * g * l.val)) ∂μ) =
    ∫ h, bkBumpPsi h⁻¹ * η (h⁻¹ * g) ∂μ
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun h => bkBumpPsi h⁻¹ * η (h⁻¹ * (k.val * g * l.val))) k.val]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have hinv : (k.val * h)⁻¹ = h⁻¹ * k.val⁻¹ := mul_inv_rev k.val h
  have hmul : (k.val * h)⁻¹ * (k.val * g * l.val) = (h⁻¹ * g) * l.val := by
    rw [hinv]; group
  dsimp only
  rw [hmul, hη, hinv, hψ]

theorem bkBumpTestKernel_spherical_integrable (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s : ℝ} (hs : s ≠ 1) (ε : ℝ) :
    Integrable (fun g => (bkBumpTestKernel μ s ε g : ℂ) * bkSphericalCoefficient s g) μ :=
  ((Complex.continuous_ofReal.comp (bkBumpTestKernel_continuous μ s ε)).mul
    (bkSphericalCoefficient_continuous hs)).integrable_of_hasCompactSupport
    ((bkBumpTestKernel_compact μ s ε).comp_left Complex.ofReal_zero |>.mul_right)

private theorem bk_biinvariant_conv_spherical (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s : ℝ} (hs : s ≠ 1) {f₁ f₂ : BKSpinGroup → ℝ}
    (hf₁c : Continuous f₁) (hf₁k : HasCompactSupport f₁) (hf₁i : ∀ g, f₁ g⁻¹ = f₁ g)
    (hf₂c : Continuous f₂) (hf₂k : HasCompactSupport f₂)
    (hf₂bi : ∀ k l : bkRayleighCompactSubgroup, ∀ g, f₂ (k.val * g * l.val) = f₂ g) :
    (∫ g, (∫ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) ∂μ) * (bkSphericalCoefficient s g).re ∂μ) =
      (∫ g, f₁ g * (bkSphericalCoefficient s g).re ∂μ) *
        (∫ g, f₂ g * (bkSphericalCoefficient s g).re ∂μ) := by
  let _ : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let P : TopologicalSpace.PositiveCompacts bkRayleighCompactSubgroup :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μK : Measure bkRayleighCompactSubgroup := Measure.haarMeasure P
  let _ : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  let _ : μK.IsMulLeftInvariant := inferInstanceAs ((Measure.haarMeasure P).IsMulLeftInvariant)
  let φ (g : BKSpinGroup) : ℝ := (bkSphericalCoefficient s g).re
  have hφc : Continuous φ := Complex.continuous_re.comp (bkSphericalCoefficient_continuous hs)
  have hφ_mult (x y : BKSpinGroup) :
      (∫ k : bkRayleighCompactSubgroup, φ (x * k.val * y) ∂μK) = φ x * φ y := by
    have hmul := bkSphericalCoefficient_multiplicative μK hs x y
    have hre := congrArg Complex.re hmul
    have hint : Integrable (fun k : bkRayleighCompactSubgroup =>
        bkSphericalCoefficient s (x * k.val * y)) μK :=
      ((bkSphericalCoefficient_continuous hs).comp
        ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change Complex.reCLM (∫ k : bkRayleighCompactSubgroup,
      bkSphericalCoefficient s (x * k.val * y) ∂μK) = _ at hre
    rw [← Complex.reCLM.integral_comp_comm hint] at hre
    simp only [Complex.reCLM_apply, Complex.mul_re, bkSphericalCoefficient_im, mul_zero,
      sub_zero] at hre
    exact hre
  let G : BKSpinGroup × BKSpinGroup → ℝ := fun p => f₁ p.2⁻¹ * f₂ (p.2⁻¹ * p.1) * φ p.1
  have hGc : Continuous G :=
    ((hf₁c.comp (continuous_inv.comp continuous_snd)).mul
      (hf₂c.comp ((continuous_inv.comp continuous_snd).mul continuous_fst))).mul
      (hφc.comp continuous_fst)
  have hGk : HasCompactSupport G := by
    let K : Set (BKSpinGroup × BKSpinGroup) :=
      (fun p : BKSpinGroup × BKSpinGroup => (p.1⁻¹ * p.2, p.1⁻¹)) '' (tsupport f₁ ×ˢ tsupport f₂)
    have hKc : IsCompact K := (hf₁k.prod hf₂k).image
      (((continuous_inv.comp continuous_fst).mul continuous_snd).prodMk
        (continuous_inv.comp continuous_fst))
    refine HasCompactSupport.of_support_subset_isCompact hKc fun p hp => ?_
    by_contra hnot
    apply hp
    by_cases h1 : p.2⁻¹ ∈ tsupport f₁
    · by_cases h2 : p.2⁻¹ * p.1 ∈ tsupport f₂
      · exfalso; apply hnot
        refine ⟨(p.2⁻¹, p.2⁻¹ * p.1), ⟨h1, h2⟩, ?_⟩
        exact Prod.ext (by simp) (inv_inv p.2)
      · simp [G, image_eq_zero_of_notMem_tsupport h2]
    · simp [G, image_eq_zero_of_notMem_tsupport h1]
  have hGint : Integrable G (μ.prod μ) := hGc.integrable_of_hasCompactSupport hGk
  have hstep1 : (∫ g, (∫ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) ∂μ) * φ g ∂μ) =
      ∫ h, f₁ h⁻¹ * (∫ u, f₂ u * φ (h * u) ∂μ) ∂μ := by
    have hmul_in (g : BKSpinGroup) :
        (∫ h, f₁ h⁻¹ * f₂ (h⁻¹ * g) ∂μ) * φ g = ∫ h, G (g, h) ∂μ := by
      simp only [G, integral_mul_const]
    simp_rw [hmul_in]
    rw [integral_integral_swap hGint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp [G]
    simp_rw [mul_assoc, integral_const_mul]
    congr 1
    rw [← integral_mul_left_eq_self (μ := μ) (fun g => f₂ (h⁻¹ * g) * φ g) h]
    simp only [inv_mul_cancel_left]
  have hinner (h : BKSpinGroup) :
      (∫ u, f₂ u * φ (h * u) ∂μ) = φ h * ∫ u, f₂ u * φ u ∂μ := by
    have hk_eq (k : bkRayleighCompactSubgroup) :
        (∫ u, f₂ u * φ (h * u) ∂μ) = ∫ u, f₂ u * φ (h * k.val * u) ∂μ := by
      rw [← integral_mul_left_eq_self (μ := μ) (fun u => f₂ u * φ (h * u)) k.val]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hbi := hf₂bi k 1 u
      simp only [Subgroup.coe_one, mul_one] at hbi
      dsimp only
      rw [hbi, mul_assoc]
    let H : bkRayleighCompactSubgroup × BKSpinGroup → ℝ := fun p => f₂ p.2 * φ (h * p.1.val * p.2)
    have hHc : Continuous H :=
      (hf₂c.comp continuous_snd).mul (hφc.comp
        (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_snd)))
    have hHk : HasCompactSupport H := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hf₂k) fun p hp => ?_
      refine ⟨Set.mem_univ _, ?_⟩
      by_contra hnot
      exact hp (by simp [H, image_eq_zero_of_notMem_tsupport hnot])
    have hHint : Integrable H (μK.prod μ) := hHc.integrable_of_hasCompactSupport hHk
    calc (∫ u, f₂ u * φ (h * u) ∂μ)
        = ∫ _ : bkRayleighCompactSubgroup, (∫ u, f₂ u * φ (h * u) ∂μ) ∂μK := by simp
      _ = ∫ k : bkRayleighCompactSubgroup, (∫ u, H (k, u) ∂μ) ∂μK :=
          integral_congr_ae (Filter.Eventually.of_forall hk_eq)
      _ = ∫ u, (∫ k : bkRayleighCompactSubgroup, H (k, u) ∂μK) ∂μ :=
          integral_integral_swap hHint
      _ = ∫ u, f₂ u * (φ h * φ u) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          dsimp [H]
          rw [integral_const_mul, hφ_mult]
      _ = φ h * ∫ u, f₂ u * φ u ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)
  rw [hstep1]
  simp_rw [hinner, hf₁i]
  calc (∫ h, f₁ h * (φ h * ∫ u, f₂ u * φ u ∂μ) ∂μ)
      = ∫ h, (f₁ h * φ h) * (∫ u, f₂ u * φ u ∂μ) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun h => by ring)
    _ = (∫ h, f₁ h * φ h ∂μ) * (∫ u, f₂ u * φ u ∂μ) := integral_mul_const _ _

/-- Exact evaluation of the bump-Laplacian test kernel against `bkSphericalCoefficient s`. -/
theorem bkBumpTestKernel_spherical_integral_eq
    (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s ε : ℝ} (hs : 1 < s) :
    (∫ g, (bkBumpTestKernel μ s ε g : ℂ) * bkSphericalCoefficient s g ∂μ).re =
      -ε * (∫ g, bkBumpPsi g * (bkSphericalCoefficient s g).re ∂μ) ^ 2 := by
  have hre : (∫ g, (bkBumpTestKernel μ s ε g : ℂ) * bkSphericalCoefficient s g ∂μ).re =
      ∫ g, bkBumpTestKernel μ s ε g * (bkSphericalCoefficient s g).re ∂μ := by
    change Complex.reCLM (∫ g, (bkBumpTestKernel μ s ε g : ℂ) * bkSphericalCoefficient s g ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm (bkBumpTestKernel_spherical_integrable μ hs.ne' ε)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [Complex.mul_re, bkSphericalCoefficient_im]
  rw [hre]
  let f₂ (g : BKSpinGroup) : ℝ := bkBumpLapPsi g - (s * (2 - s) + ε) * bkBumpPsi g
  have hf₂c : Continuous f₂ :=
    bkBumpLapPsi_continuous.sub (continuous_const.mul bkBumpPsi_continuous)
  have hf₂k : HasCompactSupport f₂ := bkBumpLapPsi_compact.sub bkBumpPsi_compact.mul_left
  have hf₂bi (k l : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
      f₂ (k.val * g * l.val) = f₂ g := by
    simp only [f₂, bkBumpLapPsi_biinvariant, bkBumpPsi_biinvariant]
  have hconv := bk_biinvariant_conv_spherical μ hs.ne'
    bkBumpPsi_continuous bkBumpPsi_compact bkBumpPsi_inv hf₂c hf₂k hf₂bi
  change (∫ g, (∫ h, bkBumpPsi h⁻¹ * f₂ (h⁻¹ * g) ∂μ) * (bkSphericalCoefficient s g).re ∂μ) = _
  rw [hconv]
  have hφc : Continuous (fun g => (bkSphericalCoefficient s g).re) :=
    Complex.continuous_re.comp (bkSphericalCoefficient_continuous hs.ne')
  have hI1 : Integrable (fun g => bkBumpLapPsi g * (bkSphericalCoefficient s g).re) μ :=
    (bkBumpLapPsi_continuous.mul hφc).integrable_of_hasCompactSupport bkBumpLapPsi_compact.mul_right
  have hI2 : Integrable (fun g => (s * (2 - s) + ε) * (bkBumpPsi g * (bkSphericalCoefficient s g).re)) μ :=
    (continuous_const.mul (bkBumpPsi_continuous.mul hφc)).integrable_of_hasCompactSupport
      bkBumpPsi_compact.mul_right.mul_left
  have hsplit : (∫ g, f₂ g * (bkSphericalCoefficient s g).re ∂μ) =
      (∫ g, bkBumpLapPsi g * (bkSphericalCoefficient s g).re ∂μ) -
        (s * (2 - s) + ε) * (∫ g, bkBumpPsi g * (bkSphericalCoefficient s g).re ∂μ) := by
    have hpt (g : BKSpinGroup) :
        f₂ g * (bkSphericalCoefficient s g).re =
          bkBumpLapPsi g * (bkSphericalCoefficient s g).re -
            (s * (2 - s) + ε) * (bkBumpPsi g * (bkSphericalCoefficient s g).re) := by
      dsimp [f₂]; ring
    simp_rw [hpt]
    rw [integral_sub hI1 hI2, integral_const_mul]
  rw [hsplit, bkBumpLapPsi_spherical_integral μ hs.ne']
  ring

/-- Strict negativity of the bump-Laplacian test kernel against `bkSphericalCoefficient s`
for every `1 < s` and `ε > 0`. -/
theorem bkBumpTestKernel_spherical_integral_neg
    (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {s ε : ℝ} (hs : 1 < s) (hε : 0 < ε) :
    (∫ g, (bkBumpTestKernel μ s ε g : ℂ) * bkSphericalCoefficient s g ∂μ).re < 0 := by
  rw [bkBumpTestKernel_spherical_integral_eq μ hs]
  have hpos := bkBumpPsi_spherical_integral_pos μ hs
  nlinarith [sq_pos_of_pos hpos]

end Kontorovich.ApollonianLocalGlobal
