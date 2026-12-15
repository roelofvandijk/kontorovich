module
import Kontorovich.ApollonianLocalGlobal.MixingDecay
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Kontorovich.ApollonianLocalGlobal.BisectorJacobian
public import Kontorovich.ApollonianLocalGlobal.BisectorGround
public import Kontorovich.ApollonianLocalGlobal.BisectorSphereAverage

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
public import Kontorovich.ApollonianLocalGlobal.SpinBoundaryData
public import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
import Kontorovich.ApollonianLocalGlobal.BisectorCountMain
import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
import Kontorovich.ApollonianLocalGlobal.SphericalExclusion
import Kontorovich.ApollonianLocalGlobal.GroundStateTransfer
import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
import Kontorovich.ApollonianLocalGlobal.GapBaseGeometry
import Kontorovich.ApollonianLocalGlobal.GroundNormalization
import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
import Kontorovich.ApollonianLocalGlobal.PSDivergence
import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.SpinCapMass
import Kontorovich.ApollonianLocalGlobal.SpinFubini
import Kontorovich.ApollonianLocalGlobal.SpinHaar
import Kontorovich.ApollonianLocalGlobal.SpinHyperbolic
import Kontorovich.ApollonianLocalGlobal.SpinLevelCoeff
import Kontorovich.ApollonianLocalGlobal.SpinScalar
import Kontorovich.ApollonianLocalGlobal.SpinSmoothPair
import Kontorovich.ApollonianLocalGlobal.SpinVolume
import Kontorovich.Vendored.DZ.HarmonicAnalysis.Fourier.Sphere.PolynomialFunkHecke
import Kontorovich.Vendored.DZ.HarmonicAnalysis.Fourier.SphericalHarmonics.LegendreBeta
import Kontorovich.Vendored.DZ.MeasureTheory.Sphere.HeightDistribution
import Kontorovich.Vendored.DZ.MeasureTheory.StereographicProjection.MeasureTransport
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Compact.Haar

/-! BK (4.10). Radial integration and the mixing error at level one.

The right cap in `bisectorBall` is imposed on the forward endpoint of the inverse.
In Euler coordinates this reflects the right singular direction once. The count in
`BisectorResult` combines the mixing estimate with the ground-state contribution. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix
open scoped Topology
open Kontorovich.Vendored.DZ.ComplexFractionalInverse.RawSphereProjection

local instance bcrBorelSpin : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance bcrCompactSphere : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance bcrCompactK : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
local instance bcrSecondCountableSpin : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance bcrLocallyCompactSpin : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
local instance bcrSecondCountableK : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-! ### Section 1: Sphere/K Haar measures, `ν` uniqueness, ground state, and level-1 mixing gap -/

private def bcrKHaar : Measure bkRayleighCompactSubgroup :=
  letI : CompactSpace bkRayleighCompactSubgroup := bcrCompactK
  TauCeti.haarProb bkRayleighCompactSubgroup
private instance : IsProbabilityMeasure bcrKHaar :=
  letI : CompactSpace bkRayleighCompactSubgroup := bcrCompactK
  TauCeti.isProbabilityMeasure_haarProb _
private instance : bcrKHaar.IsHaarMeasure :=
  letI : CompactSpace bkRayleighCompactSubgroup := bcrCompactK
  TauCeti.isHaarMeasure_haarProb _
private instance : bcrKHaar.IsMulRightInvariant :=
  letI : CompactSpace bkRayleighCompactSubgroup := bcrCompactK
  TauCeti.isMulRightInvariant_haarProb _
private instance : bcrKHaar.IsInvInvariant :=
  letI : CompactSpace bkRayleighCompactSubgroup := bcrCompactK
  TauCeti.isInvInvariant_haarProb _

private lemma bcr_ps_unique (A : BisectorCartan) (δ : ℝ)
    (ν ν' : Measure BisectorSphere) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hν' : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν') :
    ν = ν' := by
  have hnb : (nhdsWithin δ (Set.Ioi δ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (hν f.toContinuousMap) (hν' f.toContinuousMap)

private lemma bcr_level_one_spectral_data (A : BisectorCartan) (δ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν) :
    boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν ∧
    bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral δ ν) ∧
    ∃ (c₀ : ℝ), 0 < c₀ ∧
      let φ : BKH3Coordinates → ℝ := c₀ • psPoissonIntegral δ ν
      ContDiffOn ℝ ∞ φ bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) ∧
      ∃ Θ C_mix : ℝ, 1 < Θ ∧ Θ < δ ∧ 0 < C_mix ∧
        ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
          (ρ : BKUnitaryAction V), BKQuotientGroundComplement 1 (h3BaseDomain 1) φ ρ →
          ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
            ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
              C_mix * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  obtain ⟨M, ν', hprob', hν', hM, hglobal, _⟩ :=
    spin_boundary_probability_and_cap_bound A δ hδ hδ₁ hδ₂
  let _ : IsProbabilityMeasure ν' := hprob'
  have heq : ν = ν' := bcr_ps_unique A δ ν ν' hν hν'
  subst heq
  obtain ⟨Ccap, κcap, hκcap, _, hcap⟩ := spin_cap_of_global_measure ν δ M hδ₁ hδ₂ hM hglobal
  have hδpos : 0 < δ := zero_lt_one.trans hδ₁
  have hdiv : ¬ Summable (fun g : bkAppendixH3Subgroup 1 => Real.exp (-δ * A.radial g.val)) :=
    ps_divergence_of_cap (bkAppendixH3Subgroup 1) A hδ hδpos hν hκcap hcap
  have hnb : (nhdsWithin δ (Set.Ioi δ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hconf : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν := by
    have h := boundary_cluster_conformal_integral (bkAppendixH3Subgroup 1) A (spin_height_finite 1)
      (hδ ▸ hδpos) (hδ ▸ hdiv) le_rfl ν (hδ ▸ hν)
    exact hδ.symm ▸ h
  have hinv : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral δ ν) :=
    ps_invariant_of_orbital_limit (bkAppendixH3Subgroup 1) A (spin_height_finite 1) hδ hδpos hdiv
      le_rfl hν
  let D₁ := h3BaseDomain 1
  have hD₁ := h3BaseDomain_fundamental 1
  have hL2 : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) D₁ :=
    patterson_sullivan_square_integrable A δ hδ hδ₁ hδ₂ ν hν hκcap hcap D₁ hD₁
  have hpos : ∀ z ∈ bkH3, 0 < psPoissonIntegral δ ν z :=
    fun _ hz => ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero ν) hz
  have hnorm_pos : 0 < bkH3ScalarProduct D₁ (psPoissonIntegral δ ν) (psPoissonIntegral δ ν) := by
    obtain ⟨φ₀, _, _, _, hφ₀norm, _⟩ := normalize_h3_ground (spin_height_finite 1) hD₁
      (psPoissonIntegral δ ν) (ps_poisson_integral_smooth δ ν) hinv hpos hL2
      (fun _ hz => ps_poisson_integral_laplace δ ν hz)
    by_contra! hle
    have hnn : 0 ≤ bkH3ScalarProduct D₁ (psPoissonIntegral δ ν) (psPoissonIntegral δ ν) :=
      setIntegral_nonneg hD₁.1 fun z hz =>
        div_nonneg (mul_self_nonneg _) (pow_pos (hD₁.2.1 hz) 3).le
    have hz0 : bkH3ScalarProduct D₁ (psPoissonIntegral δ ν) (psPoissonIntegral δ ν) = 0 :=
      le_antisymm hle hnn
    have hae : (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) =ᵐ[volume.restrict D₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hD₁.1] with z hz
            exact div_nonneg (mul_self_nonneg _) (pow_pos (hD₁.2.1 hz) 3).le) hL2).mp hz0
    have hDpos : 0 < volume D₁ := by
      by_contra! h0
      have : volume.restrict D₁ = 0 := Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp h0)
      unfold bkH3ScalarProduct at hφ₀norm
      rw [this, integral_zero_measure] at hφ₀norm
      norm_num at hφ₀norm
    have hne : (volume.restrict D₁) ≠ 0 := fun h => hDpos.ne' (by
      simpa [Measure.restrict_apply hD₁.1] using congrArg (fun m : Measure BKH3Coordinates => m D₁) h)
    let _ : NeZero (volume.restrict D₁) := ⟨hne⟩
    obtain ⟨z, hz, h0⟩ := ((ae_restrict_mem hD₁.1).and hae).exists
    exact (div_pos (mul_pos (hpos z (hD₁.2.1 hz)) (hpos z (hD₁.2.1 hz)))
      (pow_pos (hD₁.2.1 hz) 3)).ne' h0
  let c₀ : ℝ := (Real.sqrt (bkH3ScalarProduct D₁ (psPoissonIntegral δ ν) (psPoissonIntegral δ ν)))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  let φ : BKH3Coordinates → ℝ := c₀ • psPoissonIntegral δ ν
  have hφ_sm : ContDiffOn ℝ ∞ φ bkH3 := contDiffOn_const.smul (ps_poisson_integral_smooth δ ν)
  have hφ_inv : bkH3Invariant (bkAppendixH3Subgroup 1) φ := fun g z hz => by
    simp only [φ, Pi.smul_apply, hinv g z hz]
  have hφ_pos : ∀ z ∈ bkH3, 0 < φ z := fun z hz => mul_pos hc₀ (hpos z hz)
  have hφ_norm : bkH3ScalarProduct D₁ φ φ = 1 := by
    have heq (z : BKH3Coordinates) : φ z * φ z / z.2 ^ 3 =
        c₀ ^ 2 * (psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) := by
      simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
    simp only [bkH3ScalarProduct, heq, integral_const_mul]
    change c₀ ^ 2 * bkH3ScalarProduct D₁ (psPoissonIntegral δ ν) (psPoissonIntegral δ ν) = 1
    dsimp [c₀]; rw [inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hφ_eig : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z := by
    intro z hz
    have hpart (j : Fin 3) : bkH3Partial j φ = c₀ • bkH3Partial j (psPoissonIntegral δ ν) := by
      funext w; simp [bkH3Partial, φ, fderiv_const_smul_field]
    have hsmul : bkH3Laplace φ z = c₀ * bkH3Laplace (psPoissonIntegral δ ν) z := by
      simp only [bkH3Laplace, hpart, bkH3Partial, φ, fderiv_const_smul_field, Pi.smul_apply,
        smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
    rw [hsmul, ps_poisson_integral_laplace δ ν hz]; simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨η₁, hη₁, hgap₁⟩ := bkH3_level_one_base_gap δ hδ₁ hδ₂ D₁ hD₁ φ hφ_sm hφ_inv hφ_pos hφ_norm hφ_eig
  let d := min ((δ - 1) / 2) (η₁ / 4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  let τ := δ - d
  have hτ₁ : 1 < τ := by dsimp [τ, d]; linarith [min_le_left ((δ - 1) / 2) (η₁ / 4)]
  have hτδ : τ < δ := by dsimp [τ]; linarith
  let Θ := (τ + δ) / 2
  have hτΘ : τ < Θ := by dsimp [Θ]; linarith
  have hΘδ : Θ < δ := by dsimp [Θ]; linarith
  obtain ⟨C_mix, hCmix, hmix⟩ := bk_mixing_with_gap τ Θ hτ₁ hτΘ (hΘδ.trans hδ₂)
  refine ⟨hconf, hinv, c₀, hc₀, hφ_sm, hφ_inv, hφ_pos, hφ_norm, hφ_eig, Θ, C_mix,
    hτ₁.trans hτΘ, hΘδ, hCmix, fun {V} _ _ _ ρ model v w g hv hw => ?_⟩
  refine hmix ρ (fun s hs hs₂ hweak => ?_) v w g hv hw
  have hm : 0 < (s - τ) * (s + τ - 2) := mul_pos (sub_pos.mpr hs) (by linarith)
  have hp : 0 ≤ d * (4 - 2 * δ + d) := mul_nonneg hd.le (by linarith [min_le_left ((δ - 1) / 2) (η₁ / 4)])
  have hsep : s * (2 - s) < δ * (2 - δ) + η₁ := by
    have h1 : s * (2 - s) < τ * (2 - τ) := by nlinarith only [hm]
    have h2 : τ * (2 - τ) ≤ δ * (2 - δ) + 2 * d := by dsimp [τ]; nlinarith only [hp]
    linarith [min_le_right ((δ - 1) / 2) (η₁ / 4)]
  let ε := (δ * (2 - δ) + η₁ - s * (2 - s)) / 2
  obtain ⟨f, hf, hfi, hfL2, hfEn, hfOrth, hfNorm, hfUp⟩ :=
    bk_spherical_rayleigh_witness 1 D₁ φ hφ_sm ρ model s ε (hτ₁.trans hs) hs₂ (by dsimp [ε]; linarith) hweak
  have hlo := hgap₁ f hf hfi hfL2 hfEn hfOrth
  rw [hfNorm, mul_one] at hlo
  dsimp [ε] at hfUp; linarith

/-! ### Section 2: `KAK` radial Haar integration via `bkH3` polar coordinates -/

private lemma bcr_polar_slice_integral {T y : ℝ} (hy : 0 < y) {F : ℝ → ℝ} :
    (∫ w : ℂ, if (‖w‖ ^ 2 + y ^ 2) / y + 1 / y < T then F ((‖w‖ ^ 2 + y ^ 2) / y + 1 / y) else 0) =
      Real.pi * y * ∫ s in Ioo 2 T, if y + 1 / y < s then F s else 0 := by
  have hy2 : 2 ≤ y + 1 / y := by
    rw [show y + 1 / y = (y ^ 2 + 1) / y by field_simp [hy.ne'], le_div_iff₀ hy]
    nlinarith [sq_nonneg (y - 1)]
  let φ : ℝ → ℝ := fun r => r ^ 2 / y + (y + 1 / y)
  let g : ℝ → ℝ := fun r => if φ r < T then F (φ r) else 0
  have hrew (w : ℂ) : (‖w‖ ^ 2 + y ^ 2) / y + 1 / y = φ ‖w‖ := by
    dsimp [φ]; field_simp [hy.ne']; ring
  have hnorm (w : ℂ) : Real.sqrt (w.re ^ 2 + w.im ^ 2) = ‖w‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
  have hC : (∫ w : ℂ, if (‖w‖ ^ 2 + y ^ 2) / y + 1 / y < T
        then F ((‖w‖ ^ 2 + y ^ 2) / y + 1 / y) else 0) =
      ∫ p : ℝ × ℝ, g (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    have h1 := Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => g (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
    rw [← h1]
    congr 1; funext w
    simp only [Complex.measurableEquivRealProd_apply, hnorm, hrew]; rfl
  have hpol : (∫ p : ℝ × ℝ, g (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * g r := by
    rw [← integral_comp_polarCoord_symm]
    have hcon : ∫ p in polarCoord.target,
        p.1 • g (Real.sqrt ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (p.1 * g p.1) * (1 : ℝ) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      simp only [polarCoord_symm_apply, hsq, Real.sqrt_sq hr.le, smul_eq_mul, mul_one]
    rw [hcon, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun r => r * g r) (g := fun _ : ℝ => (1 : ℝ)),
      integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have himg : φ '' Ioi (0 : ℝ) = Ioi (y + 1 / y) := by
    ext s; constructor
    · rintro ⟨r, hr, rfl⟩
      exact lt_add_of_pos_left _ (div_pos (sq_pos_of_pos hr) hy)
    · intro hs
      refine ⟨Real.sqrt (y * (s - (y + 1 / y))), Real.sqrt_pos.mpr (mul_pos hy (sub_pos.mpr hs)), ?_⟩
      dsimp [φ]
      rw [Real.sq_sqrt (mul_pos hy (sub_pos.mpr hs)).le]
      field_simp [hy.ne']; ring
  have hsub : (∫ s in Ioi (y + 1 / y), if s < T then F s else 0) =
      (2 / y) * ∫ r in Ioi (0 : ℝ), r * g r := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f' := fun r => 2 * r / y)
      (fun r _ => by
        have h1 := ((hasDerivAt_pow 2 r).div_const y).add_const (y + 1 / y)
        simpa [φ] using h1.hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ heq => by
        dsimp [φ] at heq
        have hsq : r₁ ^ 2 = r₂ ^ 2 := by
          have : r₁ ^ 2 / y = r₂ ^ 2 / y := by linarith
          exact (div_left_inj₀ hy.ne').mp this
        nlinarith [Set.mem_Ioi.mp hr₁, Set.mem_Ioi.mp hr₂])]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    rw [abs_of_pos (div_pos (by linarith) hy), smul_eq_mul]
    dsimp [g]; ring
  have hmatch : (∫ s in Ioi (y + 1 / y), if s < T then F s else 0) =
      ∫ s in Ioo 2 T, if y + 1 / y < s then F s else 0 := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1; funext s
    by_cases h1 : y + 1 / y < s <;> by_cases h2 : s < T
    · have h3 : 2 < s := lt_of_le_of_lt hy2 h1
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h1, h2, h3, and_self, ↓reduceIte]
    · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h1, h2, and_false, ↓reduceIte]
    · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h1, ↓reduceIte, ite_self]
    · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h1, h2, and_false, ↓reduceIte]
  rw [hC, hpol, ← hmatch, hsub]
  field_simp [hy.ne']

private lemma bcr_y_inv_sq_integral {s : ℝ} (hs : 2 < s) :
    (∫ y in {y : ℝ | 0 < y ∧ y + 1 / y < s}, (1 : ℝ) / y ^ 2) = Real.sqrt (s ^ 2 - 4) := by
  have hdisc : 0 < s ^ 2 - 4 := by nlinarith
  let r := Real.sqrt (s ^ 2 - 4)
  have hr : 0 < r := Real.sqrt_pos.mpr hdisc
  have hr2 : r ^ 2 = s ^ 2 - 4 := Real.sq_sqrt hdisc.le
  let ym := (s - r) / 2
  let yp := (s + r) / 2
  have hym_yp : ym * yp = 1 := by dsimp [ym, yp]; nlinarith [hr2]
  have hym_pos : 0 < ym := by
    have : r < s := by nlinarith [hr, hr2]
    dsimp [ym]; linarith
  have hlt_m : ym < yp := by dsimp [ym, yp]; linarith
  have hset : {y : ℝ | 0 < y ∧ y + 1 / y < s} = Ioo ym yp := by
    ext y; constructor
    · rintro ⟨hy0, hlt⟩
      have hq : y ^ 2 - s * y + 1 < 0 := by
        have := (div_lt_iff₀ hy0).mp (by rwa [show y + 1 / y = (y ^ 2 + 1) / y by field_simp [hy0.ne']] at hlt)
        linarith
      have hfac : (y - ym) * (y - yp) = y ^ 2 - s * y + 1 := by dsimp [ym, yp]; nlinarith [hr2]
      have hneg : (y - ym) * (y - yp) < 0 := hfac.symm ▸ hq
      constructor <;> by_contra! h <;> nlinarith [hlt_m]
    · rintro ⟨h1, h2⟩
      have hy0 : 0 < y := hym_pos.trans h1
      refine ⟨hy0, ?_⟩
      have hfac : (y - ym) * (y - yp) = y ^ 2 - s * y + 1 := by dsimp [ym, yp]; nlinarith [hr2]
      have hneg : (y - ym) * (y - yp) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr h1) (sub_neg.mpr h2)
      rw [show y + 1 / y = (y ^ 2 + 1) / y by field_simp [hy0.ne'], div_lt_iff₀ hy0]
      linarith
  rw [hset, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt_m.le]
  have hftc : (∫ y in ym..yp, (1 : ℝ) / y ^ 2) = (-yp⁻¹) - (-ym⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -y⁻¹)
    · intro y hy
      have hy0 : y ≠ 0 := by rw [uIcc_of_le hlt_m.le] at hy; linarith [hy.1, hym_pos]
      have hd := (hasDerivAt_inv hy0).neg
      convert hd using 1; ring
    · exact (ContinuousOn.div continuousOn_const (continuousOn_pow 2) fun y hy => by
        rw [uIcc_of_le hlt_m.le] at hy; exact pow_ne_zero 2 (by linarith [hy.1, hym_pos])).intervalIntegrable
  rw [hftc, inv_eq_of_mul_eq_one_right hym_yp, inv_eq_of_mul_eq_one_left hym_yp]
  dsimp [ym, yp, r]; ring

private lemma bcr_h3_radial_integral {T : ℝ} (hT : 2 < T) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 2 T)) :
    (∫ z in {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z < T},
        F (h3Height z) / z.2 ^ 3) =
      Real.pi * ∫ s in Ioo 2 T, F s * Real.sqrt (s ^ 2 - 4) := by
  let S : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ h3Height z < T}
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hh_meas : Measurable h3Height := by unfold h3Height; fun_prop
  have hS_meas : MeasurableSet S := ho.measurableSet.inter (hh_meas measurableSet_Iio)
  have hS_sub : S ⊆ {w : ℂ | ‖w‖ ≤ T} ×ˢ Icc T⁻¹ T := by
    rintro ⟨w, y⟩ ⟨hy, hlt⟩
    have hy0 : 0 < y := hy
    have h1 : ‖w‖ ^ 2 + y ^ 2 + 1 < T * y := by
      unfold h3Height at hlt
      rw [← add_div, div_lt_iff₀ hy0] at hlt; linarith
    have hy_lt : y < T := by nlinarith [sq_nonneg ‖w‖]
    have hy_gt : T⁻¹ < y := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
    refine ⟨?_, hy_gt.le, hy_lt.le⟩
    show ‖w‖ ≤ T
    nlinarith [norm_nonneg w, sq_nonneg y]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM 2 ⟨le_rfl, hT.le⟩)
  have hh_ge2 (z : BKH3Coordinates) (hy : 0 < z.2) : 2 ≤ h3Height z := by
    unfold h3Height; rw [← add_div, le_div_iff₀ hy]; nlinarith [sq_nonneg ‖z.1‖, sq_nonneg (z.2 - 1)]
  have hbox_fin : volume ({w : ℂ | ‖w‖ ≤ T} ×ˢ Icc T⁻¹ T) < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have : {w : ℂ | ‖w‖ ≤ T} = Metric.closedBall (0 : ℂ) T := by ext w; simp [Metric.mem_closedBall]
    rw [this]; exact ProperSpace.isCompact_closedBall (0 : ℂ) T |>.measure_lt_top
  have hF_cont_S : ContinuousOn (fun z : BKH3Coordinates => F (h3Height z) / z.2 ^ 3) S := by
    have hh_c : ContinuousOn h3Height S := by
      unfold h3Height
      refine ContinuousOn.add ?_ (continuousOn_const.div continuousOn_snd fun z hz => (show 0 < z.2 from hz.1).ne')
      exact ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2)).continuousOn.div
        continuousOn_snd fun z hz => (show 0 < z.2 from hz.1).ne'
    exact (hF.comp hh_c fun z hz => ⟨hh_ge2 z hz.1, hz.2.le⟩).div (continuousOn_snd.pow 3)
      fun z hz => pow_ne_zero 3 (show 0 < z.2 from hz.1).ne'
  have hint_S : Integrable (S.indicator fun z : BKH3Coordinates => F (h3Height z) / z.2 ^ 3) volume := by
    have hbox_int : Integrable (({w : ℂ | ‖w‖ ≤ T} ×ˢ Icc T⁻¹ T).indicator fun _ => M * T ^ 3) volume :=
      (integrableOn_const (hs := hbox_fin.ne)).integrable_indicator
        ((isClosed_le continuous_norm continuous_const).measurableSet.prod measurableSet_Icc)
    refine Integrable.mono' hbox_int
      ((aestronglyMeasurable_indicator_iff hS_meas).mpr (hF_cont_S.aestronglyMeasurable hS_meas)) ?_
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hS_sub hz)]
      have hy0 : 0 < z.2 := hz.1
      have hyt : T⁻¹ ≤ z.2 := (hS_sub hz).2.1
      have hinv : z.2⁻¹ ≤ T := by rw [inv_le_comm₀ hy0 (by linarith)]; exact hyt
      rw [norm_div, norm_pow, Real.norm_of_nonneg hy0.le, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul (hM _ ⟨hh_ge2 z hy0, hz.2.le⟩) (pow_le_pow_left₀ (by positivity) hinv 3)
        (by positivity) hMnn
    · rw [Set.indicator_of_notMem hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  let H : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ p.1 + 1 / p.1 < p.2 then F p.2 / p.1 ^ 2 else 0
  have hinner (y : ℝ) : (∫ w : ℂ, S.indicator (fun z => F (h3Height z) / z.2 ^ 3) (w, y)) =
      Real.pi * ∫ s in Ioo 2 T, H (y, s) := by
    by_cases hy0 : 0 < y
    · have heq : (fun w : ℂ => S.indicator (fun z => F (h3Height z) / z.2 ^ 3) (w, y)) =
          fun w => (1 / y ^ 3) * (if (‖w‖ ^ 2 + y ^ 2) / y + 1 / y < T
            then F ((‖w‖ ^ 2 + y ^ 2) / y + 1 / y) else 0) := by
        funext w
        by_cases hlt : (‖w‖ ^ 2 + y ^ 2) / y + 1 / y < T
        · have hm : (w, y) ∈ S := ⟨hy0, hlt⟩
          rw [Set.indicator_of_mem hm]; simp only [hlt, ↓reduceIte]
          change F ((‖w‖ ^ 2 + y ^ 2) / y + 1 / y) / y ^ 3 = _
          ring
        · have hm : (w, y) ∉ S := fun h => hlt h.2
          rw [Set.indicator_of_notMem hm]; simp only [hlt, ↓reduceIte, mul_zero]
      rw [heq, integral_const_mul, bcr_polar_slice_integral hy0]
      rw [show (1 / y ^ 3) * (Real.pi * y * ∫ s in Ioo 2 T, if y + 1 / y < s then F s else 0) =
          Real.pi * ((1 / y ^ 2) * ∫ s in Ioo 2 T, if y + 1 / y < s then F s else 0) by
        field_simp [hy0.ne'], ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
      dsimp [H]; by_cases hs : y + 1 / y < s <;> simp [hy0, div_eq_inv_mul]
    · have h0 : (fun w : ℂ => S.indicator (fun z => F (h3Height z) / z.2 ^ 3) (w, y)) = 0 := by
        funext w; exact Set.indicator_of_notMem (fun (h : (w, y) ∈ S) => hy0 h.1) _
      have h0' : ∀ s, H (y, s) = 0 := fun s => by dsimp [H]; simp [hy0]
      simp [h0, h0']
  have hA_open : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 + 1 / p.1 < p.2} := by
    have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 + 1 / p.1 - p.2) {p | 0 < p.1} :=
      (continuousOn_fst.add (continuousOn_const.div continuousOn_fst fun p hp => ne_of_gt hp)).sub continuousOn_snd
    have h2 := hc.isOpen_inter_preimage h1 (isOpen_Iio (a := (0 : ℝ)))
    convert h2 using 1; ext p; simp
  have hH_int : Integrable H ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioo 2 T))) := by
    let A : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 + 1 / p.1 < p.2}
    let μP : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioo 2 T))
    have hmem : ∀ᵐ p ∂μP, p ∈ (univ : Set ℝ) ×ˢ Ioo 2 T := by
      rw [ae_iff]
      change μP ((univ : Set ℝ) ×ˢ Ioo 2 T)ᶜ = 0
      have hcompl : ((univ : Set ℝ) ×ˢ Ioo 2 T)ᶜ = (univ : Set ℝ) ×ˢ (Ioo 2 T)ᶜ := by ext p; simp
      rw [hcompl, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self,
        measure_empty, mul_zero]
    have hH_eq : H = A.indicator (fun p => F p.2 / p.1 ^ 2) := by
      funext p
      by_cases hp : p ∈ A
      · rw [Set.indicator_of_mem hp]; dsimp [H]; simp only [show 0 < p.1 ∧ p.1 + 1 / p.1 < p.2 from hp, and_self, ↓reduceIte]
      · rw [Set.indicator_of_notMem hp]; dsimp [H]; simp only [show ¬(0 < p.1 ∧ p.1 + 1 / p.1 < p.2) from hp, ↓reduceIte]
    have hH_meas : AEStronglyMeasurable H μP := by
      rw [hH_eq]
      have hcont : ContinuousOn (fun p : ℝ × ℝ => F p.2 / p.1 ^ 2) (A ∩ ((univ : Set ℝ) ×ˢ Ioo 2 T)) :=
        (hF.comp continuousOn_snd fun p (hp : p ∈ A ∩ ((univ : Set ℝ) ×ˢ Ioo 2 T)) => Ioo_subset_Icc_self hp.2.2).div
          (continuousOn_fst.pow 2) fun p (hp : p ∈ A ∩ ((univ : Set ℝ) ×ˢ Ioo 2 T)) => pow_ne_zero 2 hp.1.1.ne'
      have hAI_meas : MeasurableSet (A ∩ ((univ : Set ℝ) ×ˢ Ioo 2 T)) :=
        hA_open.measurableSet.inter (MeasurableSet.univ.prod measurableSet_Ioo)
      have hae : A.indicator (fun p => F p.2 / p.1 ^ 2) =ᵐ[μP]
          (A ∩ ((univ : Set ℝ) ×ˢ Ioo 2 T)).indicator (fun p => F p.2 / p.1 ^ 2) := by
        filter_upwards [hmem] with p hp
        by_cases hpa : p ∈ A <;> simp [hpa, hp]
      exact ((aestronglyMeasurable_indicator_iff hAI_meas).mpr (hcont.aestronglyMeasurable hAI_meas)).congr hae.symm
    have hbox2_fin : μP (Icc T⁻¹ T ×ˢ Ioo 2 T) < (∞ : ℝ≥0∞) := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, inter_self,
        Real.volume_Icc, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hbox2_int : Integrable ((Icc T⁻¹ T ×ˢ Ioo 2 T).indicator fun _ => M * T ^ 2) μP :=
      (integrableOn_const (hs := hbox2_fin.ne)).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Ioo)
    refine Integrable.mono' hbox2_int hH_meas ?_
    filter_upwards [hmem] with p hp
    by_cases hpa : p ∈ A
    · have hy0 : 0 < p.1 := hpa.1
      have hlt : p.1 + 1 / p.1 < T := hpa.2.trans hp.2.2
      have h1 : p.1 ^ 2 + 1 < T * p.1 := by
        rwa [show p.1 + 1 / p.1 = (p.1 ^ 2 + 1) / p.1 by field_simp [hy0.ne'], div_lt_iff₀ hy0] at hlt
      have hy_lt : p.1 < T := by nlinarith [sq_nonneg p.1]
      have hy_gt : T⁻¹ < p.1 := by rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; nlinarith [sq_nonneg p.1]
      have hinv : p.1⁻¹ ≤ T := by rw [inv_le_comm₀ hy0 (by linarith)]; exact hy_gt.le
      rw [show H p = F p.2 / p.1 ^ 2 by dsimp [H]; simp only [show 0 < p.1 ∧ p.1 + 1 / p.1 < p.2 from hpa, and_self, ↓reduceIte]]
      rw [Set.indicator_of_mem (show p ∈ Icc T⁻¹ T ×ˢ Ioo 2 T from ⟨⟨hy_gt.le, hy_lt.le⟩, hp.2⟩)]
      rw [norm_div, norm_pow, Real.norm_of_nonneg hy0.le, div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul (hM _ (Ioo_subset_Icc_self hp.2)) (pow_le_pow_left₀ (by positivity) hinv 2)
        (by positivity) hMnn
    · rw [show H p = 0 by dsimp [H]; simp only [show ¬(0 < p.1 ∧ p.1 + 1 / p.1 < p.2) from hpa, ↓reduceIte], norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  rw [← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod_symm _ hint_S]
  simp_rw [hinner, integral_const_mul]
  rw [integral_integral_swap hH_int]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have heq : (fun y => H (y, s)) = ({y : ℝ | 0 < y ∧ y + 1 / y < s}).indicator (fun y => F s * (1 / y ^ 2)) := by
    funext y
    by_cases hy : 0 < y ∧ y + 1 / y < s
    · rw [Set.indicator_of_mem hy]; dsimp [H]; simp only [hy, and_self, ↓reduceIte]; ring
    · rw [Set.indicator_of_notMem hy]; dsimp [H]; simp only [hy, ↓reduceIte]
  have hms : MeasurableSet {y : ℝ | 0 < y ∧ y + 1 / y < s} := by
    have h1 : IsOpen {y : ℝ | 0 < y} := isOpen_lt continuous_const continuous_id
    have hc : ContinuousOn (fun y : ℝ => y + 1 / y) {y | 0 < y} :=
      continuousOn_id.add (continuousOn_const.div continuousOn_id fun y hy => ne_of_gt hy)
    exact (hc.isOpen_inter_preimage h1 (isOpen_Iio (a := s))).measurableSet
  rw [heq, integral_indicator hms, integral_const_mul, bcr_y_inv_sq_integral hs.1]

private lemma bcr_haar_radial_integral (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ cH : ℝ, 0 < cH ∧ ∀ {T : ℝ}, 2 < T → ∀ {F : ℝ → ℂ}, ContinuousOn F (Icc 2 T) →
      (∫ g in {g : BKSpinGroup | 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T},
        F (bisectorFrobeniusSq g) ∂μ) =
      (cH : ℂ) * ∫ s in Ioo 2 T, F s * (Real.sqrt (s ^ 2 - 4) : ℂ) := by
  obtain ⟨c, hc0, hctop, hdens⟩ := spinFoot_density μ
  refine ⟨c.toReal * Real.pi, mul_pos (ENNReal.toReal_pos hc0.ne' hctop.ne) Real.pi_pos, ?_⟩
  intro T hT F hF
  let Q : Set BKSpinGroup := {g | 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T}
  have hfoot_meas : Measurable spinFoot := measurable_subtype_coe.comp spinFootPoint_measurable
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hh_meas : Measurable h3Height := by unfold h3Height; fun_prop
  let S_open : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ 2 < h3Height z ∧ h3Height z < T}
  let S_all : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ h3Height z < T}
  have hh_c : ContinuousOn h3Height bkH3 := by
    unfold h3Height
    refine ContinuousOn.add ?_ (continuousOn_const.div continuousOn_snd fun z hz => (show 0 < z.2 from hz).ne')
    exact ((continuous_norm.comp continuous_fst).pow 2 |>.add (continuous_snd.pow 2)).continuousOn.div
      continuousOn_snd fun z hz => (show 0 < z.2 from hz).ne'
  have hSo_open : IsOpen S_open := by
    have h1 := hh_c.isOpen_inter_preimage ho (isOpen_Ioo (a := 2) (b := T))
    convert h1 using 1; ext z; simp only [S_open, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
      Set.mem_ofPred_eq]
  have hSo_meas : MeasurableSet S_open := hSo_open.measurableSet
  have hSa_meas : MeasurableSet S_all := ho.measurableSet.inter (hh_meas measurableSet_Iio)
  have hpre : spinFoot ⁻¹' S_open = Q := by
    ext g
    simp only [Set.mem_preimage, S_open, Q, Set.mem_ofPred_eq, spinFoot_mem, true_and]
    change 2 < h3Height (bkH3Act g (0, 1)) ∧ h3Height (bkH3Act g (0, 1)) < T ↔ _
    rw [← spin_origin_height g]
  have hQ_meas : MeasurableSet Q := hpre ▸ hfoot_meas hSo_meas
  have hdiff_null : volume (S_all \ S_open) = 0 := by
    have hpt : volume ({((0 : ℂ), (1 : ℝ))} : Set BKH3Coordinates) = 0 := by
      rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
      simp
    refine measure_mono_null (t := {((0 : ℂ), (1 : ℝ))}) ?_ hpt
    rintro ⟨w, y⟩ ⟨⟨hy, hlt⟩, hno⟩
    have hy0 : 0 < y := hy
    have hge : 2 ≤ h3Height (w, y) := by
      unfold h3Height; rw [← add_div, le_div_iff₀ hy0]; nlinarith [sq_nonneg ‖w‖, sq_nonneg (y - 1)]
    have heq2 : h3Height (w, y) = 2 := le_antisymm (by by_contra! h; exact hno ⟨hy, h, hlt⟩) hge
    unfold h3Height at heq2
    rw [← add_div, div_eq_iff hy0.ne'] at heq2
    have hw : ‖w‖ = 0 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg (y - 1)]
    have hy1 : y = 1 := by nlinarith [sq_nonneg ‖w‖, sq_nonneg (y - 1)]
    exact Prod.ext (norm_eq_zero.mp hw) hy1
  have hae_S : S_open =ᵐ[volume] S_all := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z hz => by exfalso; exact hz.2 ⟨hz.1.1, hz.1.2.2⟩) measure_empty, hdiff_null⟩
  have hreal (G : ℝ → ℝ) (hG : ContinuousOn G (Icc 2 T)) :
      (∫ g in Q, G (bisectorFrobeniusSq g) ∂μ) =
        (c.toReal * Real.pi) * ∫ s in Ioo 2 T, G s * Real.sqrt (s ^ 2 - 4) := by
    have hcont_S : ContinuousOn (fun z : BKH3Coordinates => G (h3Height z)) S_open :=
      hG.comp (hh_c.mono fun z hz => hz.1) fun z hz => ⟨hz.2.1.le, hz.2.2.le⟩
    have hind_meas : AEStronglyMeasurable (S_open.indicator fun z => G (h3Height z)) (Measure.map spinFoot μ) :=
      (aestronglyMeasurable_indicator_iff hSo_meas).mpr (hcont_S.aestronglyMeasurable hSo_meas)
    have hcomp : (fun g => Q.indicator (fun g => G (bisectorFrobeniusSq g)) g) =
        fun g => S_open.indicator (fun z => G (h3Height z)) (spinFoot g) := by
      funext g
      rw [← hpre]
      by_cases hg : spinFoot g ∈ S_open
      · rw [Set.indicator_of_mem (show g ∈ spinFoot ⁻¹' S_open from hg), Set.indicator_of_mem hg]
        exact congrArg G (spin_origin_height g)
      · rw [Set.indicator_of_notMem (show g ∉ spinFoot ⁻¹' S_open from hg), Set.indicator_of_notMem hg]
    rw [← integral_indicator hQ_meas, hcomp, ← integral_map hfoot_meas.aemeasurable hind_meas,
      hdens, integral_smul_measure, smul_eq_mul,
      integral_indicator hSo_meas, Measure.restrict_restrict hSo_meas,
      show S_open ∩ bkH3 = S_open from inter_eq_left.mpr fun _ hz => hz.1,
      spinScalar, restrict_withDensity hSo_meas]
    have hdens_meas : Measurable spinDensity := by unfold spinDensity; fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (by filter_upwards [ae_restrict_mem hSo_meas] with z _; simp [spinDensity])]
    have hrew : (∫ z in S_open, (spinDensity z).toReal • G (h3Height z)) =
        ∫ z in S_all, G (h3Height z) / z.2 ^ 3 := by
      rw [setIntegral_congr_set hae_S]
      refine setIntegral_congr_fun hSa_meas fun z hz => ?_
      have hy0 : 0 < z.2 := hz.1
      simp only [spinDensity, smul_eq_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / z.2 ^ 3)]
      ring
    rw [hrew, bcr_h3_radial_integral hT hG]; ring
  have hQ_fin : μ Q < (∞ : ℝ≥0∞) := by
    rw [← hpre, ← Measure.map_apply hfoot_meas hSo_meas, hdens, smul_apply,
      Measure.restrict_apply hSo_meas, show S_open ∩ bkH3 = S_open from inter_eq_left.mpr fun _ hz => hz.1,
      spinScalar, withDensity_apply _ hSo_meas]
    refine ENNReal.mul_lt_top hctop ?_
    have hS_sub : S_open ⊆ {w : ℂ | ‖w‖ ≤ T} ×ˢ Icc T⁻¹ T := by
      rintro ⟨w, y⟩ ⟨hy, _, hlt⟩
      have hy0 : 0 < y := hy
      have h1 : ‖w‖ ^ 2 + y ^ 2 + 1 < T * y := by
        unfold h3Height at hlt; rw [← add_div, div_lt_iff₀ hy0] at hlt; linarith
      have hy_lt : y < T := by nlinarith [sq_nonneg ‖w‖]
      have hy_gt : T⁻¹ < y := by rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; nlinarith [sq_nonneg ‖w‖, sq_nonneg y]
      exact ⟨by show ‖w‖ ≤ T; nlinarith [norm_nonneg w, sq_nonneg y], hy_gt.le, hy_lt.le⟩
    refine lt_of_le_of_lt (setLIntegral_mono_ae (g := fun _ => ENNReal.ofReal (T ^ 3)) aemeasurable_const ?_) ?_
    · refine Filter.Eventually.of_forall fun z hz => ?_
      have hy0 : 0 < z.2 := hz.1
      have hinv : z.2⁻¹ ≤ T := by rw [inv_le_comm₀ hy0 (by linarith)]; exact (hS_sub hz).2.1
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) hinv 3
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (measure_mono hS_sub) ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      have : {w : ℂ | ‖w‖ ≤ T} = Metric.closedBall (0 : ℂ) T := by ext w; simp [Metric.mem_closedBall]
      rw [this]; exact ProperSpace.isCompact_closedBall (0 : ℂ) T |>.measure_lt_top
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hint_Q : IntegrableOn (fun g => F (bisectorFrobeniusSq g)) Q μ := by
    have hcont_Q : ContinuousOn (fun g => F (bisectorFrobeniusSq g)) Q :=
      hF.comp (by
        have hc : Continuous bisectorFrobeniusSq := by
          unfold bisectorFrobeniusSq; fun_prop
        exact hc.continuousOn) fun g hg => ⟨hg.1.le, hg.2.le⟩
    refine Integrable.mono' (integrableOn_const (C := M) (hs := hQ_fin.ne))
      (hcont_Q.aestronglyMeasurable hQ_meas) ?_
    filter_upwards [ae_restrict_mem hQ_meas] with g hg
    exact hM _ ⟨hg.1.le, hg.2.le⟩
  have hint_Ioo : IntegrableOn (fun s => F s * (Real.sqrt (s ^ 2 - 4) : ℂ)) (Ioo 2 T) := by
    have hcont : ContinuousOn (fun s => F s * (Real.sqrt (s ^ 2 - 4) : ℂ)) (Icc 2 T) :=
      hF.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_Q,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_Ioo]
    simpa [Complex.reCLM_apply] using hreal (fun s => (F s).re) (Complex.continuous_re.comp_continuousOn hF)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_Q,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_Ioo]
    simpa [Complex.imCLM_apply] using hreal (fun s => (F s).im) (Complex.continuous_im.comp_continuousOn hF)

private def bcrHaarConst (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] : ℝ :=
  (bcr_haar_radial_integral μ).choose

private lemma bcrHaarConst_pos (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    0 < bcrHaarConst μ :=
  (bcr_haar_radial_integral μ).choose_spec.1

private lemma bcrHaarConst_eq (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {T : ℝ} (hT : 2 < T) {F : ℝ → ℂ} (hF : ContinuousOn F (Icc 2 T)) :
    (∫ g in {g : BKSpinGroup | 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T},
      F (bisectorFrobeniusSq g) ∂μ) =
    (bcrHaarConst μ : ℂ) * ∫ s in Ioo 2 T, F s * (Real.sqrt (s ^ 2 - 4) : ℂ) :=
  (bcr_haar_radial_integral μ).choose_spec.2 hT hF

private lemma bcr_cartan_K_equivariant (A : BisectorCartan) :
    (∀ (k₁ k₂ : bkRayleighCompactSubgroup) (g : BKSpinGroup),
      bisectorFrobeniusSq (k₁.val * g * k₂⁻¹.val) = bisectorFrobeniusSq g) ∧
    (∀ (k₁ k₂ : bkRayleighCompactSubgroup) (g : BKSpinGroup), 2 < bisectorFrobeniusSq g →
      A.left (k₁.val * g * k₂⁻¹.val) = bkBoundaryAction k₁.val (A.left g) ∧
      A.right (k₁.val * g * k₂⁻¹.val) = bkBoundaryAction k₂.val (A.right g)) ∧
    (∀ {t : ℝ}, 0 < t →
      bisectorFrobeniusSq (bkCartanRay t) = 2 * Real.cosh t ∧
      A.left (bkCartanRay t) = bkNorthPole ∧
      A.right (bkCartanRay t) = bkNorthPole) ∧
    (∀ g : BKSpinGroup, 2 < bisectorFrobeniusSq g →
      ∃ h₁ h₂ : bkRayleighCompactSubgroup,
        g = h₁.val * bkCartanRay (Real.arcosh (bisectorFrobeniusSq g / 2)) * h₂⁻¹.val) := by
  have htr_frob (g : BKSpinGroup) :
      (((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)).trace).re = bisectorFrobeniusSq g := by
    rw [Matrix.trace_fin_two, Complex.add_re]
    simp [bisectorFrobeniusSq, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.normSq_apply]; ring
  have hfrobK (k₁ k₂ : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
      bisectorFrobeniusSq (k₁.val * g * k₂⁻¹.val) = bisectorFrobeniusSq g := by
    rw [← htr_frob, ← htr_frob]
    have h1 : (((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ *
        ((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix)) =
        (k₂.val : BisectorMatrix) * ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) *
          (k₂.val : BisectorMatrix)ᴴ := by
      have hk2 : ((k₂⁻¹.val : BKSpinGroup) : BisectorMatrix) = (k₂.val : BisectorMatrix)ᴴ :=
        (bk_rayleigh_adjoint_eq_inv k₂.val k₂.property).symm
      have hk1 : (k₁.val : BisectorMatrix)ᴴ * (k₁.val : BisectorMatrix) = 1 := k₁.property
      simp only [Matrix.SpecialLinearGroup.coe_mul, hk2, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (k₁.val : BisectorMatrix)ᴴ (k₁.val : BisectorMatrix), hk1, Matrix.one_mul]
    have hk2 : (k₂.val : BisectorMatrix)ᴴ * (k₂.val : BisectorMatrix) = 1 := k₂.property
    rw [h1, Matrix.trace_mul_cycle, hk2, Matrix.one_mul]
  have hspin_inj : Function.Injective spinLine := by
    intro x y h
    ext i
    have h00 := congrArg (fun M : BisectorMatrix => (M 0 0).re) h
    have h01r := congrArg (fun M : BisectorMatrix => (M 0 1).re) h
    have h01i := congrArg (fun M : BisectorMatrix => (M 0 1).im) h
    fin_cases i <;> simp [spinLine] at h00 h01r h01i ⊢ <;> linarith
  have hspinK (k : bkRayleighCompactSubgroup) (x : BisectorSphere) :
      spinLine (bkBoundaryAction k.val x) =
        (k.val : BisectorMatrix) * spinLine x * (k.val : BisectorMatrix)ᴴ := by
    rw [spinLine_bkBoundaryAction, boundaryProjectorAction]
    have hk : (k.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix) = 1 := k.property
    have htr : (bisectorHyperbolicAction k.val (spinLine x)).trace = 1 := by
      rw [bisectorHyperbolicAction, Matrix.trace_mul_cycle, hk, Matrix.one_mul, Matrix.trace_fin_two]
      simp [spinLine]; ring
    rw [htr, inv_one, one_smul]; rfl
  have hrad_pos (g : BKSpinGroup) (hg : 2 < bisectorFrobeniusSq g) : 0 < A.radial g := by
    rw [A.radial_pos]; intro h1
    have h2 : bisectorFrobeniusSq g = 2 := by rw [← htr_frob, h1, Matrix.trace_one]; norm_num
    linarith
  have hgram_eq (M : BisectorMatrix) {t : ℝ} (ht : 0 < t) (x y : BisectorSphere)
      (hx : M = (Real.exp t : ℂ) • spinLine x + (Real.exp (-t) : ℂ) • (1 - spinLine x))
      (hy : M = (Real.exp t : ℂ) • spinLine y + (Real.exp (-t) : ℂ) • (1 - spinLine y)) :
      x = y := by
    have hsub : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) • (spinLine x - spinLine y) = 0 := by
      have h0 : (Real.exp t : ℂ) • spinLine x + (Real.exp (-t) : ℂ) • (1 - spinLine x) -
          ((Real.exp t : ℂ) • spinLine y + (Real.exp (-t) : ℂ) • (1 - spinLine y)) = 0 := by
        rw [← hx, ← hy, sub_self]
      convert h0 using 1; ext i j; simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    have hne : ((Real.exp t - Real.exp (-t) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'
    exact hspin_inj (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hne))
  have hgram (g : BKSpinGroup) (hp : 0 < A.radial g) :
      (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
        (Real.exp (A.radial g) : ℂ) • spinLine (A.left g) +
          (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.left g)) ∧
      (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
        (Real.exp (A.radial g) : ℂ) • spinLine (A.right g) +
          (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.right g)) ∧
      bisectorFrobeniusSq g = 2 * Real.cosh (A.radial g) := by
    let L := bisectorEulerSection (A.left g)
    let R := bisectorEulerSection (A.right g)
    let D := bisectorCartanDiagonal (A.radial g)
    let T := bisectorTwistDiagonal (A.twist g)
    have hL := bisectorEulerSection_unitary (A.left g)
    have hR := bisectorEulerSection_unitary (A.right g)
    have hT : T * Tᴴ = 1 ∧ Tᴴ * T = 1 := by
      have harg : (2 : ℂ) * (Real.pi : ℂ) * (A.twist g : ℂ) = ((2 * Real.pi * A.twist g : ℝ) : ℂ) := by
        push_cast; ring
      have hz : Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I) *
          (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I)) = 1 := by
        rw [harg, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
      have hz' : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I)) *
          Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I) = 1 := by rw [mul_comm]; exact hz
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [T, bisectorTwistDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz, hz'])
    have hD : Dᴴ = D := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, bisectorCartanDiagonal, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
    have hD2 : D * D = (Real.exp (A.radial g) : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-A.radial g) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, bisectorCartanDiagonal, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_exp]
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hTD : Tᴴ * (D * D) * T = D * D := by
      have hcomm : Tᴴ * (D * D) = (D * D) * Tᴴ := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [T, D, bisectorTwistDiagonal, bisectorCartanDiagonal, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm]
      rw [hcomm, Matrix.mul_assoc, hT.2, Matrix.mul_one]
    have hleft : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
        (Real.exp (A.radial g) : ℂ) • spinLine (A.left g) +
          (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.left g)) := by
      have h1 : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ = L * (D * D) * Lᴴ := by
        rw [A.decomposition g hp]
        calc (L * D * T * Rᴴ) * (L * D * T * Rᴴ)ᴴ
            = L * D * T * (Rᴴ * R) * Tᴴ * Dᴴ * Lᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = L * D * (T * Tᴴ) * Dᴴ * Lᴴ := by rw [hR.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = L * (D * D) * Lᴴ := by rw [hT.1, Matrix.mul_one, hD]; simp only [Matrix.mul_assoc]
      rw [h1, hD2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL.1, bisectorEulerSection_projector]
    have hright : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
        (Real.exp (A.radial g) : ℂ) • spinLine (A.right g) +
          (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.right g)) := by
      have h1 : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = R * (D * D) * Rᴴ := by
        rw [A.decomposition g hp]
        calc (L * D * T * Rᴴ)ᴴ * (L * D * T * Rᴴ)
            = R * Tᴴ * Dᴴ * (Lᴴ * L) * D * T * Rᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = R * (Tᴴ * (D * D) * T) * Rᴴ := by rw [hL.2, Matrix.mul_one, hD]; simp only [Matrix.mul_assoc]
          _ = R * (D * D) * Rᴴ := by rw [hTD]
      rw [h1, hD2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR.1, bisectorEulerSection_projector]
    have hfrob : bisectorFrobeniusSq g = 2 * Real.cosh (A.radial g) := by
      rw [← htr_frob, hright, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_one, show (spinLine (A.right g)).trace = 1 by
          simp [spinLine, Matrix.trace_fin_two]; ring, Fintype.card_fin]
      simp only [smul_eq_mul, mul_one, Complex.add_re,
        Complex.ofReal_re, Real.cosh_eq]
      (ring_nf; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })))
    exact ⟨hleft, hright, hfrob⟩
  refine ⟨hfrobK, ?_, ?_, ?_⟩
  · intro k₁ k₂ g hg
    have hp := hrad_pos g hg
    have hp' := hrad_pos (k₁.val * g * k₂⁻¹.val) (by rwa [hfrobK])
    obtain ⟨hl, hr, hfg⟩ := hgram g hp
    obtain ⟨hl', hr', hfg'⟩ := hgram (k₁.val * g * k₂⁻¹.val) hp'
    have hreq : A.radial (k₁.val * g * k₂⁻¹.val) = A.radial g := by
      have hc : Real.cosh (A.radial (k₁.val * g * k₂⁻¹.val)) = Real.cosh (A.radial g) := by
        linarith [hfrobK k₁ k₂ g]
      rw [← Real.arcosh_cosh hp'.le, ← Real.arcosh_cosh hp.le, hc]
    rw [hreq] at hl' hr'
    have hk2 : ((k₂⁻¹.val : BKSpinGroup) : BisectorMatrix) = (k₂.val : BisectorMatrix)ᴴ :=
      (bk_rayleigh_adjoint_eq_inv k₂.val k₂.property).symm
    have hLconj : ((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix) *
        ((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ =
        (k₁.val : BisectorMatrix) * ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) *
          (k₁.val : BisectorMatrix)ᴴ := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, hk2, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (k₂.val : BisectorMatrix)ᴴ (k₂.val : BisectorMatrix), k₂.property, Matrix.one_mul]
    have hRconj : ((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ *
        ((k₁.val * g * k₂⁻¹.val : BKSpinGroup) : BisectorMatrix) =
        (k₂.val : BisectorMatrix) * ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) *
          (k₂.val : BisectorMatrix)ᴴ := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, hk2, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (k₁.val : BisectorMatrix)ᴴ (k₁.val : BisectorMatrix), k₁.property, Matrix.one_mul]
    rw [hl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      bk_rayleigh_compact_mul_adjoint k₁, ← hspinK k₁ (A.left g)] at hLconj
    rw [hr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      bk_rayleigh_compact_mul_adjoint k₂, ← hspinK k₂ (A.right g)] at hRconj
    exact ⟨hgram_eq _ hp _ _ hl' hLconj, hgram_eq _ hp _ _ hr' hRconj⟩
  · intro t ht
    have hft : bisectorFrobeniusSq (bkCartanRay t) = 2 * Real.cosh t := by
      simp only [bisectorFrobeniusSq, bkCartanRay, bisectorCartanDiagonal, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_zero, add_zero, zero_add,
        Complex.normSq_ofReal, Real.cosh_eq]
      rw [← Real.exp_add, ← Real.exp_add, add_halves, show -t / 2 + -t / 2 = -t by ring]; ring
    have hgt2 : 2 < bisectorFrobeniusSq (bkCartanRay t) := by
      rw [hft]; linarith [Real.one_lt_cosh.mpr ht.ne']
    have hp := hrad_pos _ hgt2
    obtain ⟨hl, hr, hfg⟩ := hgram (bkCartanRay t) hp
    have hreq : A.radial (bkCartanRay t) = t := by
      have hc : Real.cosh (A.radial (bkCartanRay t)) = Real.cosh t := by linarith
      exact (by exact (Real.arcosh_cosh hp.le).symm.trans (hc ▸ Real.arcosh_cosh ht.le))
    rw [hreq] at hl hr
    have hN : spinLine bkNorthPole = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkNorthPole, EuclideanSpace.equiv]
    have hgramN : ((bkCartanRay t : BKSpinGroup) : BisectorMatrix) *
          ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ =
        (Real.exp t : ℂ) • spinLine bkNorthPole + (Real.exp (-t) : ℂ) • (1 - spinLine bkNorthPole) := by
      rw [hN]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bkCartanRay, bisectorCartanDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, -Complex.ofReal_exp]
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hgramN' : ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ *
          ((bkCartanRay t : BKSpinGroup) : BisectorMatrix) =
        (Real.exp t : ℂ) • spinLine bkNorthPole + (Real.exp (-t) : ℂ) • (1 - spinLine bkNorthPole) := by
      rw [hN]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [bkCartanRay, bisectorCartanDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, -Complex.ofReal_exp]
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    exact ⟨hft, hgram_eq _ ht _ _ hl hgramN, hgram_eq _ ht _ _ hr hgramN'⟩
  · intro g hg
    obtain ⟨k₁, k₂, hkak⟩ := bkCartanKAK g
    have hA_eq (t : ℝ) : bkCartanA t = bkCartanRay t := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [bkCartanA, bkCartanRay, bisectorCartanDiagonal, neg_div]
    have ht_eq : bkCartanT g = Real.arcosh (bisectorFrobeniusSq g / 2) := by
      have h3 : bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
        rw [bkFrobenius_sq_eq]; simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
      have hc : Real.cosh (bkCartanT g) = bisectorFrobeniusSq g / 2 := by
        linarith [two_mul_cosh_bkCartanT g]
      rw [← hc, Real.arcosh_cosh (bkCartanT_nonneg g)]
    refine ⟨k₁, k₂⁻¹, ?_⟩
    rw [inv_inv, ← ht_eq, ← hA_eq]
    exact hkak

private lemma bcr_bisector_kak_reduction (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {Φ Ψ : Set BisectorSphere} (hΦ : IsOpen Φ) (hΨ : IsOpen Ψ)
    {T : ℝ} (hT : 2 < T) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (v w : V) :
    let KΦ : Set bkRayleighCompactSubgroup := {k | bkBoundaryAction k.val bkNorthPole ∈ Φ}
    let KΨ : Set bkRayleighCompactSubgroup := {k | bkBoundaryAction k.val bkNorthPole ∈ Ψ}
    let uΦ : V := ∫ k in KΦ, ρ.operator k⁻¹.val w ∂bcrKHaar
    let uΨ : V := ∫ k in KΨ, ρ.operator k⁻¹.val v ∂bcrKHaar
    IsOpen (bisectorAmbientBall A Φ Ψ T) ∧
    (∫ g in bisectorAmbientBall A Φ Ψ T, ⟪ρ.operator g v, w⟫_ℂ ∂μ) =
      (bcrHaarConst μ : ℂ) * ∫ s in Ioo 2 T,
        ⟪ρ.operator (bkCartanRay (Real.arcosh (s / 2))) uΨ, uΦ⟫_ℂ * (Real.sqrt (s ^ 2 - 4) : ℂ) := by
  intro KΦ KΨ uΦ uΨ
  let _ := spin_right_invariant μ
  have _ : SecondCountableTopology bkRayleighCompactSubgroup :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have _ : SecondCountableTopologyEither bkRayleighCompactSubgroup V := ⟨Or.inl inferInstance⟩
  obtain ⟨hfrobK, hKeq, hray, hkak⟩ := bcr_cartan_K_equivariant A
  let Q : Set BKSpinGroup := {g | 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T}
  let B : Set BKSpinGroup := bisectorAmbientBall A Φ Ψ T
  have hfrob_cont : Continuous bisectorFrobeniusSq := by unfold bisectorFrobeniusSq; fun_prop
  have harcosh_pos {x : ℝ} (hx : 1 < x) : 0 < Real.arcosh x := by
    by_contra! hle
    have h0 : Real.arcosh x = 0 := le_antisymm hle (Real.arcosh_nonneg hx.le)
    have hc := Real.cosh_arcosh hx.le
    rw [h0, Real.cosh_zero] at hc; linarith
  have harcosh_cont : ContinuousOn Real.arcosh (Ici 1) := by
    refine ContinuousOn.log (continuousOn_id.add (by fun_prop)) fun x hx => ?_
    have h1 : 1 ≤ x := hx
    have h2 : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have htr_frob (g : BKSpinGroup) :
      (((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)).trace).re = bisectorFrobeniusSq g := by
    rw [Matrix.trace_fin_two, Complex.add_re]
    simp [bisectorFrobeniusSq, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.normSq_apply]; ring
  have hrad_iff (g : BKSpinGroup) : 0 < A.radial g ↔ 2 < bisectorFrobeniusSq g := by
    constructor
    · intro hp
      obtain ⟨k₁, k₂, h⟩ := bkCartanKAK g
      by_contra! hle
      have h3 : bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
        rw [bkFrobenius_sq_eq]; simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
      have hc : Real.cosh (bkCartanT g) = 1 := by
        have hge : 1 ≤ Real.cosh (bkCartanT g) := Real.one_le_cosh _
        linarith [two_mul_cosh_bkCartanT g]
      have ht0 : bkCartanT g = 0 := by
        rw [← Real.arcosh_cosh (bkCartanT_nonneg g), hc, ← Real.cosh_zero, Real.arcosh_cosh le_rfl]
      have hA0 : bkCartanA (bkCartanT g) = 1 := by
        rw [ht0]; ext i j; fin_cases i <;> fin_cases j <;> simp [bkCartanA]
      rw [hA0, mul_one] at h
      have hunit : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 := by
        rw [h]; exact (Subgroup.mul_mem _ k₁.property k₂.property)
      exact ((A.radial_pos g).mp hp) hunit
    · intro hg; rw [A.radial_pos]; intro h1
      have h2 : bisectorFrobeniusSq g = 2 := by rw [← htr_frob, h1, Matrix.trace_one]; norm_num
      linarith
  have hB_eq : B = {g | g ∈ Q ∧ A.left g ∈ Φ ∧ A.right g ∈ Ψ} := by
    ext g; simp only [B, Q, bisectorAmbientBall, Set.mem_ofPred_eq, hrad_iff]; tauto
  have hB_sub_Q : B ⊆ Q := fun g hg => by rw [hB_eq] at hg; exact hg.1
  have hQ_open : IsOpen Q := (isOpen_lt continuous_const hfrob_cont).inter (isOpen_lt hfrob_cont continuous_const)
  have hQ_meas : MeasurableSet Q := hQ_open.measurableSet
  have hQ_fin : μ Q < (∞ : ℝ≥0∞) := by
    refine lt_of_le_of_lt (measure_mono (t := {g | bisectorFrobeniusSq g ≤ T}) fun g hg => hg.2.le) ?_
    exact (isCompact_spin_radial_le T).measure_lt_top
  have hcont_proj : Continuous bkProjVec := by
    unfold bkProjVec
    refine (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop
  have hcont_actN : Continuous (fun k : bkRayleighCompactSubgroup => bkBoundaryAction k.val bkNorthPole) := by
    refine Continuous.subtype_mk ?_ _
    have h1 (k : bkRayleighCompactSubgroup) :
        (bkBoundaryAction k.val bkNorthPole).val =
          bkProjVec ((k.val : BisectorMatrix) * spinLine bkNorthPole * (k.val : BisectorMatrix)ᴴ) := by
      have hs : spinLine (bkBoundaryAction k.val bkNorthPole) =
          (k.val : BisectorMatrix) * spinLine bkNorthPole * (k.val : BisectorMatrix)ᴴ := by
        rw [spinLine_bkBoundaryAction, boundaryProjectorAction]
        have hk : (k.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix) = 1 := k.property
        have htr : (bisectorHyperbolicAction k.val (spinLine bkNorthPole)).trace = 1 := by
          rw [bisectorHyperbolicAction, Matrix.trace_mul_cycle, hk, Matrix.one_mul, Matrix.trace_fin_two]
          simp [spinLine]; ring
        rw [htr, inv_one, one_smul]; rfl
      rw [← hs]; ext i; fin_cases i <;> simp [bkProjVec, spinLine, EuclideanSpace.equiv] <;> ring
    have hk_cont : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val
    refine (hcont_proj.comp ((hk_cont.mul continuous_const).mul hk_cont.matrix_conjTranspose)).congr fun k => (h1 k).symm
  have hKΦ_meas : MeasurableSet KΦ := (hΦ.preimage hcont_actN).measurableSet
  have hKΨ_meas : MeasurableSet KΨ := (hΨ.preimage hcont_actN).measurableSet
  have hLR_cont : ContinuousOn A.left Q ∧ ContinuousOn A.right Q := by
    have hgramLR (g : BKSpinGroup) (hg : 2 < bisectorFrobeniusSq g) :
        let t := Real.arcosh (bisectorFrobeniusSq g / 2)
        (A.left g).val = bkProjVec ((((Real.exp t - Real.exp (-t))⁻¹ : ℝ) : ℂ) •
          ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ - ((Real.exp (-t) : ℝ) : ℂ) • 1)) ∧
        (A.right g).val = bkProjVec ((((Real.exp t - Real.exp (-t))⁻¹ : ℝ) : ℂ) •
          ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix) - ((Real.exp (-t) : ℝ) : ℂ) • 1)) := by
      intro t
      obtain ⟨h₁, h₂, hkak_g⟩ := hkak g hg
      have ht_pos : 0 < t := harcosh_pos (by linarith)
      obtain ⟨hft, hN1, hN2⟩ := hray ht_pos
      have hgt2 : 2 < bisectorFrobeniusSq (bkCartanRay t) := by
        rw [hft]; linarith [Real.one_lt_cosh.mpr ht_pos.ne']
      obtain ⟨hL, hR⟩ := hKeq h₁ h₂ (bkCartanRay t) hgt2
      rw [← hkak_g, hN1] at hL
      rw [← hkak_g, hN2] at hR
      have hN : spinLine bkNorthPole = !![1, 0; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkNorthPole, EuclideanSpace.equiv]
      have hspinK (k : bkRayleighCompactSubgroup) (x : BisectorSphere) :
          spinLine (bkBoundaryAction k.val x) =
            (k.val : BisectorMatrix) * spinLine x * (k.val : BisectorMatrix)ᴴ := by
        rw [spinLine_bkBoundaryAction, boundaryProjectorAction]
        have hk : (k.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix) = 1 := k.property
        have htr : (bisectorHyperbolicAction k.val (spinLine x)).trace = 1 := by
          rw [bisectorHyperbolicAction, Matrix.trace_mul_cycle, hk, Matrix.one_mul, Matrix.trace_fin_two]
          simp [spinLine]; ring
        rw [htr, inv_one, one_smul]; rfl
      have hD2 : ((bkCartanRay t : BKSpinGroup) : BisectorMatrix) *
            ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ =
          (Real.exp t : ℂ) • spinLine bkNorthPole + (Real.exp (-t) : ℂ) • (1 - spinLine bkNorthPole) := by
        rw [hN]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [bkCartanRay, bisectorCartanDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fin.sum_univ_two, -Complex.ofReal_exp]
        · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        · rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      have hhk2 : ((h₂⁻¹.val : BKSpinGroup) : BisectorMatrix) = (h₂.val : BisectorMatrix)ᴴ :=
        (bk_rayleigh_adjoint_eq_inv h₂.val h₂.property).symm
      have hggH : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
          (Real.exp t : ℂ) • spinLine (A.left g) + (Real.exp (-t) : ℂ) • (1 - spinLine (A.left g)) := by
        rw [hL, hspinK, hkak_g]
        have h1 : ((h₁.val * bkCartanRay t * h₂⁻¹.val : BKSpinGroup) : BisectorMatrix) *
            ((h₁.val * bkCartanRay t * h₂⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ =
            (h₁.val : BisectorMatrix) * (((bkCartanRay t : BKSpinGroup) : BisectorMatrix) *
              ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ) * (h₁.val : BisectorMatrix)ᴴ := by
          simp only [Matrix.SpecialLinearGroup.coe_mul, hhk2, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (h₂.val : BisectorMatrix)ᴴ (h₂.val : BisectorMatrix), h₂.property, Matrix.one_mul]
        rw [h1, hD2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          bk_rayleigh_compact_mul_adjoint h₁]
      have hHgg : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
          (Real.exp t : ℂ) • spinLine (A.right g) + (Real.exp (-t) : ℂ) • (1 - spinLine (A.right g)) := by
        rw [hR, hspinK, hkak_g]
        have h1 : ((h₁.val * bkCartanRay t * h₂⁻¹.val : BKSpinGroup) : BisectorMatrix)ᴴ *
            ((h₁.val * bkCartanRay t * h₂⁻¹.val : BKSpinGroup) : BisectorMatrix) =
            (h₂.val : BisectorMatrix) * (((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ *
              ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)) * (h₂.val : BisectorMatrix)ᴴ := by
          simp only [Matrix.SpecialLinearGroup.coe_mul, hhk2, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (h₁.val : BisectorMatrix)ᴴ (h₁.val : BisectorMatrix), h₁.property, Matrix.one_mul]
        have hDh : ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ =
            ((bkCartanRay t : BKSpinGroup) : BisectorMatrix) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [bkCartanRay, bisectorCartanDiagonal, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
        have hD2' : ((bkCartanRay t : BKSpinGroup) : BisectorMatrix)ᴴ *
              ((bkCartanRay t : BKSpinGroup) : BisectorMatrix) =
            (Real.exp t : ℂ) • spinLine bkNorthPole + (Real.exp (-t) : ℂ) • (1 - spinLine bkNorthPole) := by
          conv_lhs => rw [hDh]
          conv_rhs => rw [← hD2, hDh]
        rw [h1, hD2', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          bk_rayleigh_compact_mul_adjoint h₂]
      have hne : Real.exp t - Real.exp (-t) ≠ 0 := (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'
      have hsol (x : BisectorSphere) (M : BisectorMatrix)
          (hM : M = (Real.exp t : ℂ) • spinLine x + (Real.exp (-t) : ℂ) • (1 - spinLine x)) :
          x.val = bkProjVec ((((Real.exp t - Real.exp (-t))⁻¹ : ℝ) : ℂ) • (M - ((Real.exp (-t) : ℝ) : ℂ) • 1)) := by
        have h2 : (((Real.exp t - Real.exp (-t))⁻¹ : ℝ) : ℂ) • (M - ((Real.exp (-t) : ℝ) : ℂ) • 1) = spinLine x := by
          rw [hM]; ext i j
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
            Complex.ofReal_inv, Complex.ofReal_sub]
          have hneC : ((Real.exp t : ℂ) - (Real.exp (-t) : ℂ)) ≠ 0 := by exact_mod_cast hne
          field_simp [hneC]; ring
        rw [h2]; ext i; fin_cases i <;> simp [bkProjVec, spinLine, EuclideanSpace.equiv] <;> ring
      exact ⟨hsol _ _ hggH, hsol _ _ hHgg⟩
    have hcont_t : ContinuousOn (fun g : BKSpinGroup => Real.arcosh (bisectorFrobeniusSq g / 2)) Q :=
      harcosh_cont.comp (hfrob_cont.div_const 2).continuousOn (fun g hg => by show 1 ≤ bisectorFrobeniusSq g / 2; linarith [hg.1])
    have hcont_inv : ContinuousOn (fun g : BKSpinGroup =>
        (((Real.exp (Real.arcosh (bisectorFrobeniusSq g / 2)) -
          Real.exp (-Real.arcosh (bisectorFrobeniusSq g / 2)))⁻¹ : ℝ) : ℂ)) Q := by
      refine Complex.continuous_ofReal.continuousOn.comp (ContinuousOn.inv₀ ?_ ?_) (fun _ _ => Set.mem_univ _)
      · exact (Real.continuous_exp.comp_continuousOn hcont_t).sub
          (Real.continuous_exp.comp_continuousOn hcont_t.neg)
      · intro g hg
        have ht : 0 < Real.arcosh (bisectorFrobeniusSq g / 2) := harcosh_pos (by linarith [hg.1])
        exact (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'
    have hval_cont : Continuous (fun g : BKSpinGroup => (g : BisectorMatrix)) :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous
    constructor
    · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      change Continuous (Q.domRestrict (fun g => (A.left g).val))
      rw [← continuousOn_iff_continuous_domRestrict]
      refine (hcont_proj.comp_continuousOn ?_).congr fun g hg => (hgramLR g hg.1).1
      exact hcont_inv.smul (((hval_cont.mul hval_cont.matrix_conjTranspose).continuousOn).sub
        ((Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont_t.neg)).smul continuousOn_const))
    · rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
      change Continuous (Q.domRestrict (fun g => (A.right g).val))
      rw [← continuousOn_iff_continuous_domRestrict]
      refine (hcont_proj.comp_continuousOn ?_).congr fun g hg => (hgramLR g hg.1).2
      exact hcont_inv.smul (((hval_cont.matrix_conjTranspose.mul hval_cont).continuousOn).sub
        ((Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont_t.neg)).smul continuousOn_const))
  have hB_open : IsOpen B := by
    have h1 := hLR_cont.1.isOpen_inter_preimage hQ_open hΦ
    have h2 := hLR_cont.2.isOpen_inter_preimage hQ_open hΨ
    convert h1.inter h2 using 1
    rw [hB_eq]; ext g; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  refine ⟨hB_open,?_⟩
  let f : BKSpinGroup → ℂ := fun g => B.indicator (fun g => ⟪ρ.operator g v, w⟫_ℂ) g
  have hf_meas : Measurable f :=
    ((continuous_inner.comp ((ρ.strong_continuous v).prodMk continuous_const)).measurable).indicator hB_meas
  have hf_bound (g : BKSpinGroup) : ‖f g‖ ≤ ‖v‖ * ‖w‖ := by
    by_cases hg : g ∈ B
    · rw [show f g = ⟪ρ.operator g v, w⟫_ℂ from Set.indicator_of_mem hg _]
      exact (norm_inner_le_norm _ _).trans (by rw [(ρ.operator g).norm_map])
    · rw [show f g = 0 from Set.indicator_of_notMem hg _, norm_zero]; positivity
  have hinv_int (k₁ k₂ : bkRayleighCompactSubgroup) :
      (∫ g, f g ∂μ) = ∫ g in Q, f (k₁.val * g * k₂⁻¹.val) ∂μ := by
    rw [← integral_mul_left_eq_self (μ := μ) f k₁.val]
    have h1 : (∫ g, f (k₁.val * g) ∂μ) = ∫ g, f (k₁.val * (g * k₂⁻¹.val)) ∂μ :=
      (integral_mul_right_eq_self (μ := μ) (fun g => f (k₁.val * g)) k₂⁻¹.val).symm
    rw [h1, ← integral_indicator hQ_meas]
    congr 1; funext g
    rw [← mul_assoc]
    by_cases hg : g ∈ Q
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg]
      have hnm : k₁.val * g * k₂⁻¹.val ∉ B := fun hm => hg (by
        have hq : 2 < bisectorFrobeniusSq (k₁.val * g * k₂⁻¹.val) ∧
            bisectorFrobeniusSq (k₁.val * g * k₂⁻¹.val) < T := hB_sub_Q hm
        rw [hfrobK k₁ k₂ g] at hq; exact hq)
      exact Set.indicator_of_notMem hnm _
  have hjoint_int : Integrable (fun p : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × BKSpinGroup =>
      f (p.1.1.val * p.2 * p.1.2⁻¹.val)) ((bcrKHaar.prod bcrKHaar).prod (μ.restrict Q)) := by
    have _ : IsFiniteMeasure (μ.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
    have hm : Measurable (fun p : (bkRayleighCompactSubgroup × bkRayleighCompactSubgroup) × BKSpinGroup =>
        f (p.1.1.val * p.2 * p.1.2⁻¹.val)) :=
      hf_meas.comp (((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).mul measurable_snd).mul
        (measurable_subtype_coe.comp (measurable_inv.comp (measurable_snd.comp measurable_fst))))
    refine Integrable.mono' (integrable_const (‖v‖ * ‖w‖)) hm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => hf_bound _
  have hstep1 : (∫ g in B, ⟪ρ.operator g v, w⟫_ℂ ∂μ) =
      ∫ g in Q, (∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
        f (p.1.val * g * p.2⁻¹.val) ∂(bcrKHaar.prod bcrKHaar)) ∂μ := by
    rw [← integral_indicator hB_meas]
    have h1 : (∫ g, f g ∂μ) = ∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
        (∫ g in Q, f (p.1.val * g * p.2⁻¹.val) ∂μ) ∂(bcrKHaar.prod bcrKHaar) := by
      simp_rw [← hinv_int, integral_const, probReal_univ, one_smul]
    rw [h1, integral_integral_swap hjoint_int]
  have hinner_eq (g : BKSpinGroup) (hg : g ∈ Q) :
      (∫ p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup,
        f (p.1.val * g * p.2⁻¹.val) ∂(bcrKHaar.prod bcrKHaar)) =
      ⟪ρ.operator (bkCartanRay (Real.arcosh (bisectorFrobeniusSq g / 2))) uΨ, uΦ⟫_ℂ := by
    obtain ⟨h₁, h₂, hkak_g⟩ := hkak g hg.1
    set t := Real.arcosh (bisectorFrobeniusSq g / 2)
    have ht_pos : 0 < t := harcosh_pos (by linarith [hg.1])
    obtain ⟨hft, hN1, hN2⟩ := hray ht_pos
    have hgt2 : 2 < bisectorFrobeniusSq (bkCartanRay t) := by
      rw [hft]; linarith [Real.one_lt_cosh.mpr ht_pos.ne']
    have hint_p : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
        f (p.1.val * g * p.2⁻¹.val)) (bcrKHaar.prod bcrKHaar) := by
      have hm : Measurable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
          f (p.1.val * g * p.2⁻¹.val)) :=
        hf_meas.comp (((measurable_subtype_coe.comp measurable_fst).mul measurable_const).mul
          (measurable_subtype_coe.comp (measurable_inv.comp measurable_snd)))
      exact Integrable.mono' (integrable_const (‖v‖ * ‖w‖)) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => hf_bound _)
    rw [integral_prod _ hint_p]
    have hrew1 (k₁ : bkRayleighCompactSubgroup) :
        (∫ k₂ : bkRayleighCompactSubgroup, f (k₁.val * g * k₂⁻¹.val) ∂bcrKHaar) =
        ∫ k₂ : bkRayleighCompactSubgroup, f ((k₁ * h₁).val * bkCartanRay t * k₂⁻¹.val) ∂bcrKHaar := by
      have hsh := (integral_mul_right_eq_self (μ := bcrKHaar)
        (fun k₂ : bkRayleighCompactSubgroup => f ((k₁ * h₁).val * bkCartanRay t * k₂⁻¹.val)) h₂).symm
      rw [hsh]; congr 1; funext k₂; congr 1
      rw [hkak_g]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    simp_rw [hrew1]
    rw [integral_mul_right_eq_self (μ := bcrKHaar)
      (fun k₁ : bkRayleighCompactSubgroup =>
        ∫ k₂ : bkRayleighCompactSubgroup, f (k₁.val * bkCartanRay t * k₂⁻¹.val) ∂bcrKHaar) h₁]
    have hpt (k₁ k₂ : bkRayleighCompactSubgroup) :
        f (k₁.val * bkCartanRay t * k₂⁻¹.val) =
          KΦ.indicator (fun k₁ => KΨ.indicator (fun k₂ =>
            ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ) k₂) k₁ := by
      have hmem : k₁.val * bkCartanRay t * k₂⁻¹.val ∈ B ↔ k₁ ∈ KΦ ∧ k₂ ∈ KΨ := by
        rw [hB_eq, Set.mem_ofPred_eq]
        obtain ⟨hL, hR⟩ := hKeq k₁ k₂ (bkCartanRay t) hgt2
        rw [hN1] at hL; rw [hN2] at hR
        have hq' : k₁.val * bkCartanRay t * k₂⁻¹.val ∈ Q := by
          change 2 < bisectorFrobeniusSq (k₁.val * bkCartanRay t * k₂⁻¹.val) ∧
            bisectorFrobeniusSq (k₁.val * bkCartanRay t * k₂⁻¹.val) < T
          rw [hfrobK, hft, Real.cosh_arcosh (by linarith [hg.1])]
          have hq2 : 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T := hg
          constructor <;> linarith
        simp only [hq', true_and, hL, hR, KΦ, KΨ, Set.mem_ofPred_eq]
      by_cases h1 : k₁ ∈ KΦ <;> by_cases h2 : k₂ ∈ KΨ
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          show f (k₁.val * bkCartanRay t * k₂⁻¹.val) = ⟪ρ.operator (k₁.val * bkCartanRay t * k₂⁻¹.val) v, w⟫_ℂ from
            Set.indicator_of_mem (hmem.mpr ⟨h1, h2⟩) _]
        have hadj : ⟪ρ.operator (k₁.val * bkCartanRay t * k₂⁻¹.val) v, w⟫_ℂ =
            ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ := by
          have h := (ρ.operator k₁⁻¹.val).inner_map_map (ρ.operator (k₁.val * bkCartanRay t * k₂⁻¹.val) v) w
          rw [← ρ.map_mul, ← mul_assoc, ← mul_assoc, Subgroup.coe_inv, inv_mul_cancel, one_mul,
            ρ.map_mul] at h
          exact h.symm
        exact hadj
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        exact Set.indicator_of_notMem (fun hm => h2 (hmem.mp hm).2) _
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_of_notMem (fun hm => h1 (hmem.mp hm).1) _
      · rw [Set.indicator_of_notMem h1]
        exact Set.indicator_of_notMem (fun hm => h1 (hmem.mp hm).1) _
    simp_rw [hpt]
    have hint_v : IntegrableOn (fun k : bkRayleighCompactSubgroup => ρ.operator k⁻¹.val v) KΨ bcrKHaar :=
      Integrable.mono' (integrable_const ‖v‖)
        ((ρ.strong_continuous v).comp (continuous_subtype_val.comp continuous_inv)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k => by rw [(ρ.operator _).norm_map])
    have hint_w : IntegrableOn (fun k : bkRayleighCompactSubgroup => ρ.operator k⁻¹.val w) KΦ bcrKHaar :=
      Integrable.mono' (integrable_const ‖w‖)
        ((ρ.strong_continuous w).comp (continuous_subtype_val.comp continuous_inv)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun k => by rw [(ρ.operator _).norm_map])
    have hinner2 (k₁ : bkRayleighCompactSubgroup) :
        (∫ k₂ : bkRayleighCompactSubgroup,
          KΨ.indicator (fun k₂ => ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ) k₂ ∂bcrKHaar) =
        ⟪ρ.operator (bkCartanRay t) uΨ, ρ.operator k₁⁻¹.val w⟫_ℂ := by
      rw [integral_indicator hKΨ_meas]
      let L : V →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
        (((innerSL ℂ (ρ.operator k₁⁻¹.val w)).comp
          (ρ.operator (bkCartanRay t)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ)
      have hL (x : V) : L x = ⟪ρ.operator (bkCartanRay t) x, ρ.operator k₁⁻¹.val w⟫_ℂ := by
        simp [L, inner_conj_symm]
      simp_rw [← hL]
      exact L.integral_comp_comm hint_v
    have houter : (∫ k₁ : bkRayleighCompactSubgroup,
        KΦ.indicator (fun k₁ => ⟪ρ.operator (bkCartanRay t) uΨ, ρ.operator k₁⁻¹.val w⟫_ℂ) k₁ ∂bcrKHaar) =
        ⟪ρ.operator (bkCartanRay t) uΨ, uΦ⟫_ℂ := by
      rw [integral_indicator hKΦ_meas]
      exact (innerSL ℂ (ρ.operator (bkCartanRay t) uΨ)).integral_comp_comm hint_w
    calc (∫ k₁ : bkRayleighCompactSubgroup, ∫ k₂ : bkRayleighCompactSubgroup,
          KΦ.indicator (fun k₁ => KΨ.indicator (fun k₂ =>
            ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ) k₂) k₁ ∂bcrKHaar ∂bcrKHaar)
        = ∫ k₁ : bkRayleighCompactSubgroup, KΦ.indicator (fun k₁ =>
          ∫ k₂ : bkRayleighCompactSubgroup, KΨ.indicator (fun k₂ =>
            ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ) k₂ ∂bcrKHaar) k₁ ∂bcrKHaar := by
          congr 1; funext k₁
          by_cases h1 : k₁ ∈ KΦ
          · rw [Set.indicator_of_mem h1]; congr 1; funext k₂; exact Set.indicator_of_mem h1 _
          · rw [Set.indicator_of_notMem h1]
            have h0 : (fun k₂ => KΦ.indicator (fun k₁ => KΨ.indicator (fun k₂ =>
                ⟪ρ.operator (bkCartanRay t) (ρ.operator k₂⁻¹.val v), ρ.operator k₁⁻¹.val w⟫_ℂ) k₂) k₁) = fun _ => 0 :=
              funext fun k₂ => Set.indicator_of_notMem h1 _
            rw [h0, integral_zero]
      _ = ∫ k₁ : bkRayleighCompactSubgroup, KΦ.indicator (fun k₁ =>
          ⟪ρ.operator (bkCartanRay t) uΨ, ρ.operator k₁⁻¹.val w⟫_ℂ) k₁ ∂bcrKHaar := by
          congr 1; funext k₁
          by_cases h1 : k₁ ∈ KΦ
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, hinner2]
          · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1]
      _ = ⟪ρ.operator (bkCartanRay t) uΨ, uΦ⟫_ℂ := houter
  rw [hstep1, setIntegral_congr_fun hQ_meas hinner_eq]
  refine bcrHaarConst_eq μ hT (F := fun s => ⟪ρ.operator (bkCartanRay (Real.arcosh (s / 2))) uΨ, uΦ⟫_ℂ) ?_
  have hray_cont : Continuous bkCartanRay := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [bisectorCartanDiagonal] <;> fun_prop
  have ht_Icc : ContinuousOn (fun s : ℝ => Real.arcosh (s / 2)) (Icc 2 T) :=
    harcosh_cont.comp (continuousOn_id.div_const 2) (fun s hs => by show 1 ≤ s / 2; linarith [hs.1])
  exact continuous_inner.comp_continuousOn
    (((ρ.strong_continuous uΨ).comp_continuousOn (hray_cont.comp_continuousOn ht_Icc)).prodMk continuousOn_const)

/-! ### Angular integration and the contribution of the orthogonal complement -/

private def bcrPSAct (δ : ℝ) (h : BKSpinGroup) (F : BisectorSphere → ℂ)
    (ξ : BisectorSphere) : ℂ :=
  F (bkBoundaryAction h⁻¹ ξ) * (psKernel δ (spinFoot h) ξ.val : ℂ)

private def bcrIntertwiner (δ : ℝ) (F : BisectorSphere → ℂ) (ξ : BisectorSphere) : ℂ :=
  ((δ - 1 : ℝ) : ℂ) * ∫ η : BisectorSphere,
    (((dist ξ η ^ 2 / 4) ^ (-(2 - δ)) : ℝ) : ℂ) * F η ∂bkSphereArea

private def bcrCompInner (δ : ℝ) (F₁ F₂ : BisectorSphere → ℂ) : ℂ :=
  ∫ ξ : BisectorSphere, star (bcrIntertwiner δ F₁ ξ) * F₂ ξ ∂bkSphereArea

private def bcrPoissonIntertwinerC (δ : ℝ) (ν : Measure BisectorSphere)
    (F : BisectorSphere → ℂ) (g : BKSpinGroup) : ℂ :=
  ∫ ξ : BisectorSphere, F (bkBoundaryAction g⁻¹ ξ) * (psKernel δ (spinFoot g) ξ.val : ℂ) ∂ν

/-- The non-ground contribution to a full-twist bisector. In squared
Frobenius coordinates the radial density costs at most one power of s.
The constant is uniform in both angular sets. -/
theorem bcr_mixing_integral (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ H : ℝ, 0 < H ∧ ∀ {Θ T C : ℝ}, 1 < Θ → 2 < T → 0 ≤ C →
      ∀ (A : BisectorCartan) (Φ Ψ : Set BisectorSphere) (F : BKSpinGroup → ℂ),
        (∀ g, ‖F g‖ ≤ C * bkMixingDecay Θ g) →
        ‖∫ g in bisectorAmbientBall A Φ Ψ T, F g ∂μ‖ ≤ C * H * T^Θ := by
  refine ⟨bcrHaarConst μ,bcrHaarConst_pos μ,?_⟩
  intro Θ T C hΘ hT hC A Φ Ψ F hF
  let Q := {g : BKSpinGroup | 2 < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < T}
  let D := fun g : BKSpinGroup => bisectorFrobeniusSq g ^ (Θ-2)
  have he (g : BKSpinGroup) : bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
    rw [bkFrobenius_sq_eq]; simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
  have hsub : bisectorAmbientBall A Φ Ψ T ⊆ Q := by
    intro g hg
    refine ⟨?_,hg.2.2.2⟩
    obtain ⟨k₁,k₂,h⟩ := bkCartanKAK g
    by_contra! hle
    have hc : Real.cosh (bkCartanT g) = 1 := by
      linarith [Real.one_le_cosh (bkCartanT g),two_mul_cosh_bkCartanT g,he g]
    have ht0 : bkCartanT g = 0 := by
      rw [← Real.arcosh_cosh (bkCartanT_nonneg g),hc,← Real.cosh_zero,Real.arcosh_cosh le_rfl]
    have hA0 : bkCartanA (bkCartanT g) = 1 := by
      rw [ht0]; ext i j; fin_cases i <;> fin_cases j <;> simp [bkCartanA]
    rw [hA0,mul_one] at h
    apply (A.radial_pos g).mp hg.1
    rw [h]; exact Subgroup.mul_mem _ k₁.property k₂.property
  have hd (g : BKSpinGroup) : bkMixingDecay Θ g = D g := by
    unfold D bkMixingDecay
    rw [← he, ← Real.rpow_natCast_mul (bkFrobenius_pos g).le]
    congr 1; push_cast; ring
  have hi : IntegrableOn D Q μ := by
    have hcont : Continuous D := continuous_bisectorFrobeniusSq.rpow_const
      (fun g => Or.inl (bisectorFrobeniusSq_pos g).ne')
    exact (hcont.continuousOn.integrableOn_compact (isCompact_spin_radial_le T)).mono_set
      (fun g hg => hg.2.le)
  have hmaj : ‖∫ g in bisectorAmbientBall A Φ Ψ T, F g ∂μ‖ ≤ C * ∫ g in Q, D g ∂μ := by
    refine (norm_integral_le_of_norm_le ((hi.mono_set hsub).const_mul C)
      (Eventually.of_forall fun g => (hF g).trans_eq (by rw [hd]))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hi
      (Eventually.of_forall fun g => Real.rpow_nonneg (bisectorFrobeniusSq_pos g).le _)
      (Eventually.of_forall hsub)) hC
  refine hmaj.trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  have hrad := bcrHaarConst_eq μ hT (F := fun s => ((s^(Θ-2) : ℝ):ℂ))
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx => Or.inl (show x ≠ 0 by linarith [hx.1])))
  change (∫ g in Q, (D g : ℂ) ∂μ) = _ at hrad
  rw [integral_complex_ofReal] at hrad
  have ht : 0 < T := by linarith
  have hn := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
    (s := Ioo 2 T) (f := fun s : ℝ => ((s^(Θ-2) : ℝ):ℂ) * (Real.sqrt (s^2-4):ℂ))
    (C := T^(Θ-1)) (by simp) (by
      intro s hs
      have hp : 0 < s := by linarith [hs.1]
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hp.le _),abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (show Real.sqrt (s^2-4) ≤ s from
        (Real.sqrt_le_iff.mpr ⟨hp.le, by linarith⟩)) (Real.rpow_nonneg hp.le _)).trans ?_
      rw [← Real.rpow_add_one hp.ne',show Θ-2+1 = Θ-1 by ring]
      exact Real.rpow_le_rpow hp.le hs.2.le (by linarith))
  have hl : volume.real (Ioo 2 T) ≤ T := by
    rw [Real.volume_real_Ioo_of_le hT.le]
    linarith
  have hb := hn.trans (mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg ht.le _))
  rw [← Real.rpow_add_one ht.ne',sub_add_cancel] at hb
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,hrad,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (bcrHaarConst_pos μ)]
  exact mul_le_mul_of_nonneg_left hb (bcrHaarConst_pos μ).le

/-- Only the orthogonal complement of the full cyclic ground representation
has the faster decay. The second-order cost is paid before restriction. -/
private theorem bcr_projected_bump (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    {Θ C : ℝ} (hC : 0 < C)
    (hmix : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), BKQuotientGroundComplement 1 (h3BaseDomain 1) φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤ C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g)
    (P : SpinSmoothPair 1 μ) {L ε : ℝ} (hε : 0 < ε) (hP : P.size ≤ L * ε ^ (-(5:ℝ))) :
    ∀ g, ‖P.coefficient g - P.ground φ g‖ ≤
      C * L * L * ε ^ (-(10:ℝ)) * bkMixingDecay Θ g := by
  let ρ := spinRegular 1 μ
  let H := spin_translate_orthogonal ρ (spinGroundLifts 1 μ φ)
  let W := H.choose
  let _ : CompleteSpace W := H.choose_spec.choose
  have hs := H.choose_spec.choose_spec.1
  have hm := H.choose_spec.choose_spec.2
  have hl := spinGround_memLp 1 μ φ hφ hi hn (spin_scalar_measure 1 μ)
  obtain ⟨v,U,hU,τ,he,ht,hu,⟨D⟩⟩ := spin_regular_subspace 1 μ φ hi hp hl (spin_scalar_measure 1 μ)
  let lift (x : SpinSmoothBump 1 μ) : U :=
    ⟨W.starProjection x.v,hu _ ((hm _).mp (W.starProjection_apply_mem _) v he)⟩
  have hsm (x : SpinSmoothBump 1 μ) : bkSmoothVector τ (lift x) :=
    bkSmoothVector_restrict ρ U τ ht (spin_project_smooth ρ W hs _ x.smooth)
  have hsob (x : SpinSmoothBump 1 μ) :
      bkSobolevTwo τ (lift x) ≤ bkSobolevTwo ρ x.v := by
    rw [bkSobolevTwo_restrict ρ U τ ht]
    exact spin_project_sobolev ρ W hs _ x.first x.second
  have hb := bk_bump_coefficient_envelope τ (lift P.x) (lift P.y) Θ ε C L L hε hC.le
    ((hsob P.x).trans ((le_max_left _ _).trans hP))
    ((hsob P.y).trans ((le_max_right _ _).trans hP))
    (fun g => hmix τ D _ _ g (hsm P.x) (hsm P.y))
  intro g
  have hx : P.coefficient g = P.ground φ g +
      ⟪τ.operator g (lift P.x),lift P.y⟫_ℂ := by
    rw [← U.subtypeₗᵢ.inner_map_map,ht]
    exact spin_project_split ρ W hs P.x.v P.y.v g
  rw [hx,add_sub_cancel_left]
  exact hb g

/-- Integrated mixing error in the signed level-one count. The constants
are independent of both caps, the radius and the smoothing width. -/
theorem bcr_bisector_mixing_error (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {δ : ℝ} (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν) :
    ∃ c Θ M L r : ℝ, 0 < c ∧ 1 < Θ ∧ Θ < δ ∧ 0 < M ∧ 0 < L ∧ 0 < r ∧ r ≤ 1 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral δ ν) ∧
      bkH3ScalarProduct (h3BaseDomain 1) (c • psPoissonIntegral δ ν) (c • psPoissonIntegral δ ν) = 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ r →
        ∃ K : SpinKernel μ, K.B = spinSmallBall ε ∧
          (∀ g, K.F (bkSpinEntries g) = bkSmallBump μ ε g) ∧
          bkSobolevTwo (spinRegular 1 μ) K.base.x.v ≤ L * ε ^ (-(5:ℝ)) ∧
          ∀ (Φ Ψ : Set BisectorSphere) (T : ℝ), 2 < T →
            ‖∫ g in bisectorAmbientBall A Φ Ψ T,
              K.base.coefficient g - K.base.ground (c • psPoissonIntegral δ ν) g ∂μ‖ ≤
                M * ε ^ (-(10:ℝ)) * T^Θ := by
  obtain ⟨_,hinv,c,hc,hsm,hi,hp,hn,_,Θ,C,hΘ,hΘδ,hC,hmix⟩ :=
    bcr_level_one_spectral_data A δ ν hδ hδ₁ hδ₂ hν
  obtain ⟨H,hH,hint⟩ := bcr_mixing_integral μ
  obtain ⟨L,r,hL,hr,hr1,hK⟩ := bkSmallBump_sobolevTwo_bound μ
  refine ⟨c,Θ,C*L*L*H,L,r,hc,hΘ,hΘδ,by positivity,hL,hr,hr1,hinv,hn,?_⟩
  intro ε hε hεr
  obtain ⟨K,hB,hF,_,hsize⟩ := hK ε hε hεr
  obtain ⟨_,_,_,_,_,_,he,_⟩ := K.data 1 ⊤ 1
  have hP : K.base.size ≤ L * ε ^ (-(5:ℝ)) := by
    rw [SpinSmoothPair.size,← he,max_self]
    exact hsize
  have hb := bcr_projected_bump μ _ hsm.continuousOn hi hp hn hC hmix K.base hε hP
  refine ⟨K,hB,hF,hsize,?_⟩
  intro Φ Ψ T hT
  exact (hint hΘ hT (by positivity : 0 ≤ C*L*L*ε^(-(10:ℝ))) A Φ Ψ _ hb).trans_eq (by ring)

theorem bcr_open_ball (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {Φ Ψ : Set BisectorSphere} (hΦ : IsOpen Φ) (hΨ : IsOpen Ψ)
    {T : ℝ} (hT : 2 < T) : IsOpen (bisectorAmbientBall A Φ Ψ T) := by
  exact (bcr_bisector_kak_reduction μ A hΦ hΨ hT (spinRegular 1 μ) 0 0).1

/-- Cartan disintegration for arbitrary cap averages with one fixed Haar normalization. -/
theorem bcr_angular_integral (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ (m : Measure bkRayleighCompactSubgroup) (C : ℝ), IsProbabilityMeasure m ∧
      m.IsHaarMeasure ∧ 0 < C ∧ ∀ (A : BisectorCartan) {Φ Ψ : Set BisectorSphere},
      IsOpen Φ → IsOpen Ψ → ∀ {T : ℝ}, 2 < T →
      ∀ (ρ : BKUnitaryAction (SpinLp 1 μ)) (v w : SpinLp 1 μ),
    let KΦ : Set bkRayleighCompactSubgroup := {k | bkBoundaryAction k.val bkNorthPole ∈ Φ}
    let KΨ : Set bkRayleighCompactSubgroup := {k | bkBoundaryAction k.val bkNorthPole ∈ Ψ}
    let uΦ : SpinLp 1 μ := ∫ k in KΦ, ρ.operator k⁻¹.val w ∂m
    let uΨ : SpinLp 1 μ := ∫ k in KΨ, ρ.operator k⁻¹.val v ∂m
    IsOpen (bisectorAmbientBall A Φ Ψ T) ∧
    (∫ g in bisectorAmbientBall A Φ Ψ T, ⟪ρ.operator g v, w⟫_ℂ ∂μ) =
      (C : ℂ) * ∫ s in Ioo 2 T,
        ⟪ρ.operator (bkCartanRay (Real.arcosh (s / 2))) uΨ, uΦ⟫_ℂ * (Real.sqrt (s ^ 2 - 4) : ℂ) := by
  refine ⟨bcrKHaar,bcrHaarConst μ,inferInstance,inferInstance,bcrHaarConst_pos μ,?_⟩
  intro A Φ Ψ hΦ hΨ T hT ρ v w
  exact bcr_bisector_kak_reduction μ A hΦ hΨ hT ρ v w

end Kontorovich.ApollonianLocalGlobal
