module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import Kontorovich.Vendored.DZ.MeasureTheory.Sphere.HeightDistribution
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Bochner–Godement Spherical Spectral Measure and `V^K` Mixing Bounds for `SL₂(ℂ)`

Constructs the Bochner–Godement spherical spectral representation `BKSphericalSpectralRep`
for `K`-fixed vectors in any strongly continuous unitary representation `ρ : BKUnitaryAction V`
of `SL₂(ℂ)` via Gelfand duality on the commutative bi-`K`-invariant convolution `C⋆`-algebra
`bkConvAlg ρ ⊂ B(V^K)`, classifies all bounded real continuous spherical functions on `SL₂(ℂ)`
via the 1D radial integral equation `∫_{s-t}^{s+t} ψ = 2 ψ(s) ψ(t)` (`ψ'' = c ψ`), proves
spectral exclusion on `(s₀, 2]` from weak-containment absence via PVM localization, and
exports `bk_spherical_spectral_rep_exists`, `bk_kfixed_diag_mixing_bound`, and
`bk_kfixed_mixing_bound`.
-/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical ComplexConjugate CStarAlgebra ENNReal InnerProductSpace
  IsMulCommutative Matrix NNReal Topology
open Filter MeasureTheory Set
open Kontorovich.Vendored.DZ.ComplexFractionalInverse.RawSphereProjection

universe u

local instance (priority := low) mixingSpecRealNormedSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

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

local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-! ## Section 1: Haar Measures, Bi-`K`-Invariant Tests, and Commutative `C⋆`-Algebra -/

section HaarAndAlgebra

private def bkHaar : Measure BKSpinGroup := Classical.choose spin_haar_exists
private instance : bkHaar.IsHaarMeasure := Classical.choose_spec spin_haar_exists
private instance : bkHaar.IsMulRightInvariant := spin_right_invariant bkHaar

private def bkKHaar : Measure bkRayleighCompactSubgroup := TauCeti.haarProb bkRayleighCompactSubgroup
private instance : IsProbabilityMeasure bkKHaar := TauCeti.isProbabilityMeasure_haarProb _
private instance : bkKHaar.IsHaarMeasure := TauCeti.isHaarMeasure_haarProb _
private instance : bkKHaar.IsMulRightInvariant := TauCeti.isMulRightInvariant_haarProb _
private instance : bkKHaar.IsInvInvariant := TauCeti.isInvInvariant_haarProb _

private theorem bkHaar_map_anti_involution (τ : BKSpinGroup → BKSpinGroup)
    (hcont : Continuous τ) (hmul : ∀ g h, τ (g * h) = τ h * τ g) (hinv : ∀ g, τ (τ g) = g) :
    Measure.map τ bkHaar = bkHaar := by
  have hmeas : Measurable τ := hcont.measurable
  have : (Measure.map τ bkHaar).IsMulLeftInvariant := ⟨fun g => by
    rw [Measure.map_map (measurable_const_mul g) hmeas]
    have hcomp : ((fun x => g * x) ∘ τ) = τ ∘ (fun x => x * τ g) := funext fun x => by simp [hmul, hinv]
    rw [hcomp, ← Measure.map_map hmeas (measurable_mul_const (τ g)), map_mul_right_eq_self bkHaar (τ g)]⟩
  have : IsFiniteMeasureOnCompacts (Measure.map τ bkHaar) := ⟨fun K hK => by
    rw [Measure.map_apply hmeas hK.measurableSet]
    have hpre : τ ⁻¹' K = τ '' K := by
      ext x; exact ⟨fun h => ⟨τ x, h, hinv x⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ by simpa [hinv] using hy⟩
    rw [hpre]; exact (hK.image hcont).measure_lt_top⟩
  have : (Measure.map τ bkHaar).IsOpenPosMeasure := ⟨fun U hU hne => by
    rw [Measure.map_apply hmeas hU.measurableSet]
    exact (hU.preimage hcont).measure_ne_zero bkHaar (let ⟨y, hy⟩ := hne; ⟨τ y, by simpa [hinv] using hy⟩)⟩
  have : (Measure.map τ bkHaar).IsHaarMeasure := {}
  have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map τ bkHaar) bkHaar
  set c := Measure.haarScalarFactor (Measure.map τ bkHaar) bkHaar
  have hsq : Measure.map τ (Measure.map τ bkHaar) = bkHaar := by
    rw [Measure.map_map hmeas hmeas, show τ ∘ τ = id from funext hinv, Measure.map_id]
  have hc2 : (c * c : ℝ≥0) • bkHaar = bkHaar := by
    calc (c * c : ℝ≥0) • bkHaar = c • (c • bkHaar) := by rw [mul_smul]
      _ = c • Measure.map τ bkHaar := by rw [← hsmul]
      _ = Measure.map τ (c • bkHaar) := (Measure.map_smul c hmeas.aemeasurable).symm
      _ = Measure.map τ (Measure.map τ bkHaar) := by rw [← hsmul]
      _ = bkHaar := hsq
  obtain ⟨K, hKcomp, hKint⟩ := exists_compact_mem_nhds (1 : BKSpinGroup)
  have hKpos : bkHaar K ≠ 0 := fun h0 =>
    isOpen_interior.measure_ne_zero bkHaar ⟨1, mem_interior_iff_mem_nhds.mpr hKint⟩
      (le_antisymm ((measure_mono interior_subset).trans h0.le) bot_le)
  have hval := congrArg (fun ν : Measure BKSpinGroup => ν K) hc2
  simp only [FunLike.coe_smul, Pi.smul_apply] at hval
  have hcc : ((c * c : ℝ≥0) : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hKpos hKcomp.measure_lt_top.ne).mp (hval.trans (one_mul _).symm)
  have hc1 : c = 1 := by
    have hr : (c : ℝ) * (c : ℝ) = 1 := by simpa using congrArg NNReal.toReal (ENNReal.coe_inj.mp hcc)
    exact NNReal.coe_injective (by simp only [NNReal.coe_one]; nlinarith [c.coe_nonneg])
  rw [hsmul, hc1, one_smul]

private theorem bkHaar_map_inv : Measure.map Inv.inv bkHaar = bkHaar :=
  bkHaar_map_anti_involution Inv.inv continuous_inv mul_inv_rev inv_inv

private instance : bkHaar.IsInvInvariant := ⟨bkHaar_map_inv⟩

private theorem bkHaar_map_transpose : Measure.map bkTranspose bkHaar = bkHaar :=
  bkHaar_map_anti_involution bkTranspose
    ((Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuous_iff.mpr
      (continuous_matrix fun i j => (continuous_apply_apply j i).comp
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous))
    bkTranspose_mul (fun g => by ext i j; simp [bkTranspose])

/-- Bi-`K`-invariant continuous compactly supported complex test functions on `SL₂(ℂ)`. -/
private structure BKBiKTest where
  toFun : BKSpinGroup → ℂ
  continuous' : Continuous toFun
  compact' : HasCompactSupport toFun
  biK' : IsBiKInvariant toFun

private instance : CoeFun BKBiKTest (fun _ => BKSpinGroup → ℂ) := ⟨BKBiKTest.toFun⟩

private theorem BKBiKTest.ext {f₁ f₂ : BKBiKTest} (h : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁; cases f₂; cases h; rfl

private theorem BKBiKTest.integrable (f : BKBiKTest) : Integrable f bkHaar :=
  f.continuous'.integrable_of_hasCompactSupport f.compact'

private def BKBiKTest.conj (f : BKBiKTest) : BKBiKTest where
  toFun g := star (f g)
  continuous' := continuous_star.comp f.continuous'
  compact' := f.compact'.comp_left (star_zero ℂ)
  biK' k₁ k₂ g := by simp [f.biK' k₁ k₂ g]

private def BKBiKTest.conv (f₁ f₂ : BKBiKTest) : BKBiKTest where
  toFun := bkConvolve bkHaar f₁ f₂
  continuous' := by
    obtain ⟨M₂, hM₂⟩ := f₂.compact'.exists_bound_of_continuous f₂.continuous'
    have hbi : Integrable (fun h => ‖f₁ h‖ * M₂) bkHaar :=
      (f₁.continuous'.norm.mul continuous_const).integrable_of_hasCompactSupport
        ((f₁.compact'.comp_left norm_zero).mul_right)
    refine continuous_of_dominated (bound := fun h => ‖f₁ h‖ * M₂)
      (fun g => (f₁.continuous'.mul (f₂.continuous'.comp (continuous_inv.mul continuous_const))).aestronglyMeasurable)
      (fun g => Filter.Eventually.of_forall fun h => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM₂ (h⁻¹ * g)) (norm_nonneg _))
      hbi (Filter.Eventually.of_forall fun h => continuous_const.mul (f₂.continuous'.comp (continuous_const.mul continuous_id)))
  compact' := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((f₁.compact'.prod f₂.compact').image (continuous_fst.mul continuous_snd)) fun g hg => ?_
    by_contra hnot; apply hg; unfold bkConvolve
    have hz : ∀ h, f₁ h * f₂ (h⁻¹ * g) = 0 := fun h => by
      by_cases h1 : h ∈ tsupport f₁
      · by_cases h2 : h⁻¹ * g ∈ tsupport f₂
        · exact (hnot ⟨(h, h⁻¹ * g), ⟨h1, h2⟩, by simp⟩).elim
        · rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    simp [hz]
  biK' := bkConvolve_biKInvariant bkHaar f₁.biK' f₂.biK'

private theorem bkCartanT_continuous : Continuous bkCartanT := by
  have hf : Continuous bkFrobenius := by
    unfold bkFrobenius; apply Continuous.sqrt
    have hsum : ∀ (i j : Fin 2), Continuous (fun g : BKSpinGroup => ‖(g : BisectorMatrix) i j‖ ^ 2) := fun i j =>
      (((continuous_apply_apply i j).comp
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous).norm).pow 2
    simp only [Fin.sum_univ_two]
    exact ((hsum 0 0).add (hsum 0 1)).add ((hsum 1 0).add (hsum 1 1))
  have hz : Continuous bkCartanZ := (hf.pow 2).div_const 2
  exact Continuous.log (hz.add ((hz.pow 2).sub continuous_const).sqrt) fun g => by
    linarith [one_le_bkCartanZ g, Real.sqrt_nonneg (bkCartanZ g ^ 2 - 1)]

private theorem bkCartanT_biKInvariant : IsBiKInvariant bkCartanT := fun k₁ k₂ g => by
  have hsq : bisectorFrobeniusSq (k₁.val * g * k₂.val) = bisectorFrobeniusSq g := by
    rw [bk_rayleigh_frobenius_trace, bk_rayleigh_frobenius_trace]
    have hM : (k₁.val : BisectorMatrix)ᴴ * (k₁.val : BisectorMatrix) = 1 := k₁.property
    have hB : (k₂.val : BisectorMatrix) * (k₂.val : BisectorMatrix)ᴴ = 1 := bk_rayleigh_compact_mul_adjoint k₂
    have hcoe : ((k₁.val * g * k₂.val : BKSpinGroup) : BisectorMatrix) =
        (k₁.val : BisectorMatrix) * (g : BisectorMatrix) * (k₂.val : BisectorMatrix) := by
      simp [Matrix.SpecialLinearGroup.coe_mul]
    rw [hcoe]
    refine congrArg Complex.re ?_
    calc (((k₁.val : BisectorMatrix) * (g : BisectorMatrix) * (k₂.val : BisectorMatrix))ᴴ *
          ((k₁.val : BisectorMatrix) * (g : BisectorMatrix) * (k₂.val : BisectorMatrix))).trace
        = ((k₂.val : BisectorMatrix)ᴴ * ((g : BisectorMatrix)ᴴ *
            (((k₁.val : BisectorMatrix)ᴴ * (k₁.val : BisectorMatrix)) * (g : BisectorMatrix))) *
            (k₂.val : BisectorMatrix)).trace := by simp [Matrix.conjTranspose_mul, mul_assoc]
      _ = ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)).trace := by rw [hM, one_mul, Matrix.trace_mul_cycle, hB, one_mul]
  have hf : bkFrobenius (k₁.val * g * k₂.val) = bkFrobenius g := by
    unfold bkFrobenius; simp only [Complex.sq_norm] at hsq ⊢; exact congrArg Real.sqrt hsq
  simp only [bkCartanT, bkCartanZ, hf]

private theorem bkCartanA_continuous : Continuous bkCartanA := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.continuous_iff.mpr ?_
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · change Continuous fun t : ℝ => ((Real.exp (t / 2) : ℝ) : ℂ); fun_prop
  · change Continuous fun _ : ℝ => (0 : ℂ); exact continuous_const
  · change Continuous fun _ : ℝ => (0 : ℂ); exact continuous_const
  · change Continuous fun t : ℝ => ((Real.exp (-(t / 2)) : ℝ) : ℂ); fun_prop

private theorem bkCartanA_zero : bkCartanA 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bkCartanA]

private def bkRadialTentRaw (t₀ δ : ℝ) (g : BKSpinGroup) : ℝ :=
  max 0 (1 - |bkCartanT g - t₀| / δ)

private theorem bkRadialTentRaw_continuous (t₀ δ : ℝ) : Continuous (bkRadialTentRaw t₀ δ) :=
  continuous_const.max (continuous_const.sub ((bkCartanT_continuous.sub continuous_const).abs.div_const δ))

private theorem bkRadialTentRaw_compact (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (bkRadialTentRaw t₀ δ) := by
  let R := 2 * Real.cosh (|t₀| + δ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_spin_radial_le R) fun g hg => ?_
  have hpos : 0 < 1 - |bkCartanT g - t₀| / δ := by
    by_contra hle; exact hg (by simp [bkRadialTentRaw, max_eq_left (not_lt.mp hle)])
  have htd : bkCartanT g ≤ |t₀| + δ := by
    have h1 : |bkCartanT g - t₀| < δ := (div_lt_one hδ).mp (by linarith)
    have h2 := (abs_sub_lt_iff.mp h1).1
    linarith [le_abs_self t₀]
  change bisectorFrobeniusSq g ≤ R
  have hf : bisectorFrobeniusSq g = bkFrobenius g ^ 2 := by
    rw [bkFrobenius_sq_eq]; unfold bisectorFrobeniusSq; simp [Complex.sq_norm]
  rw [hf, ← two_mul_cosh_bkCartanT]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr
    (by rw [abs_of_nonneg (bkCartanT_nonneg g), abs_of_nonneg (by positivity)]; exact htd)) (by norm_num)

private theorem bkRadialTentRaw_integral_pos {t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ) :
    0 < ∫ g, bkRadialTentRaw t₀ δ g ∂bkHaar := by
  have hc := bkRadialTentRaw_continuous t₀ δ
  have hi : Integrable (bkRadialTentRaw t₀ δ) bkHaar :=
    hc.integrable_of_hasCompactSupport (bkRadialTentRaw_compact t₀ hδ)
  rw [integral_pos_iff_support_of_nonneg (fun _ => by unfold bkRadialTentRaw; exact le_max_left _ _) hi]
  exact (isOpen_ne_fun hc continuous_const).measure_pos bkHaar ⟨bkCartanA t₀, by
    simp [bkRadialTentRaw, bkCartanT_bkCartanA ht₀]⟩

private def bkRadialBump {t₀ δ : ℝ} (_ht₀ : 0 ≤ t₀) (hδ : 0 < δ) : BKBiKTest where
  toFun g := (((∫ h, bkRadialTentRaw t₀ δ h ∂bkHaar)⁻¹ * bkRadialTentRaw t₀ δ g : ℝ) : ℂ)
  continuous' := Complex.continuous_ofReal.comp (continuous_const.mul (bkRadialTentRaw_continuous t₀ δ))
  compact' := ((bkRadialTentRaw_compact t₀ hδ).mul_left).comp_left Complex.ofReal_zero
  biK' k₁ k₂ g := by simp [bkRadialTentRaw, bkCartanT_biKInvariant k₁ k₂ g]

private theorem bkRadialBump_integral {t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ) :
    (∫ g, bkRadialBump ht₀ hδ g ∂bkHaar) = 1 := by
  have hpos := bkRadialTentRaw_integral_pos ht₀ hδ
  change (∫ g, (((∫ h, bkRadialTentRaw t₀ δ h ∂bkHaar)⁻¹ * bkRadialTentRaw t₀ δ g : ℝ) : ℂ) ∂bkHaar) = 1
  rw [integral_complex_ofReal, integral_const_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

private theorem bkRadialBump_norm_integral {t₀ δ : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ) :
    (∫ g, ‖bkRadialBump ht₀ hδ g‖ ∂bkHaar) = 1 := by
  have hpos := bkRadialTentRaw_integral_pos ht₀ hδ
  have hnn (g : BKSpinGroup) : ‖bkRadialBump ht₀ hδ g‖ =
      (∫ h, bkRadialTentRaw t₀ δ h ∂bkHaar)⁻¹ * bkRadialTentRaw t₀ δ g := by
    change ‖(((∫ h, bkRadialTentRaw t₀ δ h ∂bkHaar)⁻¹ * bkRadialTentRaw t₀ δ g : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le)
      (by unfold bkRadialTentRaw; exact le_max_left _ _))]
  simp_rw [hnn, integral_const_mul, inv_mul_cancel₀ hpos.ne']

private theorem bkRadialBump_avg_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {t₀ δ ε : ℝ} (ht₀ : 0 ≤ t₀) (hδ : 0 < δ) (_hε : 0 ≤ ε)
    {F : BKSpinGroup → E} (_ : Continuous F)
    (hclose : ∀ g, |bkCartanT g - t₀| < δ → ‖F g‖ ≤ ε) :
    ‖∫ g, bkRadialBump ht₀ hδ g • F g ∂bkHaar‖ ≤ ε := by
  have hbd : ∀ g, ‖bkRadialBump ht₀ hδ g • F g‖ ≤ ‖bkRadialBump ht₀ hδ g‖ * ε := fun g => by
    rw [norm_smul]
    by_cases htg : |bkCartanT g - t₀| < δ
    · exact mul_le_mul_of_nonneg_left (hclose g htg) (norm_nonneg _)
    · have hr0 : bkRadialTentRaw t₀ δ g = 0 := by
        unfold bkRadialTentRaw; rw [max_eq_left]; have := (one_le_div hδ).mpr (not_lt.mp htg); linarith
      have hf0 : bkRadialBump ht₀ hδ g = 0 := by
        change (((∫ h, bkRadialTentRaw t₀ δ h ∂bkHaar)⁻¹ * bkRadialTentRaw t₀ δ g : ℝ) : ℂ) = 0
        rw [hr0, mul_zero, Complex.ofReal_zero]
      simp [hf0]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    ((bkRadialBump ht₀ hδ).integrable.norm.mul_const ε) (Filter.Eventually.of_forall hbd)).trans ?_)
  rw [integral_mul_const, bkRadialBump_norm_integral ht₀ hδ, one_mul]

private theorem eq_zero_of_integral_bkBiKTest_eq_zero {h : BKSpinGroup → ℂ}
    (hc : Continuous h) (hbi : IsBiKInvariant h)
    (hzero : ∀ f : BKBiKTest, (∫ g, f g * h g ∂bkHaar) = 0) : ∀ g, h g = 0 := by
  intro g₀; by_contra hne
  let t₀ := bkCartanT g₀
  have ht₀ : 0 ≤ t₀ := bkCartanT_nonneg g₀
  have hg₀ : h g₀ = h (bkCartanA t₀) := hbi.eq_cartanA g₀
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    ((hc.comp bkCartanA_continuous).continuousAt (x := t₀))
    (‖h g₀‖ / 2) (half_pos (norm_pos_iff.mpr hne))
  let f := bkRadialBump ht₀ hδ
  have hi1 : Integrable (fun g => f g * h g₀) bkHaar := f.integrable.mul_const _
  have hi2 : Integrable (fun g => f g * h g) bkHaar :=
    (f.continuous'.mul hc).integrable_of_hasCompactSupport f.compact'.mul_right
  have heq : (∫ g, f g • (h g₀ - h g) ∂bkHaar) = h g₀ := by
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hi1 hi2, integral_mul_const, bkRadialBump_integral, one_mul, hzero f, sub_zero]
  have hle := bkRadialBump_avg_norm_le ht₀ hδ (by positivity : 0 ≤ ‖h g₀‖ / 2)
    (F := fun g => h g₀ - h g) ((continuous_const (y := h g₀)).sub hc) fun g htg => by
      change ‖h g₀ - h g‖ ≤ ‖h g₀‖ / 2
      conv_lhs => rw [hg₀, hbi.eq_cartanA g]
      rw [← dist_eq_norm, dist_comm]
      exact (hclose (by simpa [Real.dist_eq] using htg)).le
  rw [heq] at hle; linarith [norm_pos_iff.mpr hne]

section ConvolutionOperators

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private instance bkKFixedSubspace_completeSpace (ρ : BKUnitaryAction V) :
    CompleteSpace (bkKFixedSubspace ρ) :=
  (bkKFixedSubspace_isClosed ρ).completeSpace_coe

omit [CompleteSpace V] in
private theorem bkConv_integrable (ρ : BKUnitaryAction V) (f : BKBiKTest) (v : V) :
    Integrable (fun g => f g • ρ.operator g v) bkHaar :=
  (f.continuous'.smul (ρ.strong_continuous v)).integrable_of_hasCompactSupport f.compact'.smul_right

/-- The bounded convolution operator `T_f : V^K →L[ℂ] V^K` for `f : BKBiKTest`. -/
private def bkConvOp (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨∫ g, f g • ρ.operator g v.1 ∂bkHaar, fun k => by
        let Tk : V →L[ℝ] V := (ρ.operator k.val).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
        change Tk (∫ g, f g • ρ.operator g v.1 ∂bkHaar) = _
        rw [← Tk.integral_comp_comm (bkConv_integrable ρ f v.1)]
        have hstep : (fun g => Tk (f g • ρ.operator g v.1)) =
            fun g => f (k.val * g) • ρ.operator (k.val * g) v.1 := funext fun g => by
          have hfk : f (k.val * g) = f g := by simpa using f.biK' k 1 g
          change ρ.operator k.val (f g • ρ.operator g v.1) = _
          rw [map_smul, ← ρ.map_mul, hfk]
        rw [hstep, integral_mul_left_eq_self (μ := bkHaar) (fun h => f h • ρ.operator h v.1) k.val]⟩
      map_add' := fun u w => Subtype.ext <| by
        simpa [map_add, smul_add] using
          integral_add (bkConv_integrable ρ f u.1) (bkConv_integrable ρ f w.1)
      map_smul' := fun c u => Subtype.ext <| by
        simpa [map_smul, smul_comm c] using
          (integral_smul c (fun g => f g • ρ.operator g u.1) (μ := bkHaar)) }
    (∫ g, ‖f g‖ ∂bkHaar) fun v => by
      change ‖∫ g, f g • ρ.operator g v.1 ∂bkHaar‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (fun g => ‖f g • ρ.operator g v.1‖) = fun g => ‖f g‖ * ‖v‖ := funext fun g => by
        rw [norm_smul, (ρ.operator g).norm_map]; rfl
      rw [heq, integral_mul_const]

private theorem bkConvOp_norm_le (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    ‖bkConvOp ρ f‖ ≤ ∫ g, ‖f g‖ ∂bkHaar :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

private theorem bkConvOp_inner (ρ : BKUnitaryAction V) (f : BKBiKTest) (u w : bkKFixedSubspace ρ) :
    ⟪u, bkConvOp ρ f w⟫_ℂ = ∫ g, f g * ⟪u.1, ρ.operator g w.1⟫_ℂ ∂bkHaar := by
  change ⟪u.1, ∫ g, f g • ρ.operator g w.1 ∂bkHaar⟫_ℂ = _
  rw [← integral_inner (bkConv_integrable ρ f w.1) u.1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by dsimp only; rw [inner_smul_right])

omit [CompleteSpace V] in
private theorem bkKFixed_inner_symm (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ) (g : BKSpinGroup) :
    ⟪u.1, ρ.operator g u.1⟫_ℂ = ⟪ρ.operator g u.1, u.1⟫_ℂ := by
  have hbi : IsBiKInvariant (fun x => ⟪ρ.operator x u.1, u.1⟫_ℂ) := fun k₁ k₂ x => by
    dsimp only
    rw [ρ.map_mul, ρ.map_mul, u.2 k₂, bkUnitaryAction_inner_inv, ← Subgroup.coe_inv, u.2 k₁⁻¹]
  rw [← inv_inv g, ← bkUnitaryAction_inner_inv, inv_inv]
  exact hbi.inv_eq g

private theorem bkConvOp_mul (ρ : BKUnitaryAction V) (f₁ f₂ : BKBiKTest) :
    bkConvOp ρ f₁ * bkConvOp ρ f₂ = bkConvOp ρ (f₁.conv f₂) := by
  ext1 u; apply ext_inner_left ℂ; intro w
  change ⟪w, bkConvOp ρ f₁ (bkConvOp ρ f₂ u)⟫_ℂ = ⟪w, bkConvOp ρ (f₁.conv f₂) u⟫_ℂ
  rw [bkConvOp_inner, bkConvOp_inner]
  have hinner (g : BKSpinGroup) :
      ⟪w.1, ρ.operator g (bkConvOp ρ f₂ u).1⟫_ℂ =
        ∫ h, f₂ h * ⟪w.1, ρ.operator (g * h) u.1⟫_ℂ ∂bkHaar := by
    rw [← inv_inv g, ← bkUnitaryAction_inner_inv, inv_inv]
    change ⟪ρ.operator g⁻¹ w.1, ∫ h, f₂ h • ρ.operator h u.1 ∂bkHaar⟫_ℂ = _
    rw [← integral_inner (bkConv_integrable ρ f₂ u.1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [inner_smul_right, bkUnitaryAction_inner_inv, inv_inv, ← ρ.map_mul]
  simp_rw [hinner, ← integral_const_mul]
  have hshift (g : BKSpinGroup) :
      (∫ h, f₁ g * (f₂ h * ⟪w.1, ρ.operator (g * h) u.1⟫_ℂ) ∂bkHaar) =
        ∫ x, f₁ g * (f₂ (g⁻¹ * x) * ⟪w.1, ρ.operator x u.1⟫_ℂ) ∂bkHaar := by
    rw [← integral_mul_left_eq_self (μ := bkHaar)
      (fun x => f₁ g * (f₂ (g⁻¹ * x) * ⟪w.1, ρ.operator x u.1⟫_ℂ)) g]
    simp only [inv_mul_cancel_left]
  simp_rw [hshift]
  have hF : Integrable (fun p : BKSpinGroup × BKSpinGroup =>
      f₁ p.1 * (f₂ (p.1⁻¹ * p.2) * ⟪w.1, ρ.operator p.2 u.1⟫_ℂ)) (bkHaar.prod bkHaar) := by
    have hc : Continuous (fun p : BKSpinGroup × BKSpinGroup =>
        f₁ p.1 * (f₂ (p.1⁻¹ * p.2) * ⟪w.1, ρ.operator p.2 u.1⟫_ℂ)) :=
      (f₁.continuous'.comp continuous_fst).mul
        ((f₂.continuous'.comp ((continuous_inv.comp continuous_fst).mul continuous_snd)).mul
          (continuous_const.inner ((ρ.strong_continuous u.1).comp continuous_snd)))
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      ((f₁.compact'.prod f₂.compact').image (continuous_fst.prodMk (continuous_fst.mul continuous_snd)))
      fun p hp => by
        by_contra hnot; apply hp
        by_cases h1 : p.1 ∈ tsupport f₁
        · by_cases h2 : p.1⁻¹ * p.2 ∈ tsupport f₂
          · exact (hnot ⟨(p.1, p.1⁻¹ * p.2), ⟨h1, h2⟩, Prod.ext rfl (by simp)⟩).elim
          · simp [image_eq_zero_of_notMem_tsupport h2]
        · simp [image_eq_zero_of_notMem_tsupport h1])
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  simp_rw [← mul_assoc]
  rw [integral_mul_const]; rfl

private theorem bkConvOp_star (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    star (bkConvOp ρ f) = bkConvOp ρ f.conj := by
  ext1 u; apply ext_inner_left ℂ; intro w
  change ⟪w, ContinuousLinearMap.adjoint (bkConvOp ρ f) u⟫_ℂ = ⟪w, bkConvOp ρ f.conj u⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, bkConvOp_inner,
    ← integral_inv_eq_self (μ := bkHaar) (fun g => f.conj g * ⟪w.1, ρ.operator g u.1⟫_ℂ)]
  have h1 : ⟪bkConvOp ρ f w, u⟫_ℂ = star ⟪u, bkConvOp ρ f w⟫_ℂ := (inner_conj_symm _ _).symm
  rw [h1, bkConvOp_inner, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  dsimp only [BKBiKTest.conj]
  rw [f.biK'.inv_eq, map_mul, inner_conj_symm, bkUnitaryAction_inner_inv, ← Complex.star_def]

private theorem bkConvOp_comm (ρ : BKUnitaryAction V) (f₁ f₂ : BKBiKTest) :
    Commute (bkConvOp ρ f₁) (bkConvOp ρ f₂) := by
  change bkConvOp ρ f₁ * bkConvOp ρ f₂ = bkConvOp ρ f₂ * bkConvOp ρ f₁
  rw [bkConvOp_mul, bkConvOp_mul]
  congr 1; exact BKBiKTest.ext (bkConvolve_comm_of_biKInvariant bkHaar bkHaar_map_transpose f₁.biK' f₂.biK')

private instance bkCLM_isTopologicalRing (ρ : BKUnitaryAction V) :
    IsTopologicalRing (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) inferInstance

private instance bkCLM_continuousStar (ρ : BKUnitaryAction V) :
    ContinuousStar (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) :=
  ⟨(ContinuousLinearMap.adjoint (E := bkKFixedSubspace ρ)).continuous⟩

private def bkConvAlg (ρ : BKUnitaryAction V) :
    StarSubalgebra ℂ (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) :=
  (StarAlgebra.adjoin ℂ (Set.range (bkConvOp ρ))).topologicalClosure

private instance bkConvAlg_isClosed (ρ : BKUnitaryAction V) :
    IsClosed (bkConvAlg ρ : Set (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ)) :=
  StarSubalgebra.isClosed_topologicalClosure _

private instance bkConvAlg_isMulCommutative (ρ : BKUnitaryAction V) :
    IsMulCommutative (bkConvAlg ρ) := by
  have hnorm : ∀ x ∈ Set.range (bkConvOp ρ), IsStarNormal x := by
    rintro _ ⟨f, rfl⟩; exact ⟨by rw [bkConvOp_star]; exact bkConvOp_comm ρ f.conj f⟩
  have hcomm : (Set.range (bkConvOp ρ)).Pairwise Commute := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ _; exact bkConvOp_comm ρ f₁ f₂
  have _ := CStarAlgebra.isMulCommutative_adjoin (A := bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) hnorm hcomm
  have hcl := Subalgebra.isMulCommutative_topologicalClosure (StarAlgebra.adjoin ℂ (Set.range (bkConvOp ρ))).toSubalgebra
  exact ⟨⟨fun a b => Subtype.ext <| congrArg Subtype.val (hcl.1.1 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)⟩⟩

private instance bkConvAlg_commCStarAlgebra (ρ : BKUnitaryAction V) :
    CommCStarAlgebra (bkConvAlg ρ) where
  mul_comm := mul_comm

private instance bkConvAlg_realNormedSpace (ρ : BKUnitaryAction V) :
    NormedSpace ℝ (bkConvAlg ρ) :=
  NormedSpace.restrictScalars ℝ ℂ (bkConvAlg ρ)

private def bkConvMem (ρ : BKUnitaryAction V) (f : BKBiKTest) : bkConvAlg ρ :=
  ⟨bkConvOp ρ f, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨f, rfl⟩)⟩

private theorem bkConvMem_norm (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    ‖bkConvMem ρ f‖ = ‖bkConvOp ρ f‖ := rfl

private abbrev BKSpec (ρ : BKUnitaryAction V) := ↥(WeakDual.characterSpace ℂ (bkConvAlg ρ))

private instance bkSpecMeasurableSpace (ρ : BKUnitaryAction V) :
    MeasurableSpace (BKSpec ρ) := borel (BKSpec ρ)

private instance bkSpecBorelSpace (ρ : BKUnitaryAction V) :
    BorelSpace (BKSpec ρ) := ⟨rfl⟩

private theorem bkSpec_norm_apply_le {ρ : BKUnitaryAction V} (χ : BKSpec ρ) (a : bkConvAlg ρ) :
    ‖χ a‖ ≤ ‖a‖ := by
  have h1 : ‖(1 : bkConvAlg ρ)‖ ≤ 1 := by
    change ‖ContinuousLinearMap.id ℂ (bkKFixedSubspace ρ)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  exact (AlgHom.norm_apply_le_self_mul_norm_one χ a).trans
    (mul_le_of_le_one_right (norm_nonneg _) h1)

private def bkSpecRep (ρ : BKUnitaryAction V) :
    C(BKSpec ρ, ℂ) →⋆ₐ[ℂ] (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) :=
  (bkConvAlg ρ).subtype.comp (gelfandStarTransform (bkConvAlg ρ)).symm.toStarAlgHom

private theorem bkSpecRep_gelfand (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    bkSpecRep ρ (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ f)) = bkConvOp ρ f := by
  simp [bkSpecRep, bkConvMem]

private def bkSpecMeas (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ) : Measure (BKSpec ρ) :=
  StarAlgHom.representationDiagMeasure (bkSpecRep ρ) u

private def bkApproxId (n : ℕ) : BKBiKTest :=
  bkRadialBump (le_refl 0) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))

private theorem bkConvOp_approxId_tendsto (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ) :
    Tendsto (fun n : ℕ => bkConvOp ρ (bkApproxId n) u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (((ρ.strong_continuous u.1).comp bkCartanA_continuous).continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hδn : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; nlinarith
  have hdiff : (bkConvOp ρ (bkApproxId n) u).1 - u.1 =
      ∫ g, bkApproxId n g • (ρ.operator g u.1 - u.1) ∂bkHaar := by
    have hi2 : Integrable (fun g => bkApproxId n g • u.1) bkHaar := (bkApproxId n).integrable.smul_const u.1
    simp_rw [smul_sub]
    rw [integral_sub (bkConv_integrable ρ (bkApproxId n) u.1) hi2, integral_smul_const]
    have h1 : (∫ g, bkApproxId n g ∂bkHaar) = 1 := bkRadialBump_integral _ _
    rw [h1, one_smul]; rfl
  change dist (bkConvOp ρ (bkApproxId n) u) u < ε
  rw [Subtype.dist_eq, dist_eq_norm, hdiff]
  refine (bkRadialBump_avg_norm_le (le_refl 0) (by positivity) (by positivity : 0 ≤ ε / 2)
    (F := fun g => ρ.operator g u.1 - u.1) ((ρ.strong_continuous u.1).sub continuous_const)
    fun g htg => ?_).trans_lt (half_lt_self hε)
  obtain ⟨k₁, k₂, hg⟩ := bkCartanKAK g
  have heq : ρ.operator g u.1 - u.1 = ρ.operator k₁.val (ρ.operator (bkCartanA (bkCartanT g)) u.1 - u.1) := by
    nth_rw 1 [hg]; rw [ρ.map_mul, ρ.map_mul, u.2 k₂, map_sub, u.2 k₁]
  rw [heq, (ρ.operator k₁.val).norm_map]
  have htg' : bkCartanT g < 1 / ((n : ℝ) + 1) := by simpa [sub_zero, abs_of_nonneg (bkCartanT_nonneg g)] using htg
  have hcl := hclose (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (bkCartanT_nonneg g)]; exact htg'.trans hδn)
  simpa [dist_eq_norm, bkCartanA_zero, ρ.map_one] using hcl.le

private def bkSpecNondeg (ρ : BKUnitaryAction V) : Set (BKSpec ρ) :=
  {χ | ∃ f : BKBiKTest, χ (bkConvMem ρ f) ≠ 0}

private theorem bkSpecNondeg_isOpen (ρ : BKUnitaryAction V) : IsOpen (bkSpecNondeg ρ) := by
  have heq : bkSpecNondeg ρ = ⋃ f : BKBiKTest, {χ : BKSpec ρ | χ (bkConvMem ρ f) ≠ 0} := by
    ext χ; simp [bkSpecNondeg]
  rw [heq]
  exact isOpen_iUnion fun f => isOpen_ne_fun (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ f)).continuous continuous_const

private theorem bkSpecMeas_compl_nondeg_eq_zero (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ) :
    bkSpecMeas ρ u (bkSpecNondeg ρ)ᶜ = 0 := by
  have : IsFiniteMeasure (bkSpecMeas ρ u) :=
    StarAlgHom.isFiniteMeasure_representationDiagMeasure (bkSpecRep ρ) u
  have hlim : Tendsto (fun n => (⟪u, bkConvOp ρ (bkApproxId n) u⟫_ℂ).re) atTop (𝓝 (‖u‖ ^ 2)) := by
    have h1 := (Continuous.inner (𝕜 := ℂ) (continuous_const (y := u)) continuous_id).continuousAt.tendsto.comp
      (bkConvOp_approxId_tendsto ρ u)
    have h2 := Complex.continuous_re.continuousAt.tendsto.comp h1
    simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using h2
  have hle : ∀ n, (⟪u, bkConvOp ρ (bkApproxId n) u⟫_ℂ).re ≤ (bkSpecMeas ρ u).real (bkSpecNondeg ρ) := fun n => by
    let μu := bkSpecMeas ρ u
    have hspec := StarAlgHom.integral_representationDiagMeasure (bkSpecRep ρ) u
      (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ (bkApproxId n)))
    rw [bkSpecRep_gelfand] at hspec
    have hnorm : ∀ χ : BKSpec ρ, ‖χ (bkConvMem ρ (bkApproxId n))‖ ≤ 1 := fun χ =>
      (bkSpec_norm_apply_le χ _).trans
        ((bkConvMem_norm ρ _ ▸ bkConvOp_norm_le ρ (bkApproxId n)).trans_eq (bkRadialBump_norm_integral _ _))
    have hre : (⟪u, bkConvOp ρ (bkApproxId n) u⟫_ℂ).re ≤
        ∫ _ in bkSpecNondeg ρ, (1 : ℝ) ∂μu := by
      rw [← hspec]
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      conv_rhs => rw [← integral_indicator (bkSpecNondeg_isOpen ρ).measurableSet]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_const (1 : ℝ)).indicator (bkSpecNondeg_isOpen ρ).measurableSet)
        (Filter.Eventually.of_forall fun χ => ?_)
      by_cases hχ : χ ∈ bkSpecNondeg ρ
      · simp [Set.indicator_of_mem hχ]; exact hnorm χ
      · have h0 : χ (bkConvMem ρ (bkApproxId n)) = 0 := by by_contra hne; exact hχ ⟨bkApproxId n, hne⟩
        simp [Set.indicator_of_notMem hχ, h0]
    simpa [μu, setIntegral_const, smul_eq_mul, mul_one] using hre
  have hge := le_of_tendsto hlim (Filter.Eventually.of_forall hle)
  have htot : (bkSpecMeas ρ u).real Set.univ = ‖u‖ ^ 2 :=
    StarAlgHom.representationDiagMeasure_real_univ (bkSpecRep ρ) u
  have hcompl : (bkSpecMeas ρ u).real (bkSpecNondeg ρ)ᶜ = 0 := by
    have hadd := measureReal_add_measureReal_compl (μ := bkSpecMeas ρ u) (bkSpecNondeg_isOpen ρ).measurableSet
    linarith [measureReal_nonneg (μ := bkSpecMeas ρ u) (s := (bkSpecNondeg ρ)ᶜ)]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hcompl

end ConvolutionOperators

end HaarAndAlgebra

/-! ## Section 2: Character Spherical Functions and Functional Equation -/

section CharacterSpherical

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def bkBiKShift (f : BKBiKTest) (g : BKSpinGroup) : BKBiKTest where
  toFun h := ∫ k : bkRayleighCompactSubgroup, f (g⁻¹ * k.val * h) ∂bkKHaar
  continuous' := by
    obtain ⟨M, hM⟩ := f.compact'.exists_bound_of_continuous f.continuous'
    refine continuous_of_dominated (bound := fun _ => M)
      (fun h => (f.continuous'.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).aestronglyMeasurable)
      (fun h => Filter.Eventually.of_forall fun k => hM _) (integrable_const M)
      (Filter.Eventually.of_forall fun k => f.continuous'.comp (continuous_const.mul continuous_id))
  compact' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((isCompact_univ : IsCompact (Set.univ : Set bkRayleighCompactSubgroup)).prod f.compact').image
        (((continuous_inv.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_const (y := g))).mul continuous_snd))
      fun h hh => ?_
    by_contra hnot; apply hh
    have hz : ∀ k : bkRayleighCompactSubgroup, f (g⁻¹ * k.val * h) = 0 := fun k =>
      image_eq_zero_of_notMem_tsupport fun hmem =>
        hnot ⟨(k, g⁻¹ * k.val * h), ⟨Set.mem_univ _, hmem⟩, by dsimp only [Pi.mul_apply, Function.comp_apply]; group⟩
    simp [hz]
  biK' k₁ k₂ h := by
    dsimp only
    rw [← integral_mul_right_eq_self (μ := bkKHaar) (fun k : bkRayleighCompactSubgroup => f (g⁻¹ * k.val * h)) k₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have := f.biK' 1 k₂ (g⁻¹ * (k.val * k₁.val) * h)
    simpa only [Subgroup.coe_mul, Subgroup.coe_one, one_mul, mul_assoc] using this

private theorem bkBiKShift_conv_eq (f₁ f₂ : BKBiKTest) (g : BKSpinGroup) :
    (bkBiKShift f₁ g).conv f₂ = bkBiKShift (f₁.conv f₂) g := by
  apply BKBiKTest.ext; funext x
  change (∫ y, (∫ k : bkRayleighCompactSubgroup, f₁ (g⁻¹ * k.val * y) ∂bkKHaar) * f₂ (y⁻¹ * x) ∂bkHaar) =
    ∫ k : bkRayleighCompactSubgroup, ∫ u, f₁ u * f₂ (u⁻¹ * (g⁻¹ * k.val * x)) ∂bkHaar ∂bkKHaar
  have hF : Integrable (fun p : BKSpinGroup × bkRayleighCompactSubgroup =>
      f₁ (g⁻¹ * p.2.val * p.1) * f₂ (p.1⁻¹ * x)) (bkHaar.prod bkKHaar) := by
    have hc : Continuous (fun p : BKSpinGroup × bkRayleighCompactSubgroup =>
        f₁ (g⁻¹ * p.2.val * p.1) * f₂ (p.1⁻¹ * x)) :=
      (f₁.continuous'.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)).mul
        (f₂.continuous'.comp ((continuous_inv.comp continuous_fst).mul continuous_const))
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      ((f₂.compact'.image ((continuous_const (y := x)).mul continuous_inv)).prod isCompact_univ) fun p hp =>
        ⟨by by_contra hnot; apply hp
            have h0 : f₂ (p.1⁻¹ * x) = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm =>
                hnot ⟨p.1⁻¹ * x, hm, by dsimp only [Pi.mul_apply]; group⟩
            simp [h0], Set.mem_univ _⟩)
  simp_rw [← integral_mul_const]; rw [integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  dsimp only
  rw [← integral_mul_left_eq_self (μ := bkHaar) (fun u => f₁ u * f₂ (u⁻¹ * (g⁻¹ * k.val * x))) (g⁻¹ * k.val)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have harg : (g⁻¹ * k.val * y)⁻¹ * (g⁻¹ * k.val * x) = y⁻¹ * x := by group
  dsimp only; rw [harg]

private theorem bkBiKShift_L1_continuous (f : BKBiKTest) (g₀ : BKSpinGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 g₀, ∀ g ∈ U, (∫ h, ‖bkBiKShift f g h - bkBiKShift f g₀ h‖ ∂bkHaar) < ε := by
  obtain ⟨U, hUcomp, hg₀U⟩ := exists_compact_mem_nhds g₀
  let S : Set BKSpinGroup := (fun p : BKSpinGroup × bkRayleighCompactSubgroup × BKSpinGroup =>
      p.2.1.val⁻¹ * p.1 * p.2.2) '' (U ×ˢ (Set.univ ×ˢ tsupport f))
  have hScomp : IsCompact S := (hUcomp.prod (isCompact_univ.prod f.compact')).image
    (((continuous_inv.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
      continuous_fst).mul (continuous_snd.comp continuous_snd))
  let M := (bkHaar S).toReal + 1
  have hMpos : 0 < M := by positivity
  let F : BKSpinGroup × (bkRayleighCompactSubgroup × BKSpinGroup) → ℂ :=
    fun p => f (p.1⁻¹ * p.2.1.val * p.2.2)
  have hFcont : Continuous F :=
    f.continuous'.comp (((continuous_inv.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_snd.comp continuous_snd))
  have hloc : ∀ q : bkRayleighCompactSubgroup × BKSpinGroup,
      ∃ (Vg : Set BKSpinGroup) (Wq : Set (bkRayleighCompactSubgroup × BKSpinGroup)),
        IsOpen Vg ∧ g₀ ∈ Vg ∧ IsOpen Wq ∧ q ∈ Wq ∧
        ∀ g ∈ Vg, ∀ q' ∈ Wq, ‖F (g, q') - F (g₀, q')‖ < ε / (2 * M) := fun q => by
    have hcont_at : ContinuousAt F (g₀, q) := hFcont.continuousAt
    rw [ContinuousAt, Metric.tendsto_nhds] at hcont_at
    have hmem : {p | dist (F p) (F (g₀, q)) < ε / (4 * M)} ∈ 𝓝 (g₀, q) :=
      hcont_at (ε / (4 * M)) (by positivity)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V₁, hV₁, W₁, hW₁, hsub⟩ := hmem
    obtain ⟨Vg, hVg_sub, hVg_open, hg₀_Vg⟩ := mem_nhds_iff.mp hV₁
    obtain ⟨Wq, hWq_sub, hWq_open, hq_Wq⟩ := mem_nhds_iff.mp hW₁
    refine ⟨Vg, Wq, hVg_open, hg₀_Vg, hWq_open, hq_Wq, fun g hg q' hq' => ?_⟩
    have h1 : ‖F (g, q') - F (g₀, q)‖ < ε / (4 * M) := by
      simpa [dist_eq_norm] using hsub ⟨hVg_sub hg, hWq_sub hq'⟩
    have h2 : ‖F (g₀, q') - F (g₀, q)‖ < ε / (4 * M) := by
      simpa [dist_eq_norm] using hsub ⟨hVg_sub hg₀_Vg, hWq_sub hq'⟩
    have htri : ‖F (g, q') - F (g₀, q')‖ ≤ ‖F (g, q') - F (g₀, q)‖ + ‖F (g₀, q') - F (g₀, q)‖ := by
      calc ‖F (g, q') - F (g₀, q')‖ = ‖(F (g, q') - F (g₀, q)) - (F (g₀, q') - F (g₀, q))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have hhalf : ε / (4 * M) + ε / (4 * M) = ε / (2 * M) := by ring
    linarith
  choose Vg Wq hVg_open hg₀_Vg hWq_open hq_Wq hVW_bd using hloc
  obtain ⟨t, ht_cov⟩ := ((isCompact_univ : IsCompact (Set.univ : Set bkRayleighCompactSubgroup)).prod hScomp).elim_finite_subcover
    Wq hWq_open (fun q _ => Set.mem_iUnion.mpr ⟨q, hq_Wq q⟩)
  have hVnhds : U ∩ ⋂ q ∈ t, Vg q ∈ 𝓝 g₀ :=
    Filter.inter_mem hg₀U ((isOpen_biInter_finset fun q _ => hVg_open q).mem_nhds
      (Set.mem_iInter₂.mpr fun q _ => hg₀_Vg q))
  refine ⟨U ∩ ⋂ q ∈ t, Vg q, hVnhds, fun g ⟨hgU, hgV⟩ => ?_⟩
  have hg₀U' : g₀ ∈ U := mem_of_mem_nhds hg₀U
  have hpt : ∀ h, ‖bkBiKShift f g h - bkBiKShift f g₀ h‖ ≤ S.indicator (fun _ => ε / (2 * M)) h := fun h => by
    by_cases hhS : h ∈ S
    · rw [Set.indicator_of_mem hhS]
      have hi (x : BKSpinGroup) : Integrable (fun k : bkRayleighCompactSubgroup => f (x⁻¹ * k.val * h)) bkKHaar :=
        (f.continuous'.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      dsimp only [bkBiKShift]; rw [← integral_sub (hi g) (hi g₀)]
      refine (norm_integral_le_of_norm_le_const (C := ε / (2 * M)) (Filter.Eventually.of_forall fun k => ?_)).trans_eq (by simp)
      obtain ⟨q, hqt, hkq⟩ := Set.mem_iUnion₂.mp
        (ht_cov (show (k, h) ∈ (Set.univ : Set bkRayleighCompactSubgroup) ×ˢ S from ⟨Set.mem_univ k, hhS⟩))
      have hgq : g ∈ Vg q := Set.mem_iInter₂.mp hgV q hqt
      exact (hVW_bd q g hgq (k, h) hkq).le
    · rw [Set.indicator_of_notMem hhS]
      have hz (x : BKSpinGroup) (hx : x ∈ U) : bkBiKShift f x h = 0 := by
        dsimp only [bkBiKShift]
        have h0 : ∀ k : bkRayleighCompactSubgroup, f (x⁻¹ * k.val * h) = 0 := fun k =>
          image_eq_zero_of_notMem_tsupport fun hm => hhS ⟨(x, k, x⁻¹ * k.val * h), ⟨hx, Set.mem_univ _, hm⟩, by group⟩
        simp [h0]
      rw [hz g hgU, hz g₀ hg₀U', sub_self, norm_zero]
  have hI : Integrable (S.indicator fun _ : BKSpinGroup => ε / (2 * M)) bkHaar :=
    (integrableOn_const (hs := hScomp.measure_lt_top.ne)).integrable_indicator hScomp.measurableSet
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hI
    (Filter.Eventually.of_forall hpt)).trans_lt ?_
  rw [integral_indicator_const _ hScomp.measurableSet, Measure.real_def, smul_eq_mul]
  calc (bkHaar S).toReal * (ε / (2 * M)) < M * (ε / (2 * M)) := by gcongr; exact lt_add_one _
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem bkConvOp_bkBiKShift_continuous (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    Continuous (fun g : BKSpinGroup => bkConvOp ρ (bkBiKShift f g)) := by
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, @Metric.tendsto_nhds (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) _ _ _ _]; intro ε hε
  obtain ⟨U, hU, hlt⟩ := bkBiKShift_L1_continuous f g₀ hε
  filter_upwards [hU] with g hg
  let d : BKBiKTest := ⟨fun h => bkBiKShift f g h - bkBiKShift f g₀ h,
    (bkBiKShift f g).continuous'.sub (bkBiKShift f g₀).continuous',
    (bkBiKShift f g).compact'.sub (bkBiKShift f g₀).compact',
    fun k₁ k₂ h => by simp [(bkBiKShift f g).biK' k₁ k₂ h, (bkBiKShift f g₀).biK' k₁ k₂ h]⟩
  have hsub : bkConvOp ρ (bkBiKShift f g) - bkConvOp ρ (bkBiKShift f g₀) = bkConvOp ρ d := by
    ext1 v; apply Subtype.ext
    change (∫ h, bkBiKShift f g h • ρ.operator h v.1 ∂bkHaar) -
      (∫ h, bkBiKShift f g₀ h • ρ.operator h v.1 ∂bkHaar) = _
    rw [← integral_sub (bkConv_integrable ρ _ v.1) (bkConv_integrable ρ _ v.1)]
    simp_rw [← sub_smul]; rfl
  rw [@dist_eq_norm (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) _, hsub]
  exact (bkConvOp_norm_le ρ d).trans_lt (hlt g hg)

private theorem bkConvMem_bkBiKShift_continuous (ρ : BKUnitaryAction V) (f : BKBiKTest) :
    Continuous (fun g : BKSpinGroup => bkConvMem ρ (bkBiKShift f g)) :=
  (bkConvOp_bkBiKShift_continuous ρ f).subtype_mk _

private def bkCharSpherical {ρ : BKUnitaryAction V} (χ : BKSpec ρ) (hχ : χ ∈ bkSpecNondeg ρ)
    (g : BKSpinGroup) : ℂ :=
  let f₀ := Classical.choose hχ
  χ (bkConvMem ρ (bkBiKShift f₀ g)) / χ (bkConvMem ρ f₀)

private theorem bkCharSpherical_eq_div {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) {f : BKBiKTest} (hf : χ (bkConvMem ρ f) ≠ 0) (g : BKSpinGroup) :
    bkCharSpherical χ hχ g = χ (bkConvMem ρ (bkBiKShift f g)) / χ (bkConvMem ρ f) := by
  let f₀ := Classical.choose hχ
  have hf₀ : χ (bkConvMem ρ f₀) ≠ 0 := Classical.choose_spec hχ
  have hcomm : (bkBiKShift f₀ g).conv f = (bkBiKShift f g).conv f₀ := by
    rw [bkBiKShift_conv_eq, bkBiKShift_conv_eq]; congr 1
    exact BKBiKTest.ext (bkConvolve_comm_of_biKInvariant bkHaar bkHaar_map_transpose f₀.biK' f.biK')
  have hmul : χ (bkConvMem ρ (bkBiKShift f₀ g)) * χ (bkConvMem ρ f) =
      χ (bkConvMem ρ (bkBiKShift f g)) * χ (bkConvMem ρ f₀) := by
    rw [← map_mul, ← map_mul,
      show bkConvMem ρ (bkBiKShift f₀ g) * bkConvMem ρ f = bkConvMem ρ ((bkBiKShift f₀ g).conv f) from Subtype.ext (bkConvOp_mul ρ _ _),
      show bkConvMem ρ (bkBiKShift f g) * bkConvMem ρ f₀ = bkConvMem ρ ((bkBiKShift f g).conv f₀) from Subtype.ext (bkConvOp_mul ρ _ _),
      hcomm]
  dsimp only [bkCharSpherical]; rw [div_eq_div_iff hf₀ hf]; exact hmul

private theorem bkCharSpherical_continuous {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) : Continuous (bkCharSpherical χ hχ) := by
  have hcont : Continuous (fun a : bkConvAlg ρ => χ a) :=
    (WeakDual.CharacterSpace.toAlgHom χ).toContinuousLinearMap.continuous
  exact (hcont.comp (bkConvMem_bkBiKShift_continuous ρ (Classical.choose hχ))).div_const _

private theorem bkCharSpherical_biKInvariant {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) : IsBiKInvariant (bkCharSpherical χ hχ) := fun k₁ k₂ g => by
  let f₀ := Classical.choose hχ
  have hshift : bkBiKShift f₀ (k₁.val * g * k₂.val) = bkBiKShift f₀ g := by
    apply BKBiKTest.ext; funext h; dsimp only [bkBiKShift]
    rw [← integral_mul_left_eq_self (μ := bkKHaar)
      (fun k : bkRayleighCompactSubgroup => f₀ ((k₁.val * g * k₂.val)⁻¹ * k.val * h)) k₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have harg : (k₁.val * g * k₂.val)⁻¹ * (k₁.val * k.val) * h =
        k₂⁻¹.val * (g⁻¹ * k.val * h) * (1 : bkRayleighCompactSubgroup).val := by
      simp [mul_inv_rev, mul_assoc]
    dsimp only; rw [Subgroup.coe_mul, harg, f₀.biK' k₂⁻¹ 1]
  dsimp only [bkCharSpherical]; rw [hshift]

private theorem bkCharSpherical_one {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) : bkCharSpherical χ hχ 1 = 1 := by
  let f₀ := Classical.choose hχ
  have hf₀ : χ (bkConvMem ρ f₀) ≠ 0 := Classical.choose_spec hχ
  have h1 : bkBiKShift f₀ 1 = f₀ := by
    apply BKBiKTest.ext; funext h; dsimp only [bkBiKShift]
    have hpt : ∀ k : bkRayleighCompactSubgroup, f₀ (1⁻¹ * k.val * h) = f₀ h := fun k => by
      simpa using f₀.biK' k 1 h
    simp_rw [hpt]; simp
  dsimp only [bkCharSpherical]; rw [h1, div_self hf₀]

private theorem bkConvMem_conv_eq_integral (ρ : BKUnitaryAction V) (f f₀ : BKBiKTest) :
    bkConvMem ρ (f.conv f₀) = ∫ g, f g • bkConvMem ρ (bkBiKShift f₀ g) ∂bkHaar := by
  have hint : Integrable (fun g => f g • bkConvMem ρ (bkBiKShift f₀ g)) bkHaar :=
    (f.continuous'.smul (bkConvMem_bkBiKShift_continuous ρ f₀)).integrable_of_hasCompactSupport
      f.compact'.smul_right
  apply Subtype.ext; ext1 u; apply ext_inner_left ℂ; intro w
  let Λ : bkConvAlg ρ →L[ℂ] ℂ :=
    { toFun := fun a => ⟪w, (a : bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) u⟫_ℂ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      cont := continuous_const.inner ((ContinuousLinearMap.apply ℂ _ u).continuous.comp continuous_subtype_val) }
  change Λ (bkConvMem ρ (f.conv f₀)) = (Λ.restrictScalars ℝ) (∫ g, f g • bkConvMem ρ (bkBiKShift f₀ g) ∂bkHaar)
  rw [← (Λ.restrictScalars ℝ).integral_comp_comm hint]
  have hL : Λ (bkConvMem ρ (f.conv f₀)) = ∫ g, (f.conv f₀) g * ⟪w.1, ρ.operator g u.1⟫_ℂ ∂bkHaar :=
    bkConvOp_inner ρ (f.conv f₀) w u
  have hR : ∀ g, (Λ.restrictScalars ℝ) (f g • bkConvMem ρ (bkBiKShift f₀ g)) =
      ∫ h, f g * (bkBiKShift f₀ g h * ⟪w.1, ρ.operator h u.1⟫_ℂ) ∂bkHaar := fun g => by
    change Λ (f g • bkConvMem ρ (bkBiKShift f₀ g)) = _
    rw [map_smul, smul_eq_mul]
    change f g * ⟪w, bkConvOp ρ (bkBiKShift f₀ g) u⟫_ℂ = _
    rw [bkConvOp_inner, ← integral_const_mul]
  rw [hL]; simp_rw [hR]
  obtain ⟨M, hM⟩ := f₀.compact'.exists_bound_of_continuous f₀.continuous'
  have hsh : Continuous (fun p : BKSpinGroup × BKSpinGroup => bkBiKShift f₀ p.1 p.2) :=
    continuous_of_dominated (bound := fun _ => M)
      (fun p => (f₀.continuous'.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun k => hM _) (integrable_const M)
      (Filter.Eventually.of_forall fun k => f₀.continuous'.comp
        (((continuous_inv.comp continuous_fst).mul continuous_const).mul continuous_snd))
  have hF : Integrable (fun p : BKSpinGroup × BKSpinGroup =>
      f p.1 * (bkBiKShift f₀ p.1 p.2 * ⟪w.1, ρ.operator p.2 u.1⟫_ℂ)) (bkHaar.prod bkHaar) :=
    ((f.continuous'.comp continuous_fst).mul
      (hsh.mul (continuous_const.inner ((ρ.strong_continuous u.1).comp continuous_snd)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((f.compact'.prod (isCompact_univ.prod f₀.compact')).image
          (continuous_fst.prodMk (((continuous_inv.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
            continuous_fst).mul (continuous_snd.comp continuous_snd))))
        fun p hp => by
          by_contra hnot; apply hp
          by_cases h1 : p.1 ∈ tsupport f
          · have hz : bkBiKShift f₀ p.1 p.2 = 0 := by
              dsimp only [bkBiKShift]
              have h0 : ∀ k : bkRayleighCompactSubgroup, f₀ (p.1⁻¹ * k.val * p.2) = 0 := fun k =>
                image_eq_zero_of_notMem_tsupport fun hm =>
                  hnot ⟨(p.1, k, p.1⁻¹ * k.val * p.2), ⟨h1, Set.mem_univ _, hm⟩,
                    Prod.ext rfl (by dsimp only [Pi.mul_apply, Function.comp_apply]; group)⟩
              simp [h0]
            simp [hz]
          · simp [image_eq_zero_of_notMem_tsupport h1])
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  have hpt : (∫ g, f g * bkBiKShift f₀ g h ∂bkHaar) = f.conv f₀ h := by
    have hFk : Integrable (fun p : BKSpinGroup × bkRayleighCompactSubgroup =>
        f p.1 * f₀ (p.1⁻¹ * p.2.val * h)) (bkHaar.prod bkKHaar) :=
      ((f.continuous'.comp continuous_fst).mul (f₀.continuous'.comp
        (((continuous_inv.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (f.compact'.prod isCompact_univ) fun p hp =>
          ⟨by by_contra hn; exact hp (by simp [image_eq_zero_of_notMem_tsupport hn]), Set.mem_univ _⟩)
    simp_rw [bkBiKShift, ← integral_const_mul]; rw [integral_integral_swap hFk]
    have hinner : ∀ k : bkRayleighCompactSubgroup, (∫ g, f g * f₀ (g⁻¹ * k.val * h) ∂bkHaar) = f.conv f₀ h := fun k => by
      dsimp only [BKBiKTest.conv, bkConvolve]
      rw [← integral_mul_left_eq_self (μ := bkHaar) (fun g => f g * f₀ (g⁻¹ * k.val * h)) k.val]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      have hfk : f (k.val * g) = f g := by simpa using f.biK' k 1 g
      have harg : (k.val * g)⁻¹ * k.val * h = g⁻¹ * h := by group
      dsimp only; rw [hfk, harg]
    simp [hinner]
  dsimp only
  simp_rw [← mul_assoc]
  rw [integral_mul_const, hpt]

private theorem bkCharSpherical_eval_test {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) (f : BKBiKTest) :
    χ (bkConvMem ρ f) = ∫ g, f g * bkCharSpherical χ hχ g ∂bkHaar := by
  let f₀ := Classical.choose hχ
  have hf₀ : χ (bkConvMem ρ f₀) ≠ 0 := Classical.choose_spec hχ
  have hint : Integrable (fun g => f g • bkConvMem ρ (bkBiKShift f₀ g)) bkHaar :=
    (f.continuous'.smul (bkConvMem_bkBiKShift_continuous ρ f₀)).integrable_of_hasCompactSupport
      f.compact'.smul_right
  have hmul : χ (bkConvMem ρ f) * χ (bkConvMem ρ f₀) =
      ∫ g, f g * χ (bkConvMem ρ (bkBiKShift f₀ g)) ∂bkHaar := by
    rw [← map_mul, show bkConvMem ρ f * bkConvMem ρ f₀ = bkConvMem ρ (f.conv f₀) from Subtype.ext (bkConvOp_mul ρ f f₀),
      bkConvMem_conv_eq_integral ρ f f₀]
    simpa [map_smul, smul_eq_mul] using
      (((WeakDual.CharacterSpace.toAlgHom χ).toContinuousLinearMap.restrictScalars ℝ).integral_comp_comm hint).symm
  have hdiv : (∫ g, f g * bkCharSpherical χ hχ g ∂bkHaar) =
      (∫ g, f g * χ (bkConvMem ρ (bkBiKShift f₀ g)) ∂bkHaar) / χ (bkConvMem ρ f₀) := by
    simp_rw [bkCharSpherical, ← mul_div_assoc, integral_div]; rfl
  rw [hdiv, ← hmul, mul_div_cancel_right₀ _ hf₀]

private theorem bkCharSpherical_norm_le_one {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) (g : BKSpinGroup) : ‖bkCharSpherical χ hχ g‖ ≤ 1 := by
  by_contra hgt; push Not at hgt
  let ε := (‖bkCharSpherical χ hχ g‖ - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let t₀ := bkCartanT g
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (((bkCharSpherical_continuous hχ).comp bkCartanA_continuous).continuousAt (x := t₀)) ε hε
  let f := bkRadialBump (bkCartanT_nonneg g) hδ
  have h1 : ‖∫ x, f x * bkCharSpherical χ hχ x ∂bkHaar‖ ≤ 1 := by
    rw [← bkCharSpherical_eval_test hχ f]
    exact (bkSpec_norm_apply_le χ _).trans
      ((bkConvMem_norm ρ f ▸ bkConvOp_norm_le ρ f).trans_eq (bkRadialBump_norm_integral _ _))
  have hsub : ‖bkCharSpherical χ hχ g - ∫ x, f x * bkCharSpherical χ hχ x ∂bkHaar‖ ≤ ε := by
    have hi1 : Integrable (fun x => f x * bkCharSpherical χ hχ g) bkHaar := f.integrable.mul_const _
    have hi2 : Integrable (fun x => f x * bkCharSpherical χ hχ x) bkHaar :=
      (f.continuous'.mul (bkCharSpherical_continuous hχ)).integrable_of_hasCompactSupport f.compact'.mul_right
    have heq : bkCharSpherical χ hχ g - ∫ x, f x * bkCharSpherical χ hχ x ∂bkHaar =
        ∫ x, f x • (bkCharSpherical χ hχ g - bkCharSpherical χ hχ x) ∂bkHaar := by
      simp_rw [smul_eq_mul, mul_sub]; rw [integral_sub hi1 hi2, integral_mul_const, bkRadialBump_integral, one_mul]
    rw [heq]
    exact bkRadialBump_avg_norm_le (bkCartanT_nonneg g) hδ hε.le
      (F := fun x => bkCharSpherical χ hχ g - bkCharSpherical χ hχ x)
      ((continuous_const (y := bkCharSpherical χ hχ g)).sub (bkCharSpherical_continuous hχ)) fun x hx => by
        change ‖bkCharSpherical χ hχ g - bkCharSpherical χ hχ x‖ ≤ ε
        rw [(bkCharSpherical_biKInvariant hχ).eq_cartanA g, (bkCharSpherical_biKInvariant hχ).eq_cartanA x,
          ← dist_eq_norm, dist_comm]
        exact (hclose (by simpa [Real.dist_eq] using hx)).le
  have htri := norm_sub_norm_le (bkCharSpherical χ hχ g) (∫ x, f x * bkCharSpherical χ hχ x ∂bkHaar)
  dsimp [ε] at hsub; linarith

private theorem bkCharSpherical_im_eq_zero {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) (g : BKSpinGroup) : (bkCharSpherical χ hχ g).im = 0 := by
  have hconj : ∀ f : BKBiKTest, (∫ x, f x * (star (bkCharSpherical χ hχ x) - bkCharSpherical χ hχ x) ∂bkHaar) = 0 := fun f => by
    have hst := map_star χ (bkConvMem ρ f.conj)
    have hsc : star (bkConvMem ρ f.conj) = bkConvMem ρ f := Subtype.ext <| by
      change star (bkConvOp ρ f.conj) = bkConvOp ρ f
      rw [bkConvOp_star]; congr 1; apply BKBiKTest.ext; funext x; simp [BKBiKTest.conj]
    rw [hsc, bkCharSpherical_eval_test hχ f, bkCharSpherical_eval_test hχ f.conj,
      Complex.star_def, ← integral_conj] at hst
    have hi1 : Integrable (fun x => f x * star (bkCharSpherical χ hχ x)) bkHaar :=
      (f.continuous'.mul (continuous_star.comp (bkCharSpherical_continuous hχ))).integrable_of_hasCompactSupport f.compact'.mul_right
    have hi2 : Integrable (fun x => f x * bkCharSpherical χ hχ x) bkHaar :=
      (f.continuous'.mul (bkCharSpherical_continuous hχ)).integrable_of_hasCompactSupport f.compact'.mul_right
    simp_rw [mul_sub]; rw [integral_sub hi1 hi2]
    have heq : (∫ x, f x * star (bkCharSpherical χ hχ x) ∂bkHaar) =
        ∫ x, (starRingEnd ℂ) (f.conj x * bkCharSpherical χ hχ x) ∂bkHaar :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [BKBiKTest.conj])
    rw [heq, ← hst, sub_self]
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp (eq_zero_of_integral_bkBiKTest_eq_zero
    ((continuous_star.comp (bkCharSpherical_continuous hχ)).sub (bkCharSpherical_continuous hχ))
    (fun k₁ k₂ x => by simp [(bkCharSpherical_biKInvariant hχ) k₁ k₂ x]) hconj g))

private theorem bkConvMem_shift_avg_eq (ρ : BKUnitaryAction V) (f₀ : BKBiKTest) (x y : BKSpinGroup) :
    bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x) =
      ∫ k : bkRayleighCompactSubgroup, bkConvMem ρ (bkBiKShift f₀ (x * k.val * y)) ∂bkKHaar := by
  have hint : Integrable (fun k : bkRayleighCompactSubgroup => bkConvMem ρ (bkBiKShift f₀ (x * k.val * y))) bkKHaar :=
    ((bkConvMem_bkBiKShift_continuous ρ f₀).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Subtype.ext; ext1 u; apply ext_inner_left ℂ; intro w
  let Λ : bkConvAlg ρ →L[ℂ] ℂ :=
    { toFun := fun a => ⟪w, (a : bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) u⟫_ℂ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      cont := continuous_const.inner ((ContinuousLinearMap.apply ℂ _ u).continuous.comp continuous_subtype_val) }
  change Λ (bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x)) =
    (Λ.restrictScalars ℝ) (∫ k : bkRayleighCompactSubgroup, bkConvMem ρ (bkBiKShift f₀ (x * k.val * y)) ∂bkKHaar)
  rw [← (Λ.restrictScalars ℝ).integral_comp_comm hint]
  have hL : Λ (bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x)) =
      ∫ h, bkBiKShift (bkBiKShift f₀ y) x h * ⟪w.1, ρ.operator h u.1⟫_ℂ ∂bkHaar :=
    bkConvOp_inner ρ _ w u
  have hR : ∀ k : bkRayleighCompactSubgroup,
      (Λ.restrictScalars ℝ) (bkConvMem ρ (bkBiKShift f₀ (x * k.val * y))) =
        ∫ h, bkBiKShift f₀ (x * k.val * y) h * ⟪w.1, ρ.operator h u.1⟫_ℂ ∂bkHaar := fun k =>
    bkConvOp_inner ρ _ w u
  rw [hL]; simp_rw [hR]
  obtain ⟨M, hM⟩ := f₀.compact'.exists_bound_of_continuous f₀.continuous'
  have hsh : Continuous (fun p : bkRayleighCompactSubgroup × BKSpinGroup => bkBiKShift f₀ (x * p.1.val * y) p.2) :=
    continuous_of_dominated (bound := fun _ => M)
      (fun p => (f₀.continuous'.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun k => hM _) (integrable_const M)
      (Filter.Eventually.of_forall fun k => f₀.continuous'.comp
        (((((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const).inv).mul continuous_const).mul continuous_snd))
  have hKc : IsCompact ((fun q : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup × BKSpinGroup =>
      q.2.1.val⁻¹ * (x * q.1.val * y) * q.2.2) '' (Set.univ ×ˢ (Set.univ ×ˢ tsupport f₀))) :=
    (isCompact_univ.prod (isCompact_univ.prod f₀.compact')).image
      (((continuous_inv.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const)).mul
        (continuous_snd.comp continuous_snd))
  have hF : Integrable (fun p : bkRayleighCompactSubgroup × BKSpinGroup =>
      bkBiKShift f₀ (x * p.1.val * y) p.2 * ⟪w.1, ρ.operator p.2 u.1⟫_ℂ) (bkKHaar.prod bkHaar) :=
    (hsh.mul (continuous_const.inner ((ρ.strong_continuous u.1).comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod hKc) fun p hp =>
        ⟨Set.mem_univ _, by
          by_contra hn; apply hp
          have h0 : bkBiKShift f₀ (x * p.1.val * y) p.2 = 0 := by
            dsimp only [bkBiKShift]
            have hz : ∀ k : bkRayleighCompactSubgroup, f₀ ((x * p.1.val * y)⁻¹ * k.val * p.2) = 0 := fun k =>
              image_eq_zero_of_notMem_tsupport fun hm =>
                hn ⟨(p.1, k, (x * p.1.val * y)⁻¹ * k.val * p.2), ⟨Set.mem_univ _, Set.mem_univ _, hm⟩, by group⟩
            simp_rw [hz]; simp
          simp [h0]⟩)
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only; rw [integral_mul_const]; congr 1; dsimp only [bkBiKShift]
  have hFk : Integrable (fun p : bkRayleighCompactSubgroup × bkRayleighCompactSubgroup =>
      f₀ (y⁻¹ * p.2.val * (x⁻¹ * p.1.val * h))) (bkKHaar.prod bkKHaar) :=
    (f₀.continuous'.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hFk]
  rw [← integral_inv_eq_self (μ := bkKHaar) (fun k₁ : bkRayleighCompactSubgroup =>
    ∫ k : bkRayleighCompactSubgroup, f₀ (y⁻¹ * k₁.val * (x⁻¹ * k.val * h)) ∂bkKHaar)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k₁ =>
    integral_congr_ae (Filter.Eventually.of_forall fun k => ?_))
  have harg : y⁻¹ * k₁⁻¹.val * (x⁻¹ * k.val * h) = (x * k₁.val * y)⁻¹ * k.val * h := by
    simp [mul_inv_rev, mul_assoc]
  dsimp only; rw [harg]

private theorem bkCharSpherical_functional_eq {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) (x y : BKSpinGroup) :
    (∫ k : bkRayleighCompactSubgroup, bkCharSpherical χ hχ (x * k.val * y) ∂bkKHaar) =
      bkCharSpherical χ hχ x * bkCharSpherical χ hχ y := by
  let f₀ := Classical.choose hχ
  have hf₀ : χ (bkConvMem ρ f₀) ≠ 0 := Classical.choose_spec hχ
  have hint : Integrable (fun k : bkRayleighCompactSubgroup => bkConvMem ρ (bkBiKShift f₀ (x * k.val * y))) bkKHaar :=
    ((bkConvMem_bkBiKShift_continuous ρ f₀).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hχ_int : χ (bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x)) =
      ∫ k : bkRayleighCompactSubgroup, χ (bkConvMem ρ (bkBiKShift f₀ (x * k.val * y))) ∂bkKHaar := by
    rw [bkConvMem_shift_avg_eq ρ f₀ x y]
    exact (((WeakDual.CharacterSpace.toAlgHom χ).toContinuousLinearMap.restrictScalars ℝ).integral_comp_comm hint).symm
  have hprod : χ (bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x)) =
      bkCharSpherical χ hχ x * χ (bkConvMem ρ (bkBiKShift f₀ y)) := by
    by_cases hy : χ (bkConvMem ρ (bkBiKShift f₀ y)) = 0
    · rw [hy, mul_zero]
      have hcomm : (bkBiKShift (bkBiKShift f₀ y) x).conv f₀ = (bkBiKShift f₀ x).conv (bkBiKShift f₀ y) := by
        calc (bkBiKShift (bkBiKShift f₀ y) x).conv f₀
            = bkBiKShift ((bkBiKShift f₀ y).conv f₀) x := bkBiKShift_conv_eq _ _ _
          _ = bkBiKShift (f₀.conv (bkBiKShift f₀ y)) x := by
              congr 1; exact BKBiKTest.ext (bkConvolve_comm_of_biKInvariant bkHaar bkHaar_map_transpose (bkBiKShift f₀ y).biK' f₀.biK')
          _ = (bkBiKShift f₀ x).conv (bkBiKShift f₀ y) := (bkBiKShift_conv_eq _ _ _).symm
      have h0 : χ (bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x)) * χ (bkConvMem ρ f₀) = 0 := by
        rw [← map_mul, show bkConvMem ρ (bkBiKShift (bkBiKShift f₀ y) x) * bkConvMem ρ f₀ =
            bkConvMem ρ ((bkBiKShift (bkBiKShift f₀ y) x).conv f₀) from Subtype.ext (bkConvOp_mul ρ _ _),
          hcomm, ← show bkConvMem ρ (bkBiKShift f₀ x) * bkConvMem ρ (bkBiKShift f₀ y) =
            bkConvMem ρ ((bkBiKShift f₀ x).conv (bkBiKShift f₀ y)) from Subtype.ext (bkConvOp_mul ρ _ _),
          map_mul, hy, mul_zero]
      exact (mul_eq_zero.mp h0).resolve_right hf₀
    · rw [bkCharSpherical_eq_div hχ hy x, div_mul_cancel₀ _ hy]
  have hdiv : (∫ k : bkRayleighCompactSubgroup, bkCharSpherical χ hχ (x * k.val * y) ∂bkKHaar) =
      (∫ k : bkRayleighCompactSubgroup, χ (bkConvMem ρ (bkBiKShift f₀ (x * k.val * y))) ∂bkKHaar) / χ (bkConvMem ρ f₀) := by
    simp_rw [bkCharSpherical, integral_div]; rfl
  rw [hdiv, ← hχ_int, hprod, mul_div_assoc]; rfl

end CharacterSpherical

/-! ## Section 3: `SU(2)` Cartan Average and 1D ODE Classification of Spherical Functions -/

section RadialODEClassification

private theorem bkSphere_measurable_eq :
    (inferInstance : MeasurableSpace BisectorSphere) = Subtype.instMeasurableSpace := by
  have h1 : (inferInstance : MeasurableSpace BisectorSphere) = borel BisectorSphere := rfl
  have h2 : (Subtype.instMeasurableSpace : MeasurableSpace rawSphere) = borel rawSphere :=
    @BorelSpace.measurable_eq rawSphere _ Subtype.instMeasurableSpace (Subtype.borelSpace _)
  exact h1.trans h2.symm

private def bkCastMeasure {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) : @Measure α m₂ := by
  subst h; exact μ

private theorem bkCastMeasure_isProb {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) [hμ : @IsProbabilityMeasure α m₁ μ] :
    @IsProbabilityMeasure α m₂ (bkCastMeasure h μ) := by
  subst h; exact hμ

private theorem bkCastMeasure_mp {α : Type*} {m₁ m₂ : MeasurableSpace α} (h : m₁ = m₂)
    (μ : @Measure α m₁) (f : α → α) (hf : @MeasurePreserving α α m₁ m₁ f μ μ) :
    @MeasurePreserving α α m₂ m₂ f (bkCastMeasure h μ) (bkCastMeasure h μ) := by
  subst h; exact hf

private theorem bkCastMeasure_map {α β : Type*} {m₁ m₂ : MeasurableSpace α} [MeasurableSpace β]
    (h : m₁ = m₂) (μ : @Measure α m₁) (f : α → β) :
    @Measure.map α β m₂ _ f (bkCastMeasure h μ) = @Measure.map α β m₁ _ f μ := by
  subst h; rfl

private def bkSphereProb : Measure BisectorSphere :=
  bkCastMeasure bkSphere_measurable_eq.symm rawSphereArea

private instance bkSphereProb_isProb : IsProbabilityMeasure bkSphereProb :=
  @bkCastMeasure_isProb BisectorSphere _ _ bkSphere_measurable_eq.symm rawSphereArea
    rawSphereArea_isProbabilityMeasure

private theorem rawSphereArea_rotation_mp (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient) :
    @MeasurePreserving rawSphere rawSphere Subtype.instMeasurableSpace Subtype.instMeasurableSpace
      (rotation R) rawSphereArea rawSphereArea := by
  let _ : MeasurableSpace rawSphere := Subtype.instMeasurableSpace
  have hraw := rotation_preserving R
  exact ⟨hraw.measurable, by rw [rawSphereArea, Measure.map_smul _ hraw.measurable.aemeasurable, hraw.map_eq]⟩

private theorem bkSphereProb_rotation_integral (R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient)
    {f : BisectorSphere → ℝ} (hf : Continuous f) :
    (∫ v : BisectorSphere, f (rotation R v) ∂bkSphereProb) = ∫ v : BisectorSphere, f v ∂bkSphereProb := by
  have hmp : MeasurePreserving (rotation R) bkSphereProb bkSphereProb :=
    bkCastMeasure_mp bkSphere_measurable_eq.symm rawSphereArea (rotation R) (rawSphereArea_rotation_mp R)
  have h := integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h; exact h.symm

private theorem bkSphereProb_coord2_integral {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ v : BisectorSphere, F ((1 + v.val 2) / 2) ∂bkSphereProb) = ∫ u in (0 : ℝ)..1, F u := by
  let perm : rawAmbient ≃ₗᵢ[ℝ] rawAmbient :=
    { toFun := fun v => WithLp.toLp 2 ![-(v 2), v 1, v 0]
      invFun := fun v => WithLp.toLp 2 ![v 2, v 1, -(v 0)]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp
      norm_map' := fun v => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring }
  have hrot : (∫ v : BisectorSphere, F ((1 + v.val 2) / 2) ∂bkSphereProb) =
      ∫ v : BisectorSphere, F ((1 - v.val 0) / 2) ∂bkSphereProb := by
    rw [← bkSphereProb_rotation_integral perm (f := fun v : BisectorSphere => F ((1 - v.val 0) / 2))
      (hF.comp (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hv : (rotation perm v).val 0 = -(v.val 2) := rfl
    simp [hv, sub_neg_eq_add]
  rw [hrot]
  have hmap : Measure.map (fun v : BisectorSphere => (1 - v.val 0) / 2) bkSphereProb =
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    rw [bkSphereProb, bkCastMeasure_map]
    exact normalized_coordinate_projection
  have hmeas : Measurable (fun v : BisectorSphere => (1 - v.val 0) / 2) := by fun_prop
  rw [← integral_map hmeas.aemeasurable (by rw [hmap]; exact hF.aestronglyMeasurable), hmap,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

private def bkPauliVec (v : rawAmbient) : BisectorMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) + Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) - Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

private theorem bkPauliVec_herm_trace (v : rawAmbient) :
    (bkPauliVec v)ᴴ = bkPauliVec v ∧ (bkPauliVec v).trace = 0 ∧
      (bkPauliVec v * bkPauliVec v).trace.re = 2 * ‖v‖ ^ 2 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [bkPauliVec, Matrix.conjTranspose_apply]; ring,
    by simp [bkPauliVec, Matrix.trace, Fin.sum_univ_two], ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [bkPauliVec, Matrix.trace, Fin.sum_univ_two]; ring

private theorem bkPauliVec_of_herm_traceless {M : BisectorMatrix} (hH : Mᴴ = M) (hT : M.trace = 0) :
    M = bkPauliVec (WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]) := by
  have h00im : (M 0 0).im = 0 := by
    have h := congrArg (fun A : BisectorMatrix => (A 0 0).im) hH; simp [Matrix.conjTranspose_apply] at h; linarith
  have h11 : M 1 1 = -(M 0 0) := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace, Fin.sum_univ_two] using hT)
  have h10 : M 1 0 = star (M 0 1) := (congrArg (fun A : BisectorMatrix => A 1 0) hH).symm
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [bkPauliVec, h00im, h11, h10]

private def bkSU2AdVec (k : bkRayleighCompactSubgroup) (v : rawAmbient) : rawAmbient :=
  let M : BisectorMatrix := (k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ
  WithLp.toLp 2 ![(M 0 1).re, (M 0 1).im, (M 0 0).re]

private theorem bkSU2Ad_pauli (k : bkRayleighCompactSubgroup) (v : rawAmbient) :
    (k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ = bkPauliVec (bkSU2AdVec k v) := by
  have hH : ((k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ)ᴴ =
      (k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ := by
    simp [Matrix.conjTranspose_mul, (bkPauliVec_herm_trace v).1, Matrix.mul_assoc]
  have hT : ((k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, k.property, one_mul, (bkPauliVec_herm_trace v).2.1]
  exact bkPauliVec_of_herm_traceless hH hT

private def bkSU2SphereIso (k : bkRayleighCompactSubgroup) : rawAmbient ≃ₗᵢ[ℝ] rawAmbient where
  toFun := bkSU2AdVec k
  invFun := bkSU2AdVec k⁻¹
  left_inv v := by
    have hinj : Function.Injective bkPauliVec := fun a b h => by
      ext i; fin_cases i
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h
    apply hinj; rw [← bkSU2Ad_pauli, ← bkSU2Ad_pauli]
    have h1 : (k⁻¹.val : BisectorMatrix) * (k.val : BisectorMatrix) = 1 := by
      change ((k⁻¹.val * k.val : BKSpinGroup) : BisectorMatrix) = 1; simp
    have h2 : (k.val : BisectorMatrix)ᴴ * (k⁻¹.val : BisectorMatrix)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc _ = ((k⁻¹.val : BisectorMatrix) * (k.val : BisectorMatrix)) * bkPauliVec v *
          ((k.val : BisectorMatrix)ᴴ * (k⁻¹.val : BisectorMatrix)ᴴ) := by simp [Matrix.mul_assoc]
      _ = bkPauliVec v := by rw [h1, h2, one_mul, mul_one]
  right_inv v := by
    have hinj : Function.Injective bkPauliVec := fun a b h => by
      ext i; fin_cases i
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h
    apply hinj; rw [← bkSU2Ad_pauli, ← bkSU2Ad_pauli]
    have h1 : (k.val : BisectorMatrix) * (k⁻¹.val : BisectorMatrix) = 1 := by
      change ((k.val * k⁻¹.val : BKSpinGroup) : BisectorMatrix) = 1; simp
    have h2 : (k⁻¹.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc _ = ((k.val : BisectorMatrix) * (k⁻¹.val : BisectorMatrix)) * bkPauliVec v *
          ((k⁻¹.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix)ᴴ) := by simp [Matrix.mul_assoc]
      _ = bkPauliVec v := by rw [h1, h2, one_mul, mul_one]
  map_add' a b := by
    have hinj : Function.Injective bkPauliVec := fun x y h => by
      ext i; fin_cases i
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h
    have hadd (x y : rawAmbient) : bkPauliVec (x + y) = bkPauliVec x + bkPauliVec y := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [bkPauliVec] <;> ring
    apply hinj; rw [hadd, ← bkSU2Ad_pauli, ← bkSU2Ad_pauli, ← bkSU2Ad_pauli, hadd, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    have hinj : Function.Injective bkPauliVec := fun x y h => by
      ext i; fin_cases i
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).re) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 1).im) h
      · simpa [bkPauliVec] using congrArg (fun M : BisectorMatrix => (M 0 0).re) h
    have hsm (r : ℝ) (x : rawAmbient) : bkPauliVec (r • x) = (r : ℂ) • bkPauliVec x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [bkPauliVec] <;> ring
    apply hinj; rw [RingHom.id_apply, hsm, ← bkSU2Ad_pauli, ← bkSU2Ad_pauli, hsm, Matrix.mul_smul, Matrix.smul_mul]
  norm_map' v := by
    have hsq : 2 * ‖bkSU2AdVec k v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
      rw [← (bkPauliVec_herm_trace _).2.2, ← (bkPauliVec_herm_trace _).2.2, ← bkSU2Ad_pauli]
      have hmul : ((k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ) *
          ((k.val : BisectorMatrix) * bkPauliVec v * (k.val : BisectorMatrix)ᴴ) =
          (k.val : BisectorMatrix) * (bkPauliVec v * bkPauliVec v) * (k.val : BisectorMatrix)ᴴ := by
        calc _ = (k.val : BisectorMatrix) * bkPauliVec v * ((k.val : BisectorMatrix)ᴴ * (k.val : BisectorMatrix)) *
              bkPauliVec v * (k.val : BisectorMatrix)ᴴ := by simp [Matrix.mul_assoc]
          _ = _ := by rw [k.property, mul_one]; simp [Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_cycle, k.property, one_mul]
    change ‖bkSU2AdVec k v‖ = ‖v‖
    nlinarith [norm_nonneg (bkSU2AdVec k v), norm_nonneg v]

private theorem boundarySphereAction_su2_eq_rotation (k : bkRayleighCompactSubgroup) (v : BisectorSphere) :
    boundarySphereAction k.val v = rotation (bkSU2SphereIso k) v := by
  apply spinLine_injective
  have hps (u : BisectorSphere) : spinLine u = ((1 / 2 : ℝ) : ℂ) • (1 + bkPauliVec u.val) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkPauliVec] <;> ring
  rw [spinLine_boundarySphereAction, boundaryProjectorAction]
  have htr : (bisectorHyperbolicAction k.val (spinLine v)).trace = 1 := by
    unfold bisectorHyperbolicAction
    rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]
  rw [htr, inv_one, one_smul, hps, hps]
  change (k.val : BisectorMatrix) * (((1 / 2 : ℝ) : ℂ) • (1 + bkPauliVec v.val)) * (k.val : BisectorMatrix)ᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    bk_rayleigh_compact_mul_adjoint k, bkSU2Ad_pauli]; rfl

private def bkNorthPole : BisectorSphere :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : rawAmbient)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : rawAmbient)]⟩

private theorem bkSU2_action_norm_sq_00 (k : bkRayleighCompactSubgroup) :
    ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 = (1 + (boundarySphereAction k.val bkNorthPole).val 2) / 2 := by
  have hsp := spinLine_boundarySphereAction k.val bkNorthPole
  have htr : (bisectorHyperbolicAction k.val (spinLine bkNorthPole)).trace = 1 := by
    unfold bisectorHyperbolicAction
    rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]
  rw [boundaryProjectorAction, htr, inv_one, one_smul] at hsp
  have h00 := congrArg (fun M : BisectorMatrix => (M 0 0).re) hsp
  have hnp : spinLine bkNorthPole = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkNorthPole]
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

private theorem bkSU2_avg_norm_sq_00 {F : ℝ → ℝ} (hF : Continuous F) :
    (∫ k : bkRayleighCompactSubgroup, F (‖(k.val : BisectorMatrix) 0 0‖ ^ 2) ∂bkKHaar) =
      ∫ u in (0 : ℝ)..1, F u := by
  simp_rw [bkSU2_action_norm_sq_00]; rw [← bkSphereProb_coord2_integral hF]
  let G (v : BisectorSphere) : ℝ := F ((1 + v.val 2) / 2)
  have hGc : Continuous G := hF.comp (by fun_prop)
  have hrot (k : bkRayleighCompactSubgroup) :
      (∫ v : BisectorSphere, G (boundarySphereAction k.val v) ∂bkSphereProb) =
        ∫ v : BisectorSphere, G v ∂bkSphereProb := by
    simp_rw [boundarySphereAction_su2_eq_rotation]
    exact bkSphereProb_rotation_integral (bkSU2SphereIso k) hGc
  have htrans (v : BisectorSphere) : ∃ k : bkRayleighCompactSubgroup, boundarySphereAction k.val bkNorthPole = v := by
    have hU := bisectorEulerSection_unitary v
    have hdet : (bisectorEulerSection v).det = 1 := by
      have hd := congrArg (fun M : BisectorMatrix => M 0 0) hU.1
      rw [Matrix.det_fin_two]
      simp [bisectorEulerSection, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hd ⊢
      linear_combination hd
    refine ⟨⟨⟨bisectorEulerSection v, hdet⟩, hU.2⟩, spinLine_injective ?_⟩
    rw [spinLine_boundarySphereAction, boundaryProjectorAction]
    have hnp : spinLine bkNorthPole = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinLine, bkNorthPole]
    have hact : bisectorHyperbolicAction ⟨bisectorEulerSection v, hdet⟩ (spinLine bkNorthPole) = spinLine v := by
      rw [hnp]; exact bisectorEulerSection_projector v
    rw [hact, spinLine_trace, inv_one, one_smul]
  have hjoint : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => G (boundarySphereAction p.1.val p.2)) := by
    have hact : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => boundarySphereAction p.1.val p.2) := by
      simp_rw [boundarySphereAction_su2_eq_rotation]
      have hK : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => (p.1.val : BisectorMatrix)) :=
        (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp
          ((continuous_subtype_val : Continuous (fun k : bkRayleighCompactSubgroup => k.val)).comp continuous_fst)
      have hP : Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => bkPauliVec p.2.val) :=
        continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp only [bkPauliVec] <;> fun_prop
      have hM := (hK.mul hP).mul (continuous_matrix fun i j => continuous_star.comp ((continuous_apply_apply j i).comp hK))
      refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> first
          | exact Complex.continuous_re.comp ((continuous_apply_apply 0 1).comp hM)
          | exact Complex.continuous_im.comp ((continuous_apply_apply 0 1).comp hM)
          | exact Complex.continuous_re.comp ((continuous_apply_apply 0 0).comp hM))) _
    exact hGc.comp hact
  let I (v : BisectorSphere) : ℝ := ∫ k : bkRayleighCompactSubgroup, G (boundarySphereAction k.val v) ∂bkKHaar
  have hconst (v : BisectorSphere) : I v = I bkNorthPole := by
    obtain ⟨k₀, rfl⟩ := htrans v
    dsimp [I]; simp_rw [← boundarySphereAction_mul]
    exact integral_mul_right_eq_self (μ := bkKHaar)
      (fun k : bkRayleighCompactSubgroup => G (boundarySphereAction k.val bkNorthPole)) k₀
  have hint := hjoint.integrable_of_hasCompactSupport (μ := bkKHaar.prod bkSphereProb) (HasCompactSupport.of_compactSpace _)
  calc I bkNorthPole = ∫ _ : BisectorSphere, I bkNorthPole ∂bkSphereProb := by simp
    _ = ∫ v : BisectorSphere, I v ∂bkSphereProb := integral_congr_ae (Filter.Eventually.of_forall fun v => (hconst v).symm)
    _ = ∫ k : bkRayleighCompactSubgroup, (∫ v : BisectorSphere, G (boundarySphereAction k.val v) ∂bkSphereProb) ∂bkKHaar :=
        (integral_integral_swap hint).symm
    _ = ∫ _ : bkRayleighCompactSubgroup, (∫ v : BisectorSphere, G v ∂bkSphereProb) ∂bkKHaar :=
        integral_congr_ae (Filter.Eventually.of_forall hrot)
    _ = ∫ v : BisectorSphere, G v ∂bkSphereProb := by simp

private theorem bkCartanZ_mul_su2_mul (s t : ℝ) (k : bkRayleighCompactSubgroup) :
    bkCartanZ (bkCartanA s * k.val * bkCartanA t) =
      ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 * Real.cosh (s + t) +
        (1 - ‖(k.val : BisectorMatrix) 0 0‖ ^ 2) * Real.cosh (s - t) := by
  have hsq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsq' (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by rw [mul_comm, hsq]
  have h1 := congrArg Complex.re (congrFun (congrFun (bk_rayleigh_compact_mul_adjoint k) 0) 0)
  have h2 := congrArg Complex.re (congrFun (congrFun k.property 0) 0)
  have h3 := congrArg Complex.re (congrFun (congrFun k.property 1) 1)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Complex.one_re, Complex.add_re, hsq, hsq'] at h1 h2 h3
  have ha00 (x : ℝ) : (bkCartanA x : BisectorMatrix) 0 0 = (Real.exp (x / 2) : ℂ) := by simp [bkCartanA]
  have ha01 (x : ℝ) : (bkCartanA x : BisectorMatrix) 0 1 = 0 := by simp [bkCartanA]
  have ha10 (x : ℝ) : (bkCartanA x : BisectorMatrix) 1 0 = 0 := by simp [bkCartanA]
  have ha11 (x : ℝ) : (bkCartanA x : BisectorMatrix) 1 1 = (Real.exp (-(x / 2)) : ℂ) := by simp [bkCartanA]
  rw [bkCartanZ, bkFrobenius_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    ha00, ha01, ha10, ha11, zero_mul, mul_zero, add_zero, zero_add,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  have he1 : Real.exp ((2 : ℕ) * (s / 2)) * Real.exp ((2 : ℕ) * (t / 2)) = Real.exp (s + t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he2 : Real.exp ((2 : ℕ) * -(s / 2)) * Real.exp ((2 : ℕ) * -(t / 2)) = Real.exp (-(s + t)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he3 : Real.exp ((2 : ℕ) * (s / 2)) * Real.exp ((2 : ℕ) * -(t / 2)) = Real.exp (s - t) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have he4 : Real.exp ((2 : ℕ) * -(s / 2)) * Real.exp ((2 : ℕ) * (t / 2)) = Real.exp (-(s - t)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [Real.cosh_eq, Real.cosh_eq, show ‖(k.val : BisectorMatrix) 1 0‖ ^ 2 = 1 - ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 by linarith,
    show ‖(k.val : BisectorMatrix) 0 1‖ ^ 2 = 1 - ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 by linarith,
    show ‖(k.val : BisectorMatrix) 1 1‖ ^ 2 = ‖(k.val : BisectorMatrix) 0 0‖ ^ 2 by linarith]
  linear_combination (‖(k.val : BisectorMatrix) 0 0‖ ^ 2 / 2) * (he1 + he2) +
    ((1 - ‖(k.val : BisectorMatrix) 0 0‖ ^ 2) / 2) * (he3 + he4)

private theorem bkCartanA_neg (r : ℝ) : bkCartanA (-r) = (bkCartanA r)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bkCartanA]
    · rw [← Complex.exp_add]; ring_nf; simp
    · rw [← Complex.exp_add]; ring_nf; simp

private theorem bk_continuous_arcosh_max : Continuous (fun x : ℝ => Real.arcosh (max 1 x)) := by
  have heq : (fun x : ℝ => Real.arcosh (max 1 x)) =
      fun x => Real.log (max 1 x + Real.sqrt (max 1 x ^ 2 - 1)) := funext fun x => rfl
  rw [heq]
  refine Continuous.log ((continuous_const.max continuous_id).add
    (((continuous_const.max continuous_id).pow 2).sub continuous_const).sqrt) fun x => ?_
  linarith [le_max_left (1 : ℝ) x, Real.sqrt_nonneg (max 1 x ^ 2 - 1)]

private theorem bkSpherical_radial_integral_eq_pos {φ : BKSpinGroup → ℝ}
    (hc : Continuous φ) (hbi : IsBiKInvariant φ)
    (hfe : ∀ x y : BKSpinGroup, (∫ k : bkRayleighCompactSubgroup, φ (x * k.val * y) ∂bkKHaar) = φ x * φ y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (∫ r in (s - t)..(s + t), φ (bkCartanA r) * Real.sinh r) =
      2 * (φ (bkCartanA s) * Real.sinh s) * (φ (bkCartanA t) * Real.sinh t) := by
  let ψ : ℝ → ℝ := fun r => φ (bkCartanA r) * Real.sinh r
  have hψ_odd : ∀ r, ψ (-r) = -ψ r := fun r => by
    dsimp [ψ]; rw [bkCartanA_neg, hbi.inv_eq, Real.sinh_neg]; ring
  have hψ_cont : Continuous ψ := (hc.comp bkCartanA_continuous).mul Real.continuous_sinh
  let F (u : ℝ) : ℝ := φ (bkCartanA (Real.arcosh (max 1 (u * Real.cosh (s + t) + (1 - u) * Real.cosh (s - t)))))
  have hF_cont : Continuous F :=
    (hc.comp bkCartanA_continuous).comp (bk_continuous_arcosh_max.comp (by fun_prop))
  have hstep1 : φ (bkCartanA s) * φ (bkCartanA t) = ∫ u in (0 : ℝ)..1, F u := by
    rw [← hfe (bkCartanA s) (bkCartanA t)]
    have hpt : ∀ k : bkRayleighCompactSubgroup, φ (bkCartanA s * k.val * bkCartanA t) =
        F (‖(k.val : BisectorMatrix) 0 0‖ ^ 2) := fun k => by
      have hz1 : 1 ≤ bkCartanZ (bkCartanA s * k.val * bkCartanA t) := one_le_bkCartanZ _
      rw [hbi.eq_cartanA, bkCartanT_eq_arcosh]
      dsimp [F]; rw [← bkCartanZ_mul_su2_mul s t k, max_eq_right hz1]
    simp_rw [hpt]
    exact bkSU2_avg_norm_sq_00 hF_cont
  have hdenom : 0 < 2 * Real.sinh s * Real.sinh t :=
    mul_pos (mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hs)) (Real.sinh_pos_iff.mpr ht)
  have hcdiff : Real.cosh (s + t) - Real.cosh (s - t) = 2 * Real.sinh s * Real.sinh t := by
    rw [Real.cosh_add, Real.cosh_sub]; ring
  let g : ℝ → ℝ := fun r => (Real.cosh r - Real.cosh (s - t)) / (2 * Real.sinh s * Real.sinh t)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (f := g) (f' := fun r => Real.sinh r / (2 * Real.sinh s * Real.sinh t)) (g := F)
    (a := |s - t|) (b := s + t)
    (fun r _ => ((Real.hasDerivAt_cosh r).sub_const _).div_const _)
    ((Real.continuous_sinh.div_const _).continuousOn)
    hF_cont
  rw [show g |s - t| = 0 by simp [g, Real.cosh_abs],
    show g (s + t) = 1 by dsimp [g]; rw [hcdiff, div_self hdenom.ne']] at hsub
  have hsimp : (∫ r in |s - t|..(s + t), (F ∘ g) r * (Real.sinh r / (2 * Real.sinh s * Real.sinh t))) =
      (∫ r in |s - t|..(s + t), ψ r) / (2 * Real.sinh s * Real.sinh t) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr0 : 0 ≤ r := by
      rw [Set.uIcc_of_le (by cases abs_cases (s - t) <;> linarith)] at hr
      exact (abs_nonneg _).trans hr.1
    have harg : g r * Real.cosh (s + t) + (1 - g r) * Real.cosh (s - t) = Real.cosh r := by
      dsimp [g]; field_simp [hdenom.ne']; linear_combination (Real.cosh r - Real.cosh (s - t)) * hcdiff
    dsimp [Function.comp_apply, F, ψ]
    rw [harg, max_eq_right (Real.one_le_cosh r), Real.arcosh_cosh hr0]; ring
  have hodd_int : (∫ r in (s - t)..(s + t), ψ r) = ∫ r in |s - t|..(s + t), ψ r := by
    by_cases hst : t ≤ s
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp hst))]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable (μ := volume) (s - t) (-(s - t)))
        (hψ_cont.intervalIntegrable (μ := volume) (-(s - t)) (s + t))
      have hzero : (∫ r in (s - t)..(-(s - t)), ψ r) = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg (a := s - t) (b := -(s - t)) ψ
        simp_rw [neg_neg, hψ_odd, intervalIntegral.integral_neg] at hcomp
        linarith
      linarith
  rw [hodd_int]; have hmul := (div_eq_iff hdenom.ne').mp (hsimp.symm.trans (hsub.trans hstep1.symm))
  dsimp [ψ] at hmul ⊢; linarith

private theorem bkSpherical_radial_integral_eq {φ : BKSpinGroup → ℝ}
    (hc : Continuous φ) (hbi : IsBiKInvariant φ)
    (hfe : ∀ x y : BKSpinGroup, (∫ k : bkRayleighCompactSubgroup, φ (x * k.val * y) ∂bkKHaar) = φ x * φ y)
    (s t : ℝ) :
    (∫ r in (s - t)..(s + t), φ (bkCartanA r) * Real.sinh r) =
      2 * (φ (bkCartanA s) * Real.sinh s) * (φ (bkCartanA t) * Real.sinh t) := by
  let ψ : ℝ → ℝ := fun r => φ (bkCartanA r) * Real.sinh r
  have hψ_odd : ∀ r, ψ (-r) = -ψ r := fun r => by
    dsimp [ψ]; rw [bkCartanA_neg, hbi.inv_eq, Real.sinh_neg]; ring
  change (∫ r in (s - t)..(s + t), ψ r) = 2 * ψ s * ψ t
  by_cases hs : s = 0
  · subst hs; simp only [zero_sub, zero_add, ψ, Real.sinh_zero, mul_zero, zero_mul]
    have hcomp := intervalIntegral.integral_comp_neg (a := -t) (b := t) ψ
    simp_rw [neg_neg, hψ_odd, intervalIntegral.integral_neg] at hcomp
    linarith
  by_cases ht : t = 0
  · subst ht; simp [ψ]
  rcases lt_or_gt_of_ne hs with hs' | hs' <;> rcases lt_or_gt_of_ne ht with ht' | ht'
  · have h := bkSpherical_radial_integral_eq_pos hc hbi hfe (neg_pos.mpr hs') (neg_pos.mpr ht')
    have hcomp := intervalIntegral.integral_comp_neg (a := -s - -t) (b := -s + -t) ψ
    simp_rw [hψ_odd, intervalIntegral.integral_neg] at hcomp
    rw [show -(-s + -t) = s + t by ring, show -(-s - -t) = s - t by ring,
      intervalIntegral.integral_symm (s - t) (s + t)] at hcomp
    change (∫ r in (-s - -t)..(-s + -t), ψ r) = 2 * ψ (-s) * ψ (-t) at h
    rw [hψ_odd s, hψ_odd t] at h; linarith
  · have h := bkSpherical_radial_integral_eq_pos hc hbi hfe (neg_pos.mpr hs') ht'
    have hcomp := intervalIntegral.integral_comp_neg (a := -s - t) (b := -s + t) ψ
    simp_rw [hψ_odd, intervalIntegral.integral_neg] at hcomp
    rw [show -(-s + t) = s - t by ring, show -(-s - t) = s + t by ring] at hcomp
    change (∫ r in (-s - t)..(-s + t), ψ r) = 2 * ψ (-s) * ψ t at h
    rw [hψ_odd s] at h; linarith
  · have h := bkSpherical_radial_integral_eq_pos hc hbi hfe hs' (neg_pos.mpr ht')
    change (∫ r in (s - -t)..(s + -t), ψ r) = 2 * ψ s * ψ (-t) at h
    rw [sub_neg_eq_add, ← sub_eq_add_neg, intervalIntegral.integral_symm (s - t) (s + t), hψ_odd t] at h; linarith
  · exact bkSpherical_radial_integral_eq_pos hc hbi hfe hs' ht'

private theorem bkOde_deriv2_eq {ψ : ℝ → ℝ} (hc : Continuous ψ) (hd0 : HasDerivAt ψ 1 0)
    (hfe : ∀ s t : ℝ, (∫ r in (s - t)..(s + t), ψ r) = 2 * ψ s * ψ t) :
    ∃ c : ℝ, (∀ s, DifferentiableAt ℝ ψ s) ∧ (∀ s, DifferentiableAt ℝ (deriv ψ) s) ∧
      ∀ s, deriv (deriv ψ) s = c * ψ s := by
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ψ t₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact one_ne_zero (hd0.deriv.symm.trans (by rw [show ψ = fun _ => 0 from funext hall]; simp))
  have hF (u : ℝ) : HasDerivAt (fun y => ∫ r in (0 : ℝ)..y, ψ r) (ψ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
  have hd1 : ∀ s, HasDerivAt ψ ((ψ (s + t₀) - ψ (s - t₀)) / (2 * ψ t₀)) s := fun s => by
    have heq : ψ = fun x => ((∫ r in (0 : ℝ)..(x + t₀), ψ r) - (∫ r in (0 : ℝ)..(x - t₀), ψ r)) / (2 * ψ t₀) := funext fun x => by
      have hsub := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 (x - t₀)) (hc.intervalIntegrable (μ := volume) (x - t₀) (x + t₀))
      have hx := hfe x t₀; field_simp [ht₀]; linarith
    have hA : HasDerivAt (fun x => ∫ r in (0 : ℝ)..(x + t₀), ψ r) (ψ (s + t₀)) s := by
      have h := ((hF (t₀ + s)).comp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (mul_one _)
      have heqA : (fun x => ∫ r in (0 : ℝ)..(x + t₀), ψ r) = (fun y => ∫ r in (0 : ℝ)..y, ψ r) ∘ (t₀ + ·) :=
        funext fun x => by dsimp only [Function.comp_apply]; rw [add_comm]
      rw [heqA, add_comm s t₀]; exact h
    have hB : HasDerivAt (fun x => ∫ r in (0 : ℝ)..(x - t₀), ψ r) (ψ (s - t₀)) s := by
      have h := ((hF (-t₀ + s)).comp s ((hasDerivAt_id s).const_add (-t₀))).congr_deriv (mul_one _)
      have heqB : (fun x => ∫ r in (0 : ℝ)..(x - t₀), ψ r) = (fun y => ∫ r in (0 : ℝ)..y, ψ r) ∘ (-t₀ + ·) :=
        funext fun x => by dsimp only [Function.comp_apply]; rw [sub_eq_add_neg, add_comm]
      rw [heqB, sub_eq_add_neg, add_comm s (-t₀)]; exact h
    have hD : HasDerivAt (fun x => ((∫ r in (0 : ℝ)..(x + t₀), ψ r) - (∫ r in (0 : ℝ)..(x - t₀), ψ r)) / (2 * ψ t₀))
        ((ψ (s + t₀) - ψ (s - t₀)) / (2 * ψ t₀)) s :=
      (hA.sub hB).div_const (2 * ψ t₀)
    rwa [← heq] at hD
  have hd1' (s : ℝ) : HasDerivAt ψ (deriv ψ s) s := (hd1 s).differentiableAt.hasDerivAt
  have hsum : ∀ s t, ψ (s + t) + ψ (s - t) = 2 * ψ s * deriv ψ t := fun s t => by
    have hA : HasDerivAt (fun x => ∫ r in (0 : ℝ)..(s + x), ψ r) (ψ (s + t)) t :=
      ((hF (s + t)).comp t ((hasDerivAt_id t).const_add s)).congr_deriv (mul_one _)
    have hB : HasDerivAt (fun x => ∫ r in (0 : ℝ)..(s - x), ψ r) (-ψ (s - t)) t :=
      ((hF (s - t)).comp t ((hasDerivAt_id t).const_sub s)).congr_deriv (mul_neg_one _)
    have heq : (fun x => ∫ r in (s - x)..(s + x), ψ r) =
        fun x => (∫ r in (0 : ℝ)..(s + x), ψ r) - (∫ r in (0 : ℝ)..(s - x), ψ r) := funext fun x => by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 (s - x)) (hc.intervalIntegrable (μ := volume) (s - x) (s + x))]
    have hL : HasDerivAt (fun x => ∫ r in (s - x)..(s + x), ψ r) (ψ (s + t) + ψ (s - t)) t := by
      rw [heq]; exact (hA.sub hB).congr_deriv (by ring)
    exact hL.unique (((hd1' t).const_mul (2 * ψ s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => hfe s x))
  have hd2 : ∀ s, HasDerivAt (deriv ψ) ((deriv ψ (s + t₀) - deriv ψ (s - t₀)) / (2 * ψ t₀)) s := fun s => by
    have heq : deriv ψ = fun x => (ψ (x + t₀) - ψ (x - t₀)) / (2 * ψ t₀) := funext fun x => (hd1 x).deriv
    have hA : HasDerivAt (fun x => ψ (x + t₀)) (deriv ψ (s + t₀)) s :=
      ((hd1' (s + t₀)).comp s ((hasDerivAt_id s).add_const t₀)).congr_deriv (mul_one _)
    have hB : HasDerivAt (fun x => ψ (x - t₀)) (deriv ψ (s - t₀)) s :=
      ((hd1' (s - t₀)).comp s ((hasDerivAt_id s).sub_const t₀)).congr_deriv (mul_one _)
    have hD : HasDerivAt (fun x => (ψ (x + t₀) - ψ (x - t₀)) / (2 * ψ t₀))
        ((deriv ψ (s + t₀) - deriv ψ (s - t₀)) / (2 * ψ t₀)) s :=
      (hA.sub hB).div_const (2 * ψ t₀)
    rwa [← heq] at hD
  have hd2' (s : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) s) s := (hd2 s).differentiableAt.hasDerivAt
  have hd3 : DifferentiableAt ℝ (deriv (deriv ψ)) 0 := by
    have heq : deriv (deriv ψ) = fun x => (deriv ψ (x + t₀) - deriv ψ (x - t₀)) / (2 * ψ t₀) := funext fun x => (hd2 x).deriv
    rw [heq]
    exact ((((hd2' (0 + t₀)).comp 0 ((hasDerivAt_id 0).add_const t₀)).sub
      ((hd2' (0 - t₀)).comp 0 ((hasDerivAt_id 0).sub_const t₀))).div_const (2 * ψ t₀)).differentiableAt
  refine ⟨deriv (deriv (deriv ψ)) 0, fun s => (hd1 s).differentiableAt, fun s => (hd2 s).differentiableAt, fun s => ?_⟩
  have h1 : ∀ t, deriv ψ (s + t) - deriv ψ (s - t) = 2 * ψ s * deriv (deriv ψ) t := fun t => by
    have hA : HasDerivAt (fun x => ψ (s + x)) (deriv ψ (s + t)) t :=
      ((hd1' (s + t)).comp t ((hasDerivAt_id t).const_add s)).congr_deriv (mul_one _)
    have hB : HasDerivAt (fun x => ψ (s - x)) (-deriv ψ (s - t)) t :=
      ((hd1' (s - t)).comp t ((hasDerivAt_id t).const_sub s)).congr_deriv (mul_neg_one _)
    have hL : HasDerivAt (fun x => ψ (s + x) + ψ (s - x)) (deriv ψ (s + t) - deriv ψ (s - t)) t :=
      (hA.add hB).congr_deriv (by ring)
    exact hL.unique (((hd2' t).const_mul (2 * ψ s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => hsum s x))
  have hA2 : HasDerivAt (fun x => deriv ψ (s + x)) (deriv (deriv ψ) (s + 0)) 0 :=
    ((hd2' (s + 0)).comp 0 ((hasDerivAt_id 0).const_add s)).congr_deriv (mul_one _)
  have hB2 : HasDerivAt (fun x => deriv ψ (s - x)) (-deriv (deriv ψ) (s - 0)) 0 :=
    ((hd2' (s - 0)).comp 0 ((hasDerivAt_id 0).const_sub s)).congr_deriv (mul_neg_one _)
  have hL2 : HasDerivAt (fun x => deriv ψ (s + x) - deriv ψ (s - x)) (deriv (deriv ψ) (s + 0) + deriv (deriv ψ) (s - 0)) 0 :=
    (hA2.sub hB2).congr_deriv (by ring)
  have h2 := hL2.unique ((hd3.hasDerivAt.const_mul (2 * ψ s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => h1 x))
  simp only [add_zero, sub_zero] at h2; linarith

private theorem bkOde_solve {ψ : ℝ → ℝ} {c : ℝ} (h0 : ψ 0 = 0) (hd0 : deriv ψ 0 = 1)
    (hd1 : ∀ s, DifferentiableAt ℝ ψ s) (hd2 : ∀ s, DifferentiableAt ℝ (deriv ψ) s)
    (hode : ∀ s, deriv (deriv ψ) s = c * ψ s) :
    (c < 0 → ∀ t, ψ t = Real.sin (Real.sqrt (-c) * t) / Real.sqrt (-c)) ∧
    (c = 0 → ∀ t, ψ t = t) ∧
    (0 < c → ∀ t, ψ t = Real.sinh (Real.sqrt c * t) / Real.sqrt c) := by
  refine ⟨fun hc t => ?_, fun hc t => ?_, fun hc t => ?_⟩
  · set r := Real.sqrt (-c)
    have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hr2 : r ^ 2 = -c := Real.sq_sqrt (neg_nonneg.mpr hc.le)
    let u (x : ℝ) := ψ x * Real.cos (r * x) - (deriv ψ x / r) * Real.sin (r * x)
    let v (x : ℝ) := ψ x * Real.sin (r * x) + (deriv ψ x / r) * Real.cos (r * x)
    have hu (x : ℝ) : HasDerivAt u 0 x := by
      have h1 := (hd1 x).hasDerivAt.mul ((Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r))
      have h2 := ((hd2 x).hasDerivAt.div_const r).mul ((Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id x).const_mul r))
      refine (h1.sub h2).congr_deriv ?_; dsimp only [Function.comp_apply]; rw [hode x]; field_simp [hr.ne']
      linear_combination -(ψ x * Real.sin (r * x)) * hr2
    have hv (x : ℝ) : HasDerivAt v 0 x := by
      have h1 := (hd1 x).hasDerivAt.mul ((Real.hasDerivAt_sin (r * x)).comp x ((hasDerivAt_id x).const_mul r))
      have h2 := ((hd2 x).hasDerivAt.div_const r).mul ((Real.hasDerivAt_cos (r * x)).comp x ((hasDerivAt_id x).const_mul r))
      refine (h1.add h2).congr_deriv ?_; dsimp only [Function.comp_apply]; rw [hode x]; field_simp [hr.ne']
      linear_combination (ψ x * Real.cos (r * x)) * hr2
    have hu0 : u t = 0 := (is_const_of_deriv_eq_zero (fun x => (hu x).differentiableAt) (fun x => (hu x).deriv) t 0).trans (by simp [u, h0])
    have hv0 : v t = 1 / r := (is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt) (fun x => (hv x).deriv) t 0).trans (by simp [v, h0, hd0])
    dsimp [u, v] at hu0 hv0
    linear_combination Real.cos (r * t) * hu0 + Real.sin (r * t) * hv0 - ψ t * Real.sin_sq_add_cos_sq (r * t)
  · have hd1_c : ∀ x, deriv ψ x = 1 := fun x =>
      (is_const_of_deriv_eq_zero hd2 (fun y => by rw [hode y, hc, zero_mul]) x 0).trans hd0
    have hsub (x : ℝ) : HasDerivAt (fun y => ψ y - y) 0 x :=
      ((hd1 x).hasDerivAt.sub (hasDerivAt_id x)).congr_deriv (by rw [hd1_c x, sub_self])
    have h := is_const_of_deriv_eq_zero (fun x => (hsub x).differentiableAt) (fun x => (hsub x).deriv) t 0
    simp [h0] at h; linarith
  · set a := Real.sqrt c
    have ha : 0 < a := Real.sqrt_pos.mpr hc
    have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
    let u (x : ℝ) := Real.exp (-a * x) * (deriv ψ x + a * ψ x)
    let v (x : ℝ) := Real.exp (a * x) * (deriv ψ x - a * ψ x)
    have hu (x : ℝ) : HasDerivAt u 0 x := by
      have h1 := (Real.hasDerivAt_exp (-a * x)).comp x ((hasDerivAt_id x).const_mul (-a))
      have h2 := (hd2 x).hasDerivAt.add ((hd1 x).hasDerivAt.const_mul a)
      refine (h1.mul h2).congr_deriv ?_; dsimp only [Function.comp_apply, Pi.add_apply]; rw [hode x]
      linear_combination -(Real.exp (-a * x) * ψ x) * ha2
    have hv (x : ℝ) : HasDerivAt v 0 x := by
      have h1 := (Real.hasDerivAt_exp (a * x)).comp x ((hasDerivAt_id x).const_mul a)
      have h2 := (hd2 x).hasDerivAt.sub ((hd1 x).hasDerivAt.const_mul a)
      refine (h1.mul h2).congr_deriv ?_; dsimp only [Function.comp_apply, Pi.sub_apply]; rw [hode x]
      linear_combination -(Real.exp (a * x) * ψ x) * ha2
    have hu0 : u t = 1 := (is_const_of_deriv_eq_zero (fun x => (hu x).differentiableAt) (fun x => (hu x).deriv) t 0).trans (by simp [u, h0, hd0])
    have hv0 : v t = 1 := (is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt) (fun x => (hv x).deriv) t 0).trans (by simp [v, h0, hd0])
    have hexp : Real.exp (a * t) * Real.exp (-a * t) = 1 := by rw [← Real.exp_add]; simp
    have hexp' : Real.exp (-a * t) * Real.exp (a * t) = 1 := by rw [mul_comm]; exact hexp
    have hmul : 2 * a * ψ t = Real.exp (a * t) - Real.exp (-a * t) := by
      dsimp [u, v] at hu0 hv0
      linear_combination Real.exp (a * t) * hu0 - Real.exp (-a * t) * hv0 -
        (deriv ψ t + a * ψ t) * hexp + (deriv ψ t - a * ψ t) * hexp'
    rw [neg_mul] at hmul
    rw [Real.sinh_eq]; field_simp [ha.ne']; linarith

private theorem bkCharSpherical_classify {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {ρ : BKUnitaryAction V} {χ : BKSpec ρ} (hχ : χ ∈ bkSpecNondeg ρ) :
    ∃ c : ℝ, c ≤ 1 ∧
      (c ≤ 0 → ∀ g, bkCharSpherical χ hχ g = (bkTemperedSpherical (Real.sqrt (-c)) g : ℂ)) ∧
      (0 < c → ∀ g, bkCharSpherical χ hχ g = bkSphericalCoefficient (1 + Real.sqrt c) g) := by
  let φ (g : BKSpinGroup) : ℝ := (bkCharSpherical χ hχ g).re
  have hφ_eq (g : BKSpinGroup) : (φ g : ℂ) = bkCharSpherical χ hχ g :=
    Complex.ext rfl (by simp [bkCharSpherical_im_eq_zero hχ g])
  have hφc : Continuous φ := Complex.continuous_re.comp (bkCharSpherical_continuous hχ)
  have hφbi : IsBiKInvariant φ := fun k₁ k₂ g => congrArg Complex.re (bkCharSpherical_biKInvariant hχ k₁ k₂ g)
  have hφfe (x y : BKSpinGroup) : (∫ k : bkRayleighCompactSubgroup, φ (x * k.val * y) ∂bkKHaar) = φ x * φ y := by
    have h := congrArg Complex.re (bkCharSpherical_functional_eq hχ x y)
    have hint : Integrable (fun k : bkRayleighCompactSubgroup => bkCharSpherical χ hχ (x * k.val * y)) bkKHaar :=
      ((bkCharSpherical_continuous hχ).comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show (∫ k, bkCharSpherical χ hχ (x * k.val * y) ∂bkKHaar).re =
        ∫ k, φ (x * k.val * y) ∂bkKHaar from (Complex.reCLM.integral_comp_comm hint).symm] at h
    simpa [φ, Complex.mul_re, bkCharSpherical_im_eq_zero hχ] using h
  let ψ (r : ℝ) : ℝ := φ (bkCartanA r) * Real.sinh r
  have hφ1 : φ (bkCartanA 0) = 1 := by rw [bkCartanA_zero]; simp [φ, bkCharSpherical_one hχ]
  have hψd0 : HasDerivAt ψ 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsinh : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[≠] 0) (𝓝 1) := by
      simpa [Real.sinh_zero, slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    have hφt : Tendsto (fun t : ℝ => φ (bkCartanA t)) (𝓝[≠] 0) (𝓝 1) := by
      have h := ((hφc.comp bkCartanA_continuous).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [Function.comp_apply, hφ1] at h
    have hmul := hφt.mul hsinh
    rw [mul_one] at hmul
    refine hmul.congr' (Filter.Eventually.of_forall fun t => ?_)
    dsimp [ψ]; rw [Real.sinh_zero, mul_zero, sub_zero, zero_add, div_eq_inv_mul]; ring
  obtain ⟨c, hd1, hd2, hode⟩ := bkOde_deriv2_eq ((hφc.comp bkCartanA_continuous).mul Real.continuous_sinh) hψd0
    (bkSpherical_radial_integral_eq hφc hφbi hφfe)
  obtain ⟨hneg, hzero, hpos⟩ := bkOde_solve (by simp [ψ]) hψd0.deriv hd1 hd2 hode
  have hcle1 : c ≤ 1 := by
    by_contra hgt; push Not at hgt
    set a := Real.sqrt c
    have ha1 : 1 < a := (Real.lt_sqrt zero_le_one).mpr (by linarith)
    have hlim : Tendsto (fun t : ℝ => (1 / (4 * a)) * Real.exp ((a - 1) * t)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id))
    obtain ⟨t, ht1, htgt⟩ := (hlim.eventually (eventually_gt_atTop 1) |>.and (eventually_ge_atTop (1 : ℝ))).exists
    have hnum : (1 / 4 : ℝ) * Real.exp (a * t) ≤ Real.sinh (a * t) := by
      have hat : 1 ≤ a * t := by nlinarith
      rw [Real.sinh_eq]
      have h2 : (2 : ℝ) ≤ Real.exp (2 * (a * t)) := (by linarith : (2 : ℝ) ≤ 2 * (a * t) + 1).trans (Real.add_one_le_exp _)
      have hm : Real.exp (-(a * t)) * Real.exp (2 * (a * t)) = Real.exp (a * t) := by rw [← Real.exp_add]; congr 1; ring
      have hle : Real.exp (-(a * t)) * 2 ≤ Real.exp (a * t) := hm ▸ mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      linarith
    have hden : Real.sinh t ≤ Real.exp t := by rw [Real.sinh_eq]; linarith [Real.exp_pos (-t), Real.exp_pos t]
    have hψt := hpos (by linarith) t
    have hbd : |φ (bkCartanA t)| ≤ 1 := by
      have := bkCharSpherical_norm_le_one hχ (bkCartanA t); rwa [← hφ_eq, Complex.norm_real, Real.norm_eq_abs] at this
    have hsp : 0 < Real.sinh t := Real.sinh_pos_iff.mpr (by linarith)
    have hval : φ (bkCartanA t) = Real.sinh (a * t) / (a * Real.sinh t) := by
      dsimp [ψ] at hψt; field_simp [hsp.ne', show a ≠ 0 by linarith] at hψt ⊢; linarith
    have hexp : Real.exp ((a - 1) * t) * Real.exp t = Real.exp (a * t) := by rw [← Real.exp_add]; congr 1; ring
    have hge1 : 1 < φ (bkCartanA t) := by
      rw [hval, lt_div_iff₀ (mul_pos (by linarith) hsp)]
      have h1 : 1 * (a * Real.sinh t) < (1 / (4 * a)) * Real.exp ((a - 1) * t) * (a * Real.exp t) := by
        calc 1 * (a * Real.sinh t) ≤ 1 * (a * Real.exp t) := by gcongr
          _ < (1 / (4 * a)) * Real.exp ((a - 1) * t) * (a * Real.exp t) := by gcongr
      have h2 : (1 / (4 * a)) * Real.exp ((a - 1) * t) * (a * Real.exp t) = (1 / 4) * Real.exp (a * t) := by
        field_simp [show a ≠ 0 by linarith]; linarith
      linarith
    linarith [le_abs_self (φ (bkCartanA t))]
  refine ⟨c, hcle1, fun hc_le g => ?_, fun hc_pos g => ?_⟩
  · rw [← hφ_eq g, hφbi.eq_cartanA g]; congr 1
    set t := bkCartanT g
    by_cases ht0 : t = 0
    · rw [ht0, hφ1]; unfold bkTemperedSpherical; simp [t, ht0]
    · have hsp : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr (lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0))).ne'
      rcases eq_or_lt_of_le hc_le with rfl | hc_lt
      · unfold bkTemperedSpherical; dsimp only; simp [t, ht0]; exact (eq_div_iff hsp).mpr (hzero rfl t)
      · have hrpos : 0 < Real.sqrt (-c) := Real.sqrt_pos.mpr (neg_pos.mpr hc_lt)
        unfold bkTemperedSpherical; dsimp only; simp [t, ht0, hrpos.ne']
        rw [eq_div_iff (mul_ne_zero hrpos.ne' hsp)]
        have hψt := hneg hc_lt t; dsimp [ψ] at hψt; field_simp [hrpos.ne'] at hψt; linarith
  · rw [← hφ_eq g, hφbi.eq_cartanA g]
    set t := bkCartanT g
    by_cases ht0 : t = 0
    · rw [ht0, hφ1]; unfold bkSphericalCoefficient; change (1 : ℂ) = if t = 0 then 1 else _; simp [ht0]
    · have hsp : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr (lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0))).ne'
      have hapos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
      unfold bkSphericalCoefficient
      change (φ (bkCartanA t) : ℂ) = if t = 0 then 1 else ((Real.sinh ((1 + Real.sqrt c - 1) * t) /
        ((1 + Real.sqrt c - 1) * Real.sinh t) : ℝ) : ℂ)
      simp only [ht0, ↓reduceIte, add_sub_cancel_left]; congr 1
      rw [eq_div_iff (mul_ne_zero hapos.ne' hsp)]
      have hψt := hpos hc_pos t; dsimp [ψ] at hψt; field_simp [hapos.ne'] at hψt; linarith

end RadialODEClassification

/-! ## Section 4: Measurability, Bochner–Godement Spectral Rep, Exclusion, and `V^K` Decay -/

section SpectralRepAndDecay

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def bkSpecParam (ρ : BKUnitaryAction V) (χ : BKSpec ρ) : ℝ :=
  if h : χ ∈ bkSpecNondeg ρ then Classical.choose (bkCharSpherical_classify h) else 0

private theorem bkSpecParam_spec {ρ : BKUnitaryAction V} {χ : BKSpec ρ} (hχ : χ ∈ bkSpecNondeg ρ) :
    bkSpecParam ρ χ ≤ 1 ∧
      (bkSpecParam ρ χ ≤ 0 → ∀ g, bkCharSpherical χ hχ g =
        (bkTemperedSpherical (Real.sqrt (-bkSpecParam ρ χ)) g : ℂ)) ∧
      (0 < bkSpecParam ρ χ → ∀ g, bkCharSpherical χ hχ g =
        bkSphericalCoefficient (1 + Real.sqrt (bkSpecParam ρ χ)) g) := by
  simpa [bkSpecParam, hχ] using Classical.choose_spec (bkCharSpherical_classify hχ)

private theorem bkCharSpherical_approxId_tendsto {ρ : BKUnitaryAction V} {χ : BKSpec ρ}
    (hχ : χ ∈ bkSpecNondeg ρ) :
    Tendsto (fun n => χ (bkConvMem ρ (bkApproxId n))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp
    (((bkCharSpherical_continuous hχ).comp bkCartanA_continuous).continuousAt (x := 0)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hδn : 1 / ((n : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; nlinarith
  rw [bkCharSpherical_eval_test hχ (bkApproxId n), dist_eq_norm]
  have hi1 : Integrable (fun g => bkApproxId n g * bkCharSpherical χ hχ g) bkHaar :=
    ((bkApproxId n).continuous'.mul (bkCharSpherical_continuous hχ)).integrable_of_hasCompactSupport (bkApproxId n).compact'.mul_right
  have hi2 : Integrable (fun g => bkApproxId n g * (1 : ℂ)) bkHaar := (bkApproxId n).integrable.mul_const _
  have heq : (∫ g, bkApproxId n g * bkCharSpherical χ hχ g ∂bkHaar) - 1 =
      ∫ g, bkApproxId n g • (bkCharSpherical χ hχ g - 1) ∂bkHaar := by
    simp_rw [smul_eq_mul, mul_sub]; rw [integral_sub hi1 hi2, integral_mul_const]
    have h1 : (∫ g, bkApproxId n g ∂bkHaar) = 1 := bkRadialBump_integral _ _
    rw [h1, one_mul]
  rw [heq]
  refine (bkRadialBump_avg_norm_le (le_refl 0) (by positivity) (by positivity : 0 ≤ ε / 2)
    (F := fun g => bkCharSpherical χ hχ g - 1) ((bkCharSpherical_continuous hχ).sub continuous_const)
    fun g htg => ?_).trans_lt (half_lt_self hε)
  change ‖bkCharSpherical χ hχ g - 1‖ ≤ ε / 2
  rw [(bkCharSpherical_biKInvariant hχ).eq_cartanA g, ← bkCharSpherical_one hχ, ← bkCartanA_zero, ← dist_eq_norm]
  have htg' : bkCartanT g < 1 / ((n : ℝ) + 1) := by simpa [sub_zero, abs_of_nonneg (bkCartanT_nonneg g)] using htg
  exact (hcl (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (bkCartanT_nonneg g)]; exact htg'.trans hδn)).le

private def bkCharSphericalExt (ρ : BKUnitaryAction V) (g : BKSpinGroup) (χ : BKSpec ρ) : ℂ :=
  if h : χ ∈ bkSpecNondeg ρ then bkCharSpherical χ h g else 0

private theorem bkCharSphericalExt_measurable (ρ : BKUnitaryAction V) (g : BKSpinGroup) :
    Measurable (bkCharSphericalExt ρ g) := by
  let fn (n : ℕ) (χ : BKSpec ρ) : ℂ := χ (bkConvMem ρ (bkBiKShift (bkApproxId n) g))
  have hmeas (n : ℕ) : Measurable (fn n) :=
    (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ (bkBiKShift (bkApproxId n) g))).continuous.measurable
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun χ => ?_)
  by_cases hχ : χ ∈ bkSpecNondeg ρ
  · rw [show bkCharSphericalExt ρ g χ = bkCharSpherical χ hχ g by simp [bkCharSphericalExt, hχ]]
    have hlim := (bkCharSpherical_approxId_tendsto hχ).const_mul (bkCharSpherical χ hχ g)
    simp only [mul_one] at hlim
    refine hlim.congr' ((bkCharSpherical_approxId_tendsto hχ).eventually_ne one_ne_zero |>.mono fun n hn => ?_)
    dsimp [fn]; rw [bkCharSpherical_eq_div hχ hn g, div_mul_cancel₀ _ hn]
  · have h0 : ∀ n, fn n χ = 0 := fun n => by by_contra hne; exact hχ ⟨bkBiKShift (bkApproxId n) g, hne⟩
    simp [h0, bkCharSphericalExt, hχ]

private theorem tendsto_six_sin_sub_div_cube :
    Tendsto (fun u : ℝ => 6 * (Real.sin u - u) / u ^ 3) (𝓝[>] 0) (𝓝 (-1)) := by
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |6 * (Real.sin u - u) / u ^ 3 + 1| ≤ u := by
    intro u ⟨hu0, hu1⟩
    have hlow : ∀ x ∈ Set.Icc (0 : ℝ) u, 1 - x ^ 2 / 2 ≤ Real.cos x := fun x hx => by
      have hm : MonotoneOn (fun y => Real.cos y - 1 + y ^ 2 / 2) (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop) (by fun_prop) fun y hy => ?_
        have hd : HasDerivAt (fun z => Real.cos z - 1 + z ^ 2 / 2) (y - Real.sin y) y :=
          (((Real.hasDerivAt_cos y).sub_const 1).add ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by norm_num; ring)
        rw [hd.deriv]; linarith [Real.sin_le (interior_subset hy).1]
      have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1; simp at h0; linarith
    have hup : ∀ x ∈ Set.Icc (0 : ℝ) u, Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 3 / 6 := fun x hx => by
      have hsin : ∀ y ∈ Set.Icc (0 : ℝ) x, y - y ^ 2 / 2 ≤ Real.sin y := fun y hy => by
        have hm : MonotoneOn (fun z => Real.sin z - z + z ^ 2 / 2) (Set.Icc 0 y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop) (by fun_prop) fun z hz => ?_
          have hd : HasDerivAt (fun w => Real.sin w - w + w ^ 2 / 2) (Real.cos z - 1 + z) z :=
            (((Real.hasDerivAt_sin z).sub (hasDerivAt_id z)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring_nf)
          rw [hd.deriv]
          have hz' := interior_subset hz
          have hcz := hlow z ⟨hz'.1, hz'.2.trans (hy.2.trans hx.2)⟩
          have hz1 : z ≤ 1 := hz'.2.trans (hy.2.trans (hx.2.trans hu1.le))
          nlinarith [hz'.1, hz1]
        have h0 := hm ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1; simp at h0; linarith
      have hm : MonotoneOn (fun y => 1 - y ^ 2 / 2 + y ^ 3 / 6 - Real.cos y) (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop) (by fun_prop) fun y hy => ?_
        have hd : HasDerivAt (fun z => 1 - z ^ 2 / 2 + z ^ 3 / 6 - Real.cos z) (Real.sin y - y + y ^ 2 / 2) y :=
          ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 3 y).div_const 6)).sub (Real.hasDerivAt_cos y)).congr_deriv (by norm_num; ring)
        rw [hd.deriv]; linarith [hsin y (interior_subset hy)]
      have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1; simp at h0; linarith
    have hm1 : MonotoneOn (fun x => Real.sin x - x + x ^ 3 / 6) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) fun x hx => ?_
      have hd : HasDerivAt (fun z => Real.sin z - z + z ^ 3 / 6) (Real.cos x - 1 + x ^ 2 / 2) x :=
        (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]; linarith [hlow x (interior_subset hx)]
    have hm2 : MonotoneOn (fun x => x - x ^ 3 / 6 + x ^ 4 / 24 - Real.sin x) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) fun x hx => ?_
      have hd : HasDerivAt (fun z => z - z ^ 3 / 6 + z ^ 4 / 24 - Real.sin z) (1 - x ^ 2 / 2 + x ^ 3 / 6 - Real.cos x) x :=
        ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_sin x)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]; linarith [hup x (interior_subset hx)]
    have h1 := hm1 ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le; simp at h1
    have h2 := hm2 ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le; simp at h2
    have hrew : 6 * (Real.sin u - u) / u ^ 3 + 1 = 6 * (Real.sin u - u + u ^ 3 / 6) / u ^ 3 := by
      field_simp [hu0.ne']
    rw [hrew, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hu0 4]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hε))] with u hu0 hult
  rw [Real.dist_eq, sub_neg_eq_add]
  exact (hbound u ⟨hu0, hult.trans_le (min_le_left _ _)⟩).trans_lt (hult.trans_le (min_le_right _ _))

private theorem tendsto_six_sinh_sub_div_cube :
    Tendsto (fun u : ℝ => 6 * (Real.sinh u - u) / u ^ 3) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |6 * (Real.sinh u - u) / u ^ 3 - 1| ≤ 6 * Real.cosh 1 * u := by
    intro u ⟨hu0, hu1⟩
    have hlow : ∀ x ∈ Set.Icc (0 : ℝ) u, 1 + x ^ 2 / 2 ≤ Real.cosh x := fun x hx => by
      have hm : MonotoneOn (fun y => Real.cosh y - 1 - y ^ 2 / 2) (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop) (by fun_prop) fun y hy => ?_
        have hd : HasDerivAt (fun z => Real.cosh z - 1 - z ^ 2 / 2) (Real.sinh y - y) y :=
          (((Real.hasDerivAt_cosh y).sub_const 1).sub ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring_nf)
        rw [hd.deriv]
        have hm' : MonotoneOn (fun z => Real.sinh z - z) (Set.Icc 0 y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop) (by fun_prop) fun z _ => ?_
          have hd' : HasDerivAt (fun w => Real.sinh w - w) (Real.cosh z - 1) z := (Real.hasDerivAt_sinh z).sub (hasDerivAt_id z)
          rw [hd'.deriv]; linarith [Real.one_le_cosh z]
        have h0 := hm' ⟨le_rfl, (interior_subset hy).1⟩ ⟨(interior_subset hy).1, le_rfl⟩ (interior_subset hy).1
        simp only [Real.sinh_zero, sub_self] at h0; linarith
      have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1; simp at h0; linarith
    have hup : ∀ x ∈ Set.Icc (0 : ℝ) u, Real.cosh x ≤ 1 + x ^ 2 / 2 + Real.cosh 1 * x ^ 3 := fun x hx => by
      have hsh : ∀ y ∈ Set.Icc (0 : ℝ) x, Real.sinh y ≤ y + Real.cosh 1 * y ^ 2 := fun y hy => by
        have hm : MonotoneOn (fun z => z + Real.cosh 1 * z ^ 2 - Real.sinh z) (Set.Icc 0 y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y) (by fun_prop) (by fun_prop) fun z hz => ?_
          have hd : HasDerivAt (fun w => w + Real.cosh 1 * w ^ 2 - Real.sinh w) (1 + 2 * Real.cosh 1 * z - Real.cosh z) z :=
            (((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (Real.cosh 1))).sub (Real.hasDerivAt_sinh z)).congr_deriv (by norm_num; ring)
          rw [hd.deriv]
          have hcz : Real.cosh z ≤ 1 + Real.cosh 1 * z := by
            have hmc : MonotoneOn (fun w => 1 + Real.cosh 1 * w - Real.cosh w) (Set.Icc 0 z) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) (by fun_prop) (by fun_prop) fun w hw => ?_
              have hdw : HasDerivAt (fun r => 1 + Real.cosh 1 * r - Real.cosh r) (Real.cosh 1 - Real.sinh w) w :=
                (((hasDerivAt_const w (1 : ℝ)).add ((hasDerivAt_id w).const_mul (Real.cosh 1))).sub (Real.hasDerivAt_cosh w)).congr_deriv (by ring_nf)
              rw [hdw.deriv]
              have hw1 : w ≤ 1 := (interior_subset hw).2.trans ((interior_subset hz).2.trans (hy.2.trans (hx.2.trans hu1.le)))
              have hlt : Real.sinh w ≤ Real.cosh w := by rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-w)]
              have hcm : Real.cosh w ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (interior_subset hw).1, abs_of_nonneg zero_le_one]; exact hw1)
              linarith
            have h0 := hmc ⟨le_rfl, (interior_subset hz).1⟩ ⟨(interior_subset hz).1, le_rfl⟩ (interior_subset hz).1
            simp at h0; linarith
          nlinarith [(interior_subset hz).1, Real.one_le_cosh 1]
        have h0 := hm ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1; simp at h0; linarith
      have hm : MonotoneOn (fun y => 1 + y ^ 2 / 2 + Real.cosh 1 * y ^ 3 - Real.cosh y) (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) (by fun_prop) (by fun_prop) fun y hy => ?_
        have hd : HasDerivAt (fun z => 1 + z ^ 2 / 2 + Real.cosh 1 * z ^ 3 - Real.cosh z) (y + 3 * Real.cosh 1 * y ^ 2 - Real.sinh y) y :=
          ((((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2)).add
            ((hasDerivAt_pow 3 y).const_mul (Real.cosh 1))).sub (Real.hasDerivAt_cosh y)).congr_deriv (by norm_num; ring)
        rw [hd.deriv]; nlinarith [hsh y (interior_subset hy), Real.one_le_cosh 1, sq_nonneg y]
      have h0 := hm ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1; simp at h0; linarith
    have hm1 : MonotoneOn (fun x => Real.sinh x - x - x ^ 3 / 6) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) fun x hx => ?_
      have hd : HasDerivAt (fun z => Real.sinh z - z - z ^ 3 / 6) (Real.cosh x - 1 - x ^ 2 / 2) x :=
        (((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]; linarith [hlow x (interior_subset hx)]
    have hm2 : MonotoneOn (fun x => x + x ^ 3 / 6 + Real.cosh 1 * x ^ 4 - Real.sinh x) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop) (by fun_prop) fun x hx => ?_
      have hd : HasDerivAt (fun z => z + z ^ 3 / 6 + Real.cosh 1 * z ^ 4 - Real.sinh z)
          (1 + x ^ 2 / 2 + 4 * Real.cosh 1 * x ^ 3 - Real.cosh x) x :=
        ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 4 x).const_mul (Real.cosh 1))).sub (Real.hasDerivAt_sinh x)).congr_deriv (by norm_num; ring)
      rw [hd.deriv]; nlinarith [hup x (interior_subset hx), Real.one_le_cosh 1, pow_nonneg (interior_subset hx).1 3]
    have h1 := hm1 ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le; simp at h1
    have h2 := hm2 ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le; simp at h2
    have hrew : 6 * (Real.sinh u - u) / u ^ 3 - 1 = 6 * (Real.sinh u - u - u ^ 3 / 6) / u ^ 3 := by
      field_simp [hu0.ne']
    rw [hrew, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hu0 4]
  rw [Metric.tendsto_nhds]; intro ε hε
  have hC : 0 < 6 * Real.cosh 1 := by linarith [Real.one_le_cosh 1]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (div_pos hε hC)))] with u hu0 hult
  rw [Real.dist_eq]
  have hle := hbound u ⟨hu0, hult.trans_le (min_le_left _ _)⟩
  have hlt : 6 * Real.cosh 1 * u < ε := (lt_div_iff₀' hC).mp (hult.trans_le (min_le_right _ _))
  exact hle.trans_lt hlt

private theorem bkSpecParam_measurable (ρ : BKUnitaryAction V) :
    Measurable (bkSpecParam ρ) := by
  let approx (n : ℕ) (χ : BKSpec ρ) : ℝ :=
    (bkSpecNondeg ρ).indicator (fun χ =>
      let h := (1 : ℝ) / ((n : ℝ) + 1)
      6 / h ^ 3 * (Real.sinh h * (bkCharSphericalExt ρ (bkCartanA h) χ).re - h)) χ
  have happrox_meas (n : ℕ) : Measurable (approx n) :=
    (measurable_const.mul ((measurable_const.mul (Complex.continuous_re.measurable.comp
      (bkCharSphericalExt_measurable ρ _))).sub measurable_const)).indicator
      (bkSpecNondeg_isOpen ρ).measurableSet
  refine measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr fun χ => ?_)
  by_cases hχ : χ ∈ bkSpecNondeg ρ
  · obtain ⟨_, hle, hgt⟩ := bkSpecParam_spec hχ
    set c := bkSpecParam ρ χ
    rcases lt_trichotomy c 0 with hc | hc | hc
    · set r := Real.sqrt (-c)
      have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hc)
      have hr2 : -(r ^ 2) = c := by rw [Real.sq_sqrt (neg_nonneg.mpr hc.le), neg_neg]
      have hcomp := (tendsto_six_sin_sub_div_cube.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r).trans (by simp))
          (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)))).const_mul (r ^ 2)
      simp only [mul_neg, mul_one, hr2] at hcomp
      refine hcomp.congr' (Filter.Eventually.of_forall fun n => ?_)
      have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hsp : Real.sinh (1 / ((n : ℝ) + 1)) ≠ 0 := (Real.sinh_pos_iff.mpr hh).ne'
      dsimp [approx, bkCharSphericalExt]
      rw [Set.indicator_of_mem hχ]; simp only [hχ, ↓reduceDIte, hle hc.le, Complex.ofReal_re]
      unfold bkTemperedSpherical; rw [bkCartanT_bkCartanA hh.le]; simp only [hh.ne', hr.ne', ↓reduceIte]
      field_simp [hh.ne', hr.ne', hsp]
    · have hpt : ∀ n : ℕ, approx n χ = 0 := fun n => by
        have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hsp : Real.sinh (1 / ((n : ℝ) + 1)) ≠ 0 := (Real.sinh_pos_iff.mpr hh).ne'
        dsimp [approx, bkCharSphericalExt]
        rw [Set.indicator_of_mem hχ]
        simp only [hχ, ↓reduceDIte, hle hc.le, hc, neg_zero, Real.sqrt_zero, Complex.ofReal_re]
        unfold bkTemperedSpherical; rw [bkCartanT_bkCartanA hh.le]; simp only [hh.ne', ↓reduceIte]
        rw [mul_div_cancel₀ _ hsp, sub_self, mul_zero]
      simp_rw [hpt, hc]; exact tendsto_const_nhds
    · set a := Real.sqrt c
      have ha : 0 < a := Real.sqrt_pos.mpr hc
      have ha2 : a ^ 2 = c := Real.sq_sqrt hc.le
      have hcomp := (tendsto_six_sinh_sub_div_cube.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).trans (by simp))
          (Filter.Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)))).const_mul (a ^ 2)
      simp only [mul_one, ha2] at hcomp
      refine hcomp.congr' (Filter.Eventually.of_forall fun n => ?_)
      have hh : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hsp : Real.sinh (1 / ((n : ℝ) + 1)) ≠ 0 := (Real.sinh_pos_iff.mpr hh).ne'
      dsimp [approx, bkCharSphericalExt]
      rw [Set.indicator_of_mem hχ]; simp only [hχ, ↓reduceDIte, hgt hc]
      rw [← ha2]; unfold bkSphericalCoefficient
      change a ^ 2 * (6 * (Real.sinh (a * (1 / ((n : ℝ) + 1))) - a * (1 / ((n : ℝ) + 1))) /
        (a * (1 / ((n : ℝ) + 1))) ^ 3) =
        6 / (1 / ((n : ℝ) + 1)) ^ 3 * (Real.sinh (1 / ((n : ℝ) + 1)) *
          (if bkCartanT (bkCartanA (1 / ((n : ℝ) + 1))) = 0 then (1 : ℂ) else
            ((Real.sinh ((1 + a - 1) * bkCartanT (bkCartanA (1 / ((n : ℝ) + 1)))) /
              ((1 + a - 1) * Real.sinh (bkCartanT (bkCartanA (1 / ((n : ℝ) + 1))))) : ℝ) : ℂ)).re -
          1 / ((n : ℝ) + 1))
      rw [bkCartanT_bkCartanA hh.le]; simp only [hh.ne', ↓reduceIte, add_sub_cancel_left, Complex.ofReal_re]
      field_simp [hh.ne', ha.ne', hsp]
  · simp [approx, bkSpecParam, hχ]

private theorem bkBiKShift_approxId_L1_le_one (n : ℕ) (x : BKSpinGroup) :
    (∫ h, ‖bkBiKShift (bkApproxId n) x h‖ ∂bkHaar) ≤ 1 := by
  have h1 : ∀ h, ‖bkBiKShift (bkApproxId n) x h‖ ≤
      ∫ k : bkRayleighCompactSubgroup, ‖bkApproxId n (x⁻¹ * k.val * h)‖ ∂bkKHaar := fun h =>
    norm_integral_le_integral_norm _
  have hFk : Integrable (fun p : BKSpinGroup × bkRayleighCompactSubgroup =>
      ‖bkApproxId n (x⁻¹ * p.2.val * p.1)‖) (bkHaar.prod bkKHaar) :=
    ((bkApproxId n).continuous'.norm.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((((isCompact_univ : IsCompact (Set.univ : Set bkRayleighCompactSubgroup)).prod (bkApproxId n).compact').image
          (((continuous_inv.comp (continuous_subtype_val.comp continuous_fst)).mul (continuous_const (y := x))).mul continuous_snd)).prod isCompact_univ)
        fun p hp => ⟨by
          by_contra hn; apply hp
          have h0 : bkApproxId n (x⁻¹ * p.2.val * p.1) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm =>
              hn ⟨(p.2, x⁻¹ * p.2.val * p.1), ⟨Set.mem_univ _, hm⟩, by dsimp only [Pi.mul_apply, Function.comp_apply]; group⟩
          simp [h0], Set.mem_univ _⟩)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    hFk.integral_prod_left (Filter.Eventually.of_forall h1)).trans ?_
  rw [integral_integral_swap hFk]
  have hinner (k : bkRayleighCompactSubgroup) : (∫ h, ‖bkApproxId n (x⁻¹ * k.val * h)‖ ∂bkHaar) = 1 := by
    rw [integral_mul_left_eq_self (μ := bkHaar) (fun h => ‖bkApproxId n h‖) (x⁻¹ * k.val)]
    exact bkRadialBump_norm_integral _ _
  simp [hinner]

/-- Pointwise spectral formula `⟪ρ.operator g u, u⟫_ℂ = ∫ χ, bkCharSphericalExt ρ g χ ∂(bkSpecMeas ρ u)`
proved via `gelfandStarTransform` + approximate-identity DCT (no product-measure Fubini on `BKSpec ρ`). -/
private theorem bkSpec_coeff_eq_integral (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ)
    (g : BKSpinGroup) :
    ⟪ρ.operator g u.1, u.1⟫_ℂ = ∫ χ, bkCharSphericalExt ρ g χ ∂bkSpecMeas ρ u := by
  let μu := bkSpecMeas ρ u
  have : IsFiniteMeasure μu := StarAlgHom.isFiniteMeasure_representationDiagMeasure (bkSpecRep ρ) u
  let RHS (x : BKSpinGroup) : ℂ := ∫ χ, bkCharSphericalExt ρ x χ ∂μu
  have hRHS_cont : Continuous RHS := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun x => (bkCharSphericalExt_measurable ρ x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun χ => by
        unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_norm_le_one h x; simp)
      (integrable_const 1)
      (Filter.Eventually.of_forall fun χ => by
        unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_continuous h; exact continuous_const)
  have hRHS_bi : IsBiKInvariant RHS := fun k₁ k₂ x => by
    refine integral_congr_ae (Filter.Eventually.of_forall fun χ => ?_)
    unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_biKInvariant h k₁ k₂ x; rfl
  have htest (f : BKBiKTest) : (∫ x, f x * (⟪ρ.operator x u.1, u.1⟫_ℂ - RHS x) ∂bkHaar) = 0 := by
    have hL : (∫ x, f x * ⟪ρ.operator x u.1, u.1⟫_ℂ ∂bkHaar) = ⟪u, bkConvOp ρ f u⟫_ℂ := by
      rw [bkConvOp_inner]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [bkKFixed_inner_symm])
    let Λ : bkConvAlg ρ →L[ℂ] ℂ :=
      { toFun := fun a => ⟪u, (a : bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) u⟫_ℂ
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp
        cont := continuous_const.inner ((ContinuousLinearMap.apply ℂ _ u).continuous.comp continuous_subtype_val) }
    have hΛ_int (a : bkConvAlg ρ) : Λ a = ∫ χ, χ a ∂μu := by
      simpa [Λ, bkSpecRep, μu, bkSpecMeas] using
        (StarAlgHom.integral_representationDiagMeasure (bkSpecRep ρ) u (gelfandStarTransform (bkConvAlg ρ) a)).symm
    have hstep (n : ℕ) : ⟪u, bkConvOp ρ f (bkConvOp ρ (bkApproxId n) u)⟫_ℂ =
        ∫ x, f x * (∫ χ, χ (bkConvMem ρ (bkBiKShift (bkApproxId n) x)) ∂μu) ∂bkHaar := by
      have hint : Integrable (fun x => f x • bkConvMem ρ (bkBiKShift (bkApproxId n) x)) bkHaar :=
        (f.continuous'.smul (bkConvMem_bkBiKShift_continuous ρ (bkApproxId n))).integrable_of_hasCompactSupport
          f.compact'.smul_right
      have h1 : ⟪u, bkConvOp ρ f (bkConvOp ρ (bkApproxId n) u)⟫_ℂ = Λ (bkConvMem ρ (f.conv (bkApproxId n))) := by
        change ⟪u, (bkConvOp ρ f * bkConvOp ρ (bkApproxId n)) u⟫_ℂ = _
        rw [bkConvOp_mul]; rfl
      rw [h1, bkConvMem_conv_eq_integral ρ f (bkApproxId n)]
      change (Λ.restrictScalars ℝ) (∫ x, f x • bkConvMem ρ (bkBiKShift (bkApproxId n) x) ∂bkHaar) = _
      rw [← (Λ.restrictScalars ℝ).integral_comp_comm hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change Λ (f x • bkConvMem ρ (bkBiKShift (bkApproxId n) x)) = _
      rw [map_smul, smul_eq_mul, hΛ_int]
    have hlimL : Tendsto (fun n => ⟪u, bkConvOp ρ f (bkConvOp ρ (bkApproxId n) u)⟫_ℂ) atTop
        (𝓝 ⟪u, bkConvOp ρ f u⟫_ℂ) :=
      (continuous_const.inner (bkConvOp ρ f).continuous).continuousAt.tendsto.comp (bkConvOp_approxId_tendsto ρ u)
    have hχ_bd (n : ℕ) (x : BKSpinGroup) (χ : BKSpec ρ) :
        ‖χ (bkConvMem ρ (bkBiKShift (bkApproxId n) x))‖ ≤ 1 :=
      (bkSpec_norm_apply_le χ _).trans
        ((bkConvMem_norm ρ _ ▸ bkConvOp_norm_le ρ _).trans (bkBiKShift_approxId_L1_le_one n x))
    have hlimR : Tendsto (fun n => ∫ x, f x * (∫ χ, χ (bkConvMem ρ (bkBiKShift (bkApproxId n) x)) ∂μu) ∂bkHaar)
        atTop (𝓝 (∫ x, f x * RHS x ∂bkHaar)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * μu.real Set.univ)
        (fun n => (f.continuous'.mul (by
          have hc : Continuous (fun x => Λ (bkConvMem ρ (bkBiKShift (bkApproxId n) x))) :=
            Λ.continuous.comp (bkConvMem_bkBiKShift_continuous ρ (bkApproxId n))
          simpa only [hΛ_int] using hc)).aestronglyMeasurable)
        (f.integrable.norm.mul_const _)
        (fun n => Filter.Eventually.of_forall fun x => by
          rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hχ_bd n x))).trans_eq (by ring))
        (Filter.Eventually.of_forall fun x => Tendsto.const_mul (f x) ?_)
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ (bkBiKShift (bkApproxId n) x))).continuous.aestronglyMeasurable)
        (integrable_const 1)
        (fun n => Filter.Eventually.of_forall (hχ_bd n x))
        (Filter.Eventually.of_forall fun χ => by
          by_cases hχ : χ ∈ bkSpecNondeg ρ
          · rw [show bkCharSphericalExt ρ x χ = bkCharSpherical χ hχ x by simp [bkCharSphericalExt, hχ]]
            have hlim := (bkCharSpherical_approxId_tendsto hχ).const_mul (bkCharSpherical χ hχ x)
            simp only [mul_one] at hlim
            refine hlim.congr' ((bkCharSpherical_approxId_tendsto hχ).eventually_ne one_ne_zero |>.mono fun n hn => ?_)
            rw [bkCharSpherical_eq_div hχ hn x, div_mul_cancel₀ _ hn]
          · have h0 : ∀ n, χ (bkConvMem ρ (bkBiKShift (bkApproxId n) x)) = 0 := fun n => by
              by_contra hne; exact hχ ⟨bkBiKShift (bkApproxId n) x, hne⟩
            simp [h0, bkCharSphericalExt, hχ])
    have hEq := tendsto_nhds_unique (hlimL.congr hstep) hlimR
    have hi1 : Integrable (fun x => f x * ⟪ρ.operator x u.1, u.1⟫_ℂ) bkHaar :=
      (f.continuous'.mul ((ρ.strong_continuous u.1).inner continuous_const)).integrable_of_hasCompactSupport f.compact'.mul_right
    have hi2 : Integrable (fun x => f x * RHS x) bkHaar :=
      (f.continuous'.mul hRHS_cont).integrable_of_hasCompactSupport f.compact'.mul_right
    simp_rw [mul_sub]; rw [integral_sub hi1 hi2, hL, hEq, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_integral_bkBiKTest_eq_zero
    (((ρ.strong_continuous u.1).inner continuous_const).sub hRHS_cont)
    (fun k₁ k₂ x => by
      dsimp only [Pi.sub_apply]
      rw [ρ.map_mul, ρ.map_mul, u.2 k₂, bkUnitaryAction_inner_inv, ← Subgroup.coe_inv, u.2 k₁⁻¹, hRHS_bi k₁ k₂ x])
    htest g)

private theorem bkSpec_sinh_div_strictMono :
    StrictMonoOn (fun a : ℝ => Real.sinh a / a) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    ((Real.continuous_sinh.continuousOn).div continuousOn_id fun x hx => ne_of_gt hx) fun x hx => ?_
  have hx0 : 0 < x := by simpa using hx
  have hd : HasDerivAt (fun y => Real.sinh y / y) ((Real.cosh x * x - Real.sinh x) / x ^ 2) x :=
    ((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx0.ne').congr_deriv (by simp)
  rw [hd.deriv]
  refine div_pos ?_ (sq_pos_of_pos hx0)
  have hstr : StrictMonoOn (fun y => Real.cosh y * y - Real.sinh y) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun y hy => by
      have hy0 : 0 < y := by simpa using hy
      have hd' : HasDerivAt (fun z => Real.cosh z * z - Real.sinh z) (Real.sinh y * y) y :=
        (((Real.hasDerivAt_cosh y).mul (hasDerivAt_id y)).sub (Real.hasDerivAt_sinh y)).congr_deriv (by simp)
      rw [hd'.deriv]; exact mul_pos (Real.sinh_pos_iff.mpr hy0) hy0
  simpa using hstr (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx0.le hx0

private theorem bkSpec_band_isCompact (ρ : BKUnitaryAction V) {s₁ : ℝ} (hs₁ : 1 < s₁) :
    IsCompact (bkSpecNondeg ρ ∩ {χ | 0 < bkSpecParam ρ χ} ∩
      (fun χ => 1 + Real.sqrt (bkSpecParam ρ χ)) ⁻¹' Set.Icc s₁ 2) := by
  let f₀ : BKBiKTest := bkRadialBump (le_refl 0) zero_lt_one
  let δ₀ : ℝ := ∫ g, (f₀ g).re * bkHarishChandraXi g ∂bkHaar
  have hδ₀ : 0 < δ₀ := by
    have hXi_c : Continuous bkHarishChandraXi := by
      have ht : Continuous (fun t : ℝ => if t = 0 then (1 : ℝ) else t / Real.sinh t) := by
        rw [continuous_iff_continuousAt]; intro t
        by_cases ht0 : t = 0
        · subst ht0; rw [ContinuousAt]; simp only [↓reduceIte]
          have hlim : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
            simpa [Real.sinh_zero, slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
          have hinv : Tendsto (fun x : ℝ => x / Real.sinh x) (𝓝[≠] 0) (𝓝 1) := by
            have hq := hlim.inv₀ one_ne_zero
            rw [inv_one] at hq
            exact hq.congr' (eventually_nhdsWithin_of_forall fun x _ => inv_div (Real.sinh x) x)
          rw [Metric.tendsto_nhds] at hinv ⊢; intro ε hε
          have hε' := hinv ε hε
          rw [eventually_nhdsWithin_iff] at hε'
          filter_upwards [hε'] with x hx
          by_cases hx0 : x = 0
          · subst hx0; simp [hε]
          · simpa [hx0] using hx hx0
        · refine ContinuousAt.congr (f := fun x => x / Real.sinh x)
            (continuousAt_id.div Real.continuous_sinh.continuousAt (Real.sinh_ne_zero.mpr ht0)) ?_
          filter_upwards [isOpen_ne.mem_nhds ht0] with x hx; simp [hx]
      exact ht.comp bkCartanT_continuous
    have hc : Continuous (fun g => (f₀ g).re * bkHarishChandraXi g) :=
      (Complex.continuous_re.comp f₀.continuous').mul hXi_c
    have hk : HasCompactSupport (fun g => (f₀ g).re * bkHarishChandraXi g) :=
      (f₀.compact'.comp_left Complex.zero_re).mul_right
    rw [integral_pos_iff_support_of_nonneg (fun g => mul_nonneg (by
      change 0 ≤ (∫ h, bkRadialTentRaw 0 1 h ∂bkHaar)⁻¹ * bkRadialTentRaw 0 1 g
      exact mul_nonneg (inv_nonneg.mpr (bkRadialTentRaw_integral_pos le_rfl zero_lt_one).le)
        (by unfold bkRadialTentRaw; exact le_max_left _ _))
      (bkHarishChandraXi_pos g).le) (hc.integrable_of_hasCompactSupport hk)]
    refine (isOpen_ne_fun hc continuous_const).measure_pos bkHaar ⟨1, mul_ne_zero ?_ (bkHarishChandraXi_pos 1).ne'⟩
    change (∫ h, bkRadialTentRaw 0 1 h ∂bkHaar)⁻¹ * bkRadialTentRaw 0 1 1 ≠ 0
    have hp := bkRadialTentRaw_integral_pos (le_refl 0) zero_lt_one
    refine mul_ne_zero (inv_ne_zero hp.ne') ?_
    simp [bkRadialTentRaw, bkCartanT_one]
  let lam₁ : ℝ := Real.sinh (s₁ - 1) / ((s₁ - 1) * Real.sinh 1)
  have hlam₁_gt : 1 / Real.sinh 1 < lam₁ := by
    have h1 : 1 < Real.sinh (s₁ - 1) / (s₁ - 1) := by
      have ha : 0 < s₁ - 1 := sub_pos.mpr hs₁
      have hm : StrictMonoOn (fun x => Real.sinh x - x) (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => by
          have hd : HasDerivAt (fun z => Real.sinh z - z) (Real.cosh x - 1) x := (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
          rw [hd.deriv]
          have hpos : 0 < x := by simpa using hx
          have : 1 < Real.cosh x := by
            rw [← Real.cosh_zero]; exact Real.cosh_strictMonoOn le_rfl hpos.le hpos
          linarith
      have hgt : s₁ - 1 < Real.sinh (s₁ - 1) := by simpa using hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ha.le ha
      exact (one_lt_div ha).mpr hgt
    have hsp : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    dsimp [lam₁]; rw [← div_div]; exact div_lt_div_of_pos_right h1 hsp
  let Cset : Set (BKSpec ρ) :=
    {χ | δ₀ ≤ (χ (bkConvMem ρ f₀)).re} ∩
      {χ | lam₁ * (χ (bkConvMem ρ f₀)).re ≤ (χ (bkConvMem ρ (bkBiKShift f₀ (bkCartanA 1)))).re}
  have hC_closed : IsClosed Cset :=
    (isClosed_le continuous_const (Complex.continuous_re.comp (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ f₀)).continuous)).inter
      (isClosed_le (continuous_const.mul (Complex.continuous_re.comp (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ f₀)).continuous))
        (Complex.continuous_re.comp (gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ (bkBiKShift f₀ (bkCartanA 1)))).continuous))
  suffices heq : bkSpecNondeg ρ ∩ {χ | 0 < bkSpecParam ρ χ} ∩
      (fun χ => 1 + Real.sqrt (bkSpecParam ρ χ)) ⁻¹' Set.Icc s₁ 2 = Cset by
    rw [heq]; exact hC_closed.isCompact
  ext χ; constructor
  · rintro ⟨⟨hnd, hcpos⟩, hs_lo, hs_hi⟩
    dsimp only [Set.mem_preimage] at hs_lo hs_hi
    change 0 < bkSpecParam ρ χ at hcpos
    set s := 1 + Real.sqrt (bkSpecParam ρ χ)
    have hφs : ∀ g, bkCharSpherical χ hnd g = bkSphericalCoefficient s g := (bkSpecParam_spec hnd).2.2 hcpos
    have hf₀_re : (χ (bkConvMem ρ f₀)).re = ∫ g, (f₀ g).re * (bkSphericalCoefficient s g).re ∂bkHaar := by
      rw [bkCharSpherical_eval_test hnd f₀]
      have hi : Integrable (fun g => f₀ g * bkCharSpherical χ hnd g) bkHaar :=
        (f₀.continuous'.mul (bkCharSpherical_continuous hnd)).integrable_of_hasCompactSupport f₀.compact'.mul_right
      change Complex.reCLM (∫ g, f₀ g * bkCharSpherical χ hnd g ∂bkHaar) = _
      rw [← Complex.reCLM.integral_comp_comm hi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only; rw [hφs g]; simp [Complex.reCLM_apply, Complex.mul_re, bkSphericalCoefficient_im]
    have hge_Xi : ∀ g, bkHarishChandraXi g ≤ (bkSphericalCoefficient s g).re := fun g => by
      by_cases ht0 : bkCartanT g = 0
      · unfold bkHarishChandraXi bkSphericalCoefficient
        change (if bkCartanT g = 0 then (1 : ℝ) else _) ≤ (if bkCartanT g = 0 then (1 : ℂ) else _).re
        simp [ht0]
      · unfold bkHarishChandraXi bkSphericalCoefficient
        change (if bkCartanT g = 0 then (1 : ℝ) else bkCartanT g / Real.sinh (bkCartanT g)) ≤
          (if bkCartanT g = 0 then (1 : ℂ) else
            ((Real.sinh ((s - 1) * bkCartanT g) / ((s - 1) * Real.sinh (bkCartanT g)) : ℝ) : ℂ)).re
        simp only [ht0, ↓reduceIte, Complex.ofReal_re]
        have htpos : 0 < bkCartanT g := lt_of_le_of_ne (bkCartanT_nonneg g) (Ne.symm ht0)
        have ha : 0 < s - 1 := by linarith
        have hsinh : 0 < Real.sinh (bkCartanT g) := Real.sinh_pos_iff.mpr htpos
        have hm : (s - 1) * bkCartanT g ≤ Real.sinh ((s - 1) * bkCartanT g) := by
          have hmon : MonotoneOn (fun y => Real.sinh y - y) (Set.Icc 0 ((s - 1) * bkCartanT g)) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun y _ => ?_
            have hd : HasDerivAt (fun z => Real.sinh z - z) (Real.cosh y - 1) y := (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
            rw [hd.deriv]; linarith [Real.one_le_cosh y]
          have h0 := hmon ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
          simp only [Real.sinh_zero, sub_self] at h0; linarith
        rw [div_le_div_iff₀ hsinh (mul_pos ha hsinh)]
        nlinarith
    have hge_δ₀ : δ₀ ≤ (χ (bkConvMem ρ f₀)).re := by
      rw [hf₀_re]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun g => mul_nonneg (by
        change 0 ≤ (∫ h, bkRadialTentRaw 0 1 h ∂bkHaar)⁻¹ * bkRadialTentRaw 0 1 g
        exact mul_nonneg (inv_nonneg.mpr (bkRadialTentRaw_integral_pos le_rfl zero_lt_one).le)
          (by unfold bkRadialTentRaw; exact le_max_left _ _))
        (bkHarishChandraXi_pos g).le)
        (((Complex.continuous_re.comp f₀.continuous').mul (Complex.continuous_re.comp (bkSphericalCoefficient_continuous (ne_of_gt (by linarith))))).integrable_of_hasCompactSupport
          ((f₀.compact'.comp_left Complex.zero_re).mul_right))
        (Filter.Eventually.of_forall fun g => mul_le_mul_of_nonneg_left (hge_Xi g) (by
          change 0 ≤ (∫ h, bkRadialTentRaw 0 1 h ∂bkHaar)⁻¹ * bkRadialTentRaw 0 1 g
          exact mul_nonneg (inv_nonneg.mpr (bkRadialTentRaw_integral_pos le_rfl zero_lt_one).le)
            (by unfold bkRadialTentRaw; exact le_max_left _ _)))
    have hf₀_ne : χ (bkConvMem ρ f₀) ≠ 0 := fun h0 => by linarith [show (χ (bkConvMem ρ f₀)).re = 0 by simp [h0]]
    have hsh_eq : (χ (bkConvMem ρ (bkBiKShift f₀ (bkCartanA 1)))).re =
        (bkSphericalCoefficient s (bkCartanA 1)).re * (χ (bkConvMem ρ f₀)).re := by
      have h1 := bkCharSpherical_eq_div hnd hf₀_ne (bkCartanA 1)
      have h2 := congrArg Complex.re ((div_eq_iff hf₀_ne).mp h1.symm)
      rw [hφs (bkCartanA 1)] at h2
      simpa [Complex.mul_re, bkSphericalCoefficient_im] using h2
    have hlam_le : lam₁ ≤ (bkSphericalCoefficient s (bkCartanA 1)).re := by
      unfold bkSphericalCoefficient; change lam₁ ≤ (if bkCartanT (bkCartanA 1) = 0 then (1 : ℂ) else
        ((Real.sinh ((s - 1) * bkCartanT (bkCartanA 1)) / ((s - 1) * Real.sinh (bkCartanT (bkCartanA 1))) : ℝ) : ℂ)).re
      rw [bkCartanT_bkCartanA zero_le_one]; simp only [one_ne_zero, ↓reduceIte, mul_one, Complex.ofReal_re]
      dsimp [lam₁]; rw [← div_div, ← div_div]
      exact div_le_div_of_nonneg_right
        (bkSpec_sinh_div_strictMono.monotoneOn (Set.mem_Ioi.mpr (sub_pos.mpr hs₁))
          (Set.mem_Ioi.mpr (by linarith : 0 < s - 1)) (by linarith))
        (Real.sinh_pos_iff.mpr zero_lt_one).le
    refine ⟨hge_δ₀, ?_⟩
    change lam₁ * (χ (bkConvMem ρ f₀)).re ≤ (χ (bkConvMem ρ (bkBiKShift f₀ (bkCartanA 1)))).re
    rw [hsh_eq]; exact mul_le_mul_of_nonneg_right hlam_le (hδ₀.le.trans hge_δ₀)
  · rintro ⟨hge_δ₀, hlam_ge⟩
    change δ₀ ≤ (χ (bkConvMem ρ f₀)).re at hge_δ₀
    change lam₁ * (χ (bkConvMem ρ f₀)).re ≤ (χ (bkConvMem ρ (bkBiKShift f₀ (bkCartanA 1)))).re at hlam_ge
    have hf₀_ne : χ (bkConvMem ρ f₀) ≠ 0 := fun h0 => by linarith [show (χ (bkConvMem ρ f₀)).re = 0 by simp [h0]]
    have hnd : χ ∈ bkSpecNondeg ρ := ⟨f₀, hf₀_ne⟩
    have hφ1_ge : lam₁ ≤ (bkCharSpherical χ hnd (bkCartanA 1)).re := by
      have h1 := congrArg Complex.re ((div_eq_iff hf₀_ne).mp (bkCharSpherical_eq_div hnd hf₀_ne (bkCartanA 1)).symm)
      rw [Complex.mul_re, bkCharSpherical_im_eq_zero hnd, zero_mul, sub_zero] at h1
      have hpos_re : 0 < (χ (bkConvMem ρ f₀)).re := hδ₀.trans_le hge_δ₀
      nlinarith
    obtain ⟨hc1, hle, hgt⟩ := bkSpecParam_spec hnd
    have hcpos : 0 < bkSpecParam ρ χ := by
      by_contra hle0; push Not at hle0
      have htemp := hle hle0 (bkCartanA 1)
      have hle_xi := (abs_bkTemperedSpherical_le_xi (Real.sqrt (-bkSpecParam ρ χ)) (bkCartanA 1))
      have hxi1 : bkHarishChandraXi (bkCartanA 1) = 1 / Real.sinh 1 := by
        unfold bkHarishChandraXi; dsimp only; rw [bkCartanT_bkCartanA zero_le_one]; simp
      rw [htemp, Complex.ofReal_re] at hφ1_ge
      linarith [le_abs_self (bkTemperedSpherical (Real.sqrt (-bkSpecParam ρ χ)) (bkCartanA 1))]
    have hs_le2 : 1 + Real.sqrt (bkSpecParam ρ χ) ≤ 2 := by linarith [Real.sqrt_le_one.mpr hc1]
    have hs_ge : s₁ ≤ 1 + Real.sqrt (bkSpecParam ρ χ) := by
      by_contra hlt; push Not at hlt
      have ha1 : Real.sqrt (bkSpecParam ρ χ) < s₁ - 1 := by linarith
      have hstrict := bkSpec_sinh_div_strictMono (Real.sqrt_pos.mpr hcpos) (sub_pos.mpr hs₁) ha1
      have hval : (bkCharSpherical χ hnd (bkCartanA 1)).re =
          Real.sinh (Real.sqrt (bkSpecParam ρ χ)) / (Real.sqrt (bkSpecParam ρ χ) * Real.sinh 1) := by
        rw [hgt hcpos (bkCartanA 1)]; unfold bkSphericalCoefficient
        change (if bkCartanT (bkCartanA 1) = 0 then (1 : ℂ) else
          ((Real.sinh ((1 + Real.sqrt (bkSpecParam ρ χ) - 1) * bkCartanT (bkCartanA 1)) /
            ((1 + Real.sqrt (bkSpecParam ρ χ) - 1) * Real.sinh (bkCartanT (bkCartanA 1))) : ℝ) : ℂ)).re = _
        rw [bkCartanT_bkCartanA zero_le_one]
        simp only [one_ne_zero, ↓reduceIte, mul_one, add_sub_cancel_left, Complex.ofReal_re]
      rw [hval] at hφ1_ge
      have hsp : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
      dsimp [lam₁] at hφ1_ge; rw [← div_div, ← div_div] at hφ1_ge
      linarith [(div_lt_div_of_pos_right hstrict hsp)]
    exact ⟨⟨hnd, hcpos⟩, hs_ge, hs_le2⟩

private theorem pvm_diagMeasure_proj_smul {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (π : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : H)
    {U : Set K} (hU : MeasurableSet U) (hpos : 0 < (π.representationDiagMeasure u).real U) :
    let P := TauCeti.ProjValMeasure.ofRepresentation π
    let c : ℝ := (Real.sqrt ((π.representationDiagMeasure u).real U))⁻¹
    π.representationDiagMeasure ((c : ℂ) • P.proj U hU u) =
      ENNReal.ofReal ((π.representationDiagMeasure u).real U)⁻¹ • (π.representationDiagMeasure u).restrict U := by
  intro P c
  let μu := π.representationDiagMeasure u
  have : IsFiniteMeasure μu := StarAlgHom.isFiniteMeasure_representationDiagMeasure π u
  have : (μu.restrict U).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top μu U)
  have : (ENNReal.ofReal (μu.real U)⁻¹ • μu.restrict U).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  refine ((StarAlgHom.eq_representationDiagMeasure_iff π ((c : ℂ) • P.proj U hU u) _).2 fun h => ?_).symm
  have hmul_op : P.proj U hU * π h * P.proj U hU =
      P.integral (TauCeti.BoundedBorelFunction.indicator U hU 1 *
        TauCeti.BoundedBorelFunction.ofContinuousMap h) := by
    rw [TauCeti.ProjValMeasure.ofRepresentation_proj,
      TauCeti.ProjValMeasure.integral_ofRepresentation,
      ← StarAlgHom.representationBorelOperator_ofContinuousMap π h, ← map_mul, ← map_mul]
    congr 1; ext χ; by_cases hχ : χ ∈ U <;> simp [hχ]
  have hinner : ⟪(c : ℂ) • P.proj U hU u, π h ((c : ℂ) • P.proj U hU u)⟫_ℂ =
      (μu.real U : ℂ)⁻¹ * ∫ χ in U, h χ ∂μu := by
    have hc2 : (c : ℂ) * (c : ℂ) = (μu.real U : ℂ)⁻¹ := by
      dsimp [c]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, Complex.ofReal_inv]
    have hself : IsSelfAdjoint (P.proj U hU) := (P.isStarProjection_proj U hU).isSelfAdjoint
    calc ⟪(c : ℂ) • P.proj U hU u, π h ((c : ℂ) • P.proj U hU u)⟫_ℂ
        = (c : ℂ) * (c : ℂ) * ⟪P.proj U hU u, π h (P.proj U hU u)⟫_ℂ := by
          simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
      _ = (μu.real U : ℂ)⁻¹ * ⟪u, (P.proj U hU * π h * P.proj U hU) u⟫_ℂ := by
          rw [hc2]; congr 1
          rw [← ContinuousLinearMap.adjoint_inner_right]
          change ⟪u, (star (P.proj U hU)) (π h (P.proj U hU u))⟫_ℂ = _
          rw [hself.star_eq]; rfl
      _ = (μu.real U : ℂ)⁻¹ * ∫ χ, (TauCeti.BoundedBorelFunction.indicator U hU 1 *
            TauCeti.BoundedBorelFunction.ofContinuousMap h) χ ∂μu := by
          rw [hmul_op, ← P.integral_diag_eq_inner_integral _ u, TauCeti.ProjValMeasure.ofRepresentation_diag]
      _ = (μu.real U : ℂ)⁻¹ * ∫ χ in U, h χ ∂μu := by
          congr 1; conv_rhs => rw [← integral_indicator hU]
          refine integral_congr_ae (Filter.Eventually.of_forall fun χ => ?_)
          by_cases hχ : χ ∈ U <;> simp [hχ]
  rw [hinner, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), Complex.real_smul]
  push_cast; rfl

private theorem bkSpec_weaklyContains_of_support (ρ : BKUnitaryAction V) (u : bkKFixedSubspace ρ)
    {χ₀ : BKSpec ρ} (hnd₀ : χ₀ ∈ bkSpecNondeg ρ) (hcpos₀ : 0 < bkSpecParam ρ χ₀)
    (hsupp : ∀ U : Set (BKSpec ρ), IsOpen U → χ₀ ∈ U → bkSpecMeas ρ u U ≠ 0) :
    bkWeaklyContainsSpherical ρ (1 + Real.sqrt (bkSpecParam ρ χ₀)) := by
  let μu := bkSpecMeas ρ u
  have : IsFiniteMeasure μu := StarAlgHom.isFiniteMeasure_representationDiagMeasure (bkSpecRep ρ) u
  let sStar := 1 + Real.sqrt (bkSpecParam ρ χ₀)
  let f₀ := Classical.choose hnd₀
  have hf₀ : χ₀ (bkConvMem ρ f₀) ≠ 0 := Classical.choose_spec hnd₀
  set d₀ := ‖χ₀ (bkConvMem ρ f₀)‖
  have hd₀ : 0 < d₀ := norm_pos_iff.mpr hf₀
  intro K_G hK_G ε hε
  -- Cover `K_G` by finitely many balls where `‖T_{(f₀)_g} - T_{(f₀)_{g_i}}‖ < ε * d₀ / 8`
  have hopen_cov : ∀ g : BKSpinGroup, ∃ W : Set BKSpinGroup, IsOpen W ∧ g ∈ W ∧
      ∀ x ∈ W, ‖bkConvOp ρ (bkBiKShift f₀ x) - bkConvOp ρ (bkBiKShift f₀ g)‖ < ε * d₀ / 8 := fun g => by
    have hcont : Tendsto (fun x => bkConvOp ρ (bkBiKShift f₀ x)) (𝓝 g) (𝓝 (bkConvOp ρ (bkBiKShift f₀ g))) :=
      (bkConvOp_bkBiKShift_continuous ρ f₀).continuousAt
    rw [@Metric.tendsto_nhds (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) _ _ _ _] at hcont
    obtain ⟨W, hWsub, hWopen, hWmem⟩ := mem_nhds_iff.mp (hcont (ε * d₀ / 8) (by positivity))
    exact ⟨W, hWopen, hWmem, fun x hx => by
      rw [← @dist_eq_norm (bkKFixedSubspace ρ →L[ℂ] bkKFixedSubspace ρ) _]; exact hWsub hx⟩
  choose W hWopen hWmem hWbd using hopen_cov
  obtain ⟨t, ht_cov⟩ := hK_G.elim_finite_subcover W hWopen (fun g _ => Set.mem_iUnion.mpr ⟨g, hWmem g⟩)
  -- Intersect open neighborhoods of `χ₀` controlling `χ(T_{f₀})` and `χ(T_{(f₀)_{g_i}})` for `g_i ∈ t`
  let U₀ : Set (BKSpec ρ) :=
    {χ | ‖χ (bkConvMem ρ f₀) - χ₀ (bkConvMem ρ f₀)‖ < min (d₀ / 2) (ε * d₀ / 8)}
  let U₁ : Set (BKSpec ρ) :=
    ⋂ g ∈ t, {χ | ‖χ (bkConvMem ρ (bkBiKShift f₀ g)) - χ₀ (bkConvMem ρ (bkBiKShift f₀ g))‖ < ε * d₀ / 8}
  let U : Set (BKSpec ρ) := U₀ ∩ U₁
  have hUopen : IsOpen U :=
    (isOpen_lt ((gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ f₀)).continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_biInter_finset fun g _ => isOpen_lt
        ((gelfandStarTransform (bkConvAlg ρ) (bkConvMem ρ (bkBiKShift f₀ g))).continuous.sub continuous_const).norm continuous_const)
  have hχ₀U : χ₀ ∈ U := ⟨by simp [U₀]; exact ⟨hd₀, by positivity⟩, by simp [U₁]; intro _ _; positivity⟩
  have hUclose : ∀ χ ∈ U, ∀ g ∈ K_G, ‖bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ‖ < ε := by
    intro χ ⟨hχ0, hχ1⟩ g hgK
    have hχ_f₀_ge : d₀ / 2 < ‖χ (bkConvMem ρ f₀)‖ := by
      have hlt : ‖χ (bkConvMem ρ f₀) - χ₀ (bkConvMem ρ f₀)‖ < d₀ / 2 := lt_of_lt_of_le hχ0 (min_le_left _ _)
      linarith [norm_sub_norm_le (χ₀ (bkConvMem ρ f₀)) (χ (bkConvMem ρ f₀)), norm_sub_rev (χ (bkConvMem ρ f₀)) (χ₀ (bkConvMem ρ f₀))]
    have hχ_ne : χ (bkConvMem ρ f₀) ≠ 0 := norm_pos_iff.mp (by linarith)
    have hχ_nd : χ ∈ bkSpecNondeg ρ := ⟨f₀, hχ_ne⟩
    obtain ⟨gᵢ, hgᵢt, hggᵢ⟩ := Set.mem_iUnion₂.mp (ht_cov hgK)
    have hφ0 : bkSphericalCoefficient sStar g = bkCharSpherical χ₀ hnd₀ g := ((bkSpecParam_spec hnd₀).2.2 hcpos₀ g).symm
    rw [hφ0, bkCharSphericalExt]; simp only [hχ_nd, ↓reduceDIte]
    rw [bkCharSpherical_eq_div hnd₀ hf₀ g, bkCharSpherical_eq_div hχ_nd hχ_ne g]
    set a := χ₀ (bkConvMem ρ (bkBiKShift f₀ g)); set b := χ₀ (bkConvMem ρ f₀)
    set a' := χ (bkConvMem ρ (bkBiKShift f₀ g)); set b' := χ (bkConvMem ρ f₀)
    have h_ab_norm : ‖a / b‖ ≤ 1 := by
      rw [← bkCharSpherical_eq_div hnd₀ hf₀ g]; exact bkCharSpherical_norm_le_one hnd₀ g
    have hdiff_id : a / b - a' / b' = ((a - a') + (a / b) * (b' - b)) / b' := by
      field_simp [hf₀, hχ_ne]; ring
    have haa' : ‖a - a'‖ < 3 * (ε * d₀ / 8) := by
      have h1 : ‖a - χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ))‖ < ε * d₀ / 8 := by
        have := bkSpec_norm_apply_le χ₀ (bkConvMem ρ (bkBiKShift f₀ g) - bkConvMem ρ (bkBiKShift f₀ gᵢ))
        rw [map_sub] at this; exact this.trans_lt (hWbd gᵢ g hggᵢ)
      have h2 : ‖χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - χ (bkConvMem ρ (bkBiKShift f₀ gᵢ))‖ < ε * d₀ / 8 := by
        rw [norm_sub_rev]; exact Set.mem_iInter₂.mp hχ1 gᵢ hgᵢt
      have h3 : ‖χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - a'‖ < ε * d₀ / 8 := by
        rw [norm_sub_rev]
        have := bkSpec_norm_apply_le χ (bkConvMem ρ (bkBiKShift f₀ g) - bkConvMem ρ (bkBiKShift f₀ gᵢ))
        rw [map_sub] at this; exact this.trans_lt (hWbd gᵢ g hggᵢ)
      have htri : ‖a - a'‖ ≤ ‖a - χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ))‖ +
          ‖χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - χ (bkConvMem ρ (bkBiKShift f₀ gᵢ))‖ +
          ‖χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - a'‖ := by
        have hsplit : a - a' = (a - χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ))) +
            ((χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - χ (bkConvMem ρ (bkBiKShift f₀ gᵢ))) +
              (χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - a')) := by ring
        rw [hsplit]
        linarith [norm_add_le (a - χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)))
            ((χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - χ (bkConvMem ρ (bkBiKShift f₀ gᵢ))) +
              (χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - a')),
          norm_add_le (χ₀ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)))
            (χ (bkConvMem ρ (bkBiKShift f₀ gᵢ)) - a')]
      linarith
    have hbb' : ‖b' - b‖ < ε * d₀ / 8 := lt_of_lt_of_le hχ0 (min_le_right _ _)
    rw [hdiff_id, norm_div]
    have hnum : ‖(a - a') + (a / b) * (b' - b)‖ < ε * d₀ / 2 := by
      have hmul : ‖(a / b) * (b' - b)‖ ≤ ‖b' - b‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) h_ab_norm
      linarith [norm_add_le (a - a') ((a / b) * (b' - b))]
    rw [div_lt_iff₀ (by linarith)]
    calc ‖(a - a') + (a / b) * (b' - b)‖ < ε * (d₀ / 2) := by linarith
      _ < ε * ‖b'‖ := mul_lt_mul_of_pos_left hχ_f₀_ge hε
  -- Localize `u` to `U` using the PVM `ofRepresentation (bkSpecRep ρ)`
  have hμU_pos : 0 < μu.real U := by
    rw [Measure.real_def]; exact ENNReal.toReal_pos (hsupp U hUopen hχ₀U) (measure_ne_top μu U)
  let P := TauCeti.ProjValMeasure.ofRepresentation (bkSpecRep ρ)
  let c : ℝ := (Real.sqrt (μu.real U))⁻¹
  let wK : bkKFixedSubspace ρ := (c : ℂ) • P.proj U hUopen.measurableSet u
  have hμw : bkSpecMeas ρ wK = ENNReal.ofReal (μu.real U)⁻¹ • μu.restrict U :=
    pvm_diagMeasure_proj_smul (bkSpecRep ρ) u hUopen.measurableSet hμU_pos
  refine ⟨1, fun _ => wK.1, fun g hg => ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [bkSpec_coeff_eq_integral ρ wK g, hμw, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hμU_pos.le), Complex.real_smul]
  have hconst : bkSphericalCoefficient sStar g =
      ((μu.real U)⁻¹ : ℂ) * ∫ _ in U, bkSphericalCoefficient sStar g ∂μu := by
    rw [setIntegral_const, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμU_pos.ne'), one_mul]
  rw [hconst, Complex.ofReal_inv, ← mul_sub, ← integral_sub (integrableOn_const (hs := measure_ne_top μu U))
    ((bkCharSphericalExt_measurable ρ g).aestronglyMeasurable |> fun hm =>
      Integrable.of_bound hm 1 (Filter.Eventually.of_forall fun χ => by
        unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_norm_le_one h g; simp) |>.integrableOn),
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμU_pos.le]
  -- Strict bound on compactly-supported average via `hUclose`
  have hlt : ‖∫ χ in U, (bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ) ∂μu‖ < μu.real U * ε := by
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hlt_int : (∫ χ in U, ‖bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ‖ ∂μu) <
        ∫ _ in U, ε ∂μu := by
      have hf_int : IntegrableOn (fun χ => ‖bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ‖) U μu :=
        ((integrableOn_const (hs := measure_ne_top μu U)).sub
          (Integrable.of_bound (bkCharSphericalExt_measurable ρ g).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun χ => by
              unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_norm_le_one h g; simp) |>.integrableOn)).norm
      have hε_int : IntegrableOn (fun _ => ε) U μu := integrableOn_const (hs := measure_ne_top μu U)
      have hsub_pos : 0 < ∫ χ in U, (ε - ‖bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ‖) ∂μu := by
        rw [integral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_iff' hUopen.measurableSet).mpr (Filter.Eventually.of_forall fun χ hχ =>
            sub_nonneg.mpr (hUclose χ hχ g hg).le))
          (hε_int.sub hf_int)]
        have hsubU : U ⊆ Function.support (fun χ => ε - ‖bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ‖) :=
          fun χ hχ => (sub_pos.mpr (hUclose χ hχ g hg)).ne'
        refine lt_of_lt_of_le (pos_iff_ne_zero.mpr (hsupp U hUopen hχ₀U)) ?_
        rw [Measure.restrict_apply' hUopen.measurableSet]
        exact measure_mono (Set.subset_inter hsubU Set.Subset.rfl)
      rwa [integral_sub hε_int hf_int, sub_pos] at hsub_pos
    simpa [setIntegral_const, smul_eq_mul] using hlt_int
  calc (μu.real U)⁻¹ * ‖∫ χ in U, (bkSphericalCoefficient sStar g - bkCharSphericalExt ρ g χ) ∂μu‖
      < (μu.real U)⁻¹ * (μu.real U * ε) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hμU_pos)
    _ = ε := by field_simp [hμU_pos.ne']

/-- **Bochner–Godement spherical spectral representation with exclusion**: every `u ∈ V^K` admits
a `BKSphericalSpectralRep ρ u`, and if no spherical `s ∈ [s₀, 2]` is weakly contained in `ρ`,
the complementary-series spectral measure puts zero mass on `(s₀, 2]`. -/
theorem bk_spherical_spectral_rep_exists (ρ : BKUnitaryAction V) (u : V)
    (hu : u ∈ bkKFixedSubspace ρ) (s₀ : ℝ) (hs₀ : 1 < s₀)
    (hexcl : ∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬ bkWeaklyContainsSpherical ρ s) :
    ∃ rep : BKSphericalSpectralRep ρ u, rep.ν_comp (Set.Ioc s₀ 2) = 0 := by
  let uK : bkKFixedSubspace ρ := ⟨u, hu⟩
  let μu := bkSpecMeas ρ uK
  have : IsFiniteMeasure μu := StarAlgHom.isFiniteMeasure_representationDiagMeasure (bkSpecRep ρ) uK
  let c := bkSpecParam ρ
  have hc_meas : Measurable c := bkSpecParam_measurable ρ
  let X_temp := bkSpecNondeg ρ ∩ {χ | c χ ≤ 0}
  let X_comp := bkSpecNondeg ρ ∩ {χ | 0 < c χ}
  have hXt_meas : MeasurableSet X_temp := (bkSpecNondeg_isOpen ρ).measurableSet.inter (hc_meas measurableSet_Iic)
  have hXc_meas : MeasurableSet X_comp := (bkSpecNondeg_isOpen ρ).measurableSet.inter (hc_meas measurableSet_Ioi)
  let rMap (χ : BKSpec ρ) := Real.sqrt (-c χ)
  let sMap (χ : BKSpec ρ) := 1 + Real.sqrt (c χ)
  have hr_meas : Measurable rMap := Real.continuous_sqrt.measurable.comp hc_meas.neg
  have hs_meas : Measurable sMap := measurable_const.add (Real.continuous_sqrt.measurable.comp hc_meas)
  let ν_temp := Measure.map rMap (μu.restrict X_temp)
  let ν_comp := Measure.map sMap (μu.restrict X_comp)
  have : IsFiniteMeasure ν_temp := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν_comp := Measure.isFiniteMeasure_map _ _
  have hdisj : Disjoint X_temp X_comp :=
    Set.disjoint_left.mpr fun χ h1 h2 => not_lt.mpr (show c χ ≤ 0 from h1.2) (show 0 < c χ from h2.2)
  have hunion : X_temp ∪ X_comp = bkSpecNondeg ρ := by
    ext χ; simp only [X_temp, X_comp, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun h => by rcases le_or_gt (c χ) 0 with hc | hc; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩⟩
  have hcomp_supp : ν_comp (Set.Ioc (1 : ℝ) 2)ᶜ = 0 := by
    rw [Measure.map_apply hs_meas measurableSet_Ioc.compl, Measure.restrict_apply (hs_meas measurableSet_Ioc.compl)]
    refine measure_mono_null (fun χ ⟨hs_not, hnd, hcpos⟩ => ?_) measure_empty
    exact (hs_not ⟨by dsimp [sMap]; linarith [Real.sqrt_pos.mpr hcpos],
      by dsimp [sMap]; linarith [Real.sqrt_le_one.mpr (bkSpecParam_spec hnd).1]⟩).elim
  have htot : ν_temp.real Set.univ + ν_comp.real Set.univ = ‖u‖ ^ 2 := by
    have h1 : ν_temp Set.univ = μu X_temp := by rw [Measure.map_apply hr_meas .univ, Set.preimage_univ, Measure.restrict_apply_univ]
    have h2 : ν_comp Set.univ = μu X_comp := by rw [Measure.map_apply hs_meas .univ, Set.preimage_univ, Measure.restrict_apply_univ]
    have hall : μu (bkSpecNondeg ρ) = μu Set.univ := by
      have := measure_add_measure_compl (μ := μu) (bkSpecNondeg_isOpen ρ).measurableSet
      rw [bkSpecMeas_compl_nondeg_eq_zero ρ uK, add_zero] at this; exact this
    rw [Measure.real_def, Measure.real_def, h1, h2, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union hdisj hXc_meas, hunion, hall, ← Measure.real_def]
    exact StarAlgHom.representationDiagMeasure_real_univ (bkSpecRep ρ) uK
  have hcoeff : ∀ g : BKSpinGroup, ⟪ρ.operator g u, u⟫_ℂ =
      (∫ r, (bkTemperedSpherical r g : ℂ) ∂ν_temp) + (∫ s, bkSphericalCoefficient s g ∂ν_comp) := fun g => by
    have hmeas_temp : Measurable (fun r : ℝ => (bkTemperedSpherical r g : ℂ)) := by
      refine Complex.continuous_ofReal.measurable.comp ?_
      by_cases ht0 : bkCartanT g = 0
      · have : (fun r : ℝ => bkTemperedSpherical r g) = fun _ => 1 := funext fun r => by
          unfold bkTemperedSpherical; simp [ht0]
        rw [this]; exact measurable_const
      · have : (fun r : ℝ => bkTemperedSpherical r g) = fun r =>
            if r = 0 then bkCartanT g / Real.sinh (bkCartanT g)
            else Real.sin (r * bkCartanT g) / (r * Real.sinh (bkCartanT g)) := funext fun r => by
          unfold bkTemperedSpherical; dsimp only; simp [ht0]
        rw [this]
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
    have h1 : (∫ r, (bkTemperedSpherical r g : ℂ) ∂ν_temp) = ∫ χ in X_temp, bkCharSphericalExt ρ g χ ∂μu := by
      dsimp only [ν_temp]
      rw [integral_map hr_meas.aemeasurable hmeas_temp.aestronglyMeasurable]
      refine setIntegral_congr_fun hXt_meas fun χ hχ => ?_
      simp [bkCharSphericalExt, hχ.1, (bkSpecParam_spec hχ.1).2.1 hχ.2, rMap, c]
    have h2 : (∫ s, bkSphericalCoefficient s g ∂ν_comp) = ∫ χ in X_comp, bkCharSphericalExt ρ g χ ∂μu := by
      dsimp only [ν_comp]
      rw [integral_map hs_meas.aemeasurable (by
        unfold bkSphericalCoefficient; dsimp only; split_ifs
        · exact aestronglyMeasurable_const
        · exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).aestronglyMeasurable)]
      refine setIntegral_congr_fun hXc_meas fun χ hχ => ?_
      simp [bkCharSphericalExt, hχ.1, (bkSpecParam_spec hχ.1).2.2 hχ.2, sMap, c]
    have hint_g : Integrable (bkCharSphericalExt ρ g) μu :=
      Integrable.of_bound (bkCharSphericalExt_measurable ρ g).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun χ => by unfold bkCharSphericalExt; split_ifs with h; exact bkCharSpherical_norm_le_one h g; simp)
    rw [h1, h2, ← setIntegral_union hdisj hXc_meas hint_g.integrableOn hint_g.integrableOn, hunion,
      setIntegral_eq_integral_of_ae_compl_eq_zero, ← bkSpec_coeff_eq_integral ρ uK g]
    filter_upwards [ae_iff.mpr (bkSpecMeas_compl_nondeg_eq_zero ρ uK)] with χ hχ hnot
    exact (hnot hχ).elim
  refine ⟨⟨ν_temp, ν_comp, inferInstance, inferInstance, hcomp_supp, htot, hcoeff⟩, ?_⟩
  by_contra hpos
  have hXc_bad : μu (X_comp ∩ sMap ⁻¹' Set.Ioc s₀ 2) ≠ 0 := by
    rwa [Measure.map_apply hs_meas measurableSet_Ioc, Measure.restrict_apply (hs_meas measurableSet_Ioc), Set.inter_comm] at hpos
  have hunion_bad : X_comp ∩ sMap ⁻¹' Set.Ioc s₀ 2 =
      ⋃ n : ℕ, X_comp ∩ sMap ⁻¹' Set.Icc (s₀ + 1 / ((n : ℝ) + 1)) 2 := by
    ext χ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_iUnion, Set.mem_Icc]
    exact ⟨fun ⟨h1, hlt, hle⟩ => let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); ⟨n, h1, by linarith, hle⟩,
      fun ⟨n, h1, hge, hle⟩ => ⟨h1, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], hle⟩⟩
  rw [hunion_bad] at hXc_bad
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, μu (X_comp ∩ sMap ⁻¹' Set.Icc (s₀ + 1 / ((n : ℝ) + 1)) 2) ≠ 0 := by
    by_contra hall; push Not at hall; exact hXc_bad (measure_iUnion_null hall)
  let B := X_comp ∩ sMap ⁻¹' Set.Icc (s₀ + 1 / ((n : ℝ) + 1)) 2
  have hB_comp : IsCompact B := bkSpec_band_isCompact ρ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  obtain ⟨χ₀, hχ₀B, hχ₀supp⟩ : ∃ χ₀ ∈ B, ∀ U : Set (BKSpec ρ), IsOpen U → χ₀ ∈ U → μu U ≠ 0 := by
    by_contra hall; push Not at hall
    choose U hUopen hUmem hU0 using hall
    let U' (χ : BKSpec ρ) : Set (BKSpec ρ) := if h : χ ∈ B then U χ h else ∅
    have hU'open (χ : BKSpec ρ) : IsOpen (U' χ) := by
      by_cases h : χ ∈ B <;> simp [U', h, hUopen]
    obtain ⟨t, ht_cov⟩ := hB_comp.elim_finite_subcover U' hU'open fun χ hχ =>
      Set.mem_iUnion.mpr ⟨χ, by simpa [U', hχ] using hUmem χ hχ⟩
    exact hn_pos (measure_mono_null ht_cov ((measure_biUnion_null_iff t.countable_toSet).mpr fun χ _ => by
      by_cases h : χ ∈ B <;> simp [U', h, hU0]))
  exact hexcl (sMap χ₀) (by linarith [hχ₀B.2.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hχ₀B.2.2
    (bkSpec_weaklyContains_of_support ρ uK hχ₀B.1.1 hχ₀B.1.2 hχ₀supp)

/-- **Uniform diagonal `V^K` mixing bound** under spherical weak-containment exclusion on `[s₀, 2]`. -/
theorem bk_kfixed_diag_mixing_bound (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬ bkWeaklyContainsSpherical ρ s) →
      ∀ u ∈ bkKFixedSubspace ρ, ∀ g : BKSpinGroup,
        ‖⟪ρ.operator g u, u⟫_ℂ‖ ≤ C * ‖u‖ ^ 2 * bkMixingDecay (s₀ + slack) g := by
  obtain ⟨C, hC, hdec⟩ := bk_spherical_spectral_decay s₀ (s₀ + slack) hs (by linarith) hθ
  refine ⟨C, hC, fun ρ hexcl u hu g => ?_⟩
  obtain ⟨rep, hrep⟩ := bk_spherical_spectral_rep_exists ρ u hu s₀ hs hexcl
  exact hdec ρ u rep hrep g

/-- **Uniform off-diagonal `V^K` mixing bound** via polarization of the Bochner–Godement spectral decay. -/
theorem bk_kfixed_mixing_bound (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬ bkWeaklyContainsSpherical ρ s) →
      ∀ {u w : V}, u ∈ bkKFixedSubspace ρ → w ∈ bkKFixedSubspace ρ → ∀ g : BKSpinGroup,
        ‖⟪ρ.operator g u, w⟫_ℂ‖ ≤ C * ‖u‖ * ‖w‖ * bkMixingDecay (s₀ + slack) g := by
  obtain ⟨C₀, hC₀, hdiag⟩ := bk_kfixed_diag_mixing_bound.{u} s₀ slack hs hslack hθ
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro V _ _ _ ρ hexcl u w hu hw g
  exact bk_spherical_polarized_decay ρ C₀ (s₀ + slack) hC₀.le (hdiag ρ hexcl) hu hw g

end SpectralRepAndDecay

end Kontorovich.ApollonianLocalGlobal
