module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
public import Kontorovich.ApollonianLocalGlobal.SpinUnitBump
public import Kontorovich.ApollonianLocalGlobal.SpinTube
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Compactly supported convolution produces smooth vectors in matrix coordinates. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped ContDiff Matrix Pointwise Topology

local instance (priority := low) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] : NormedSpace ℝ W :=
  NormedSpace.restrictScalars ℝ ℂ W

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _

private theorem bk_smooth_parametric_compact {Y E W V : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν : Measure Y} {K : Set Y} (hK : IsCompact K) (hm : MeasurableSet K) (hν : ν K ≠ ⊤)
    (p : Y → W) (hp : Continuous p) (φ : E → W → V)
    (hφ : ContDiff ℝ ∞ φ.uncurry) :
    ContDiff ℝ ∞ (fun x => ∫ y in K, φ x (p y) ∂ν) := by
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let : IsFiniteMeasure (ν.restrict K) := isFiniteMeasure_restrict.mpr hν
  let μ := Measure.map p (ν.restrict K)
  let L := p '' K
  have hL : IsCompact L := hK.image hp
  have hp' : Measurable p := hp.measurable
  have hae : ∀ᵐ w ∂μ, w ∈ L := by
    refine (ae_map_iff hp'.aemeasurable hL.measurableSet).2 ?_
    filter_upwards [ae_restrict_mem hm] with y hy
    exact mem_image_of_mem p hy
  have hr : μ.restrict L = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hf : ContDiff ℝ ∞ (fun x => ∫ w in L, φ x w ∂μ) :=
    hφ.parametric_integral hL Subset.rfl (measure_ne_top μ L)
  have he (x : E) : (∫ w in L, φ x w ∂μ) = ∫ y in K, φ x (p y) ∂ν := by
    rw [hr]
    have hcont : Continuous (φ x) :=
      hφ.continuous.comp (continuous_const.prodMk continuous_id)
    have hmeas : AEStronglyMeasurable (φ x) (μ.restrict L) :=
      hcont.continuousOn.aestronglyMeasurable_of_isCompact hL hL.measurableSet
    rw [hr] at hmeas
    exact integral_map hp'.aemeasurable hmeas
  simpa only [he] using hf

private def bkSmoothAdj (X : SpinEntries) : SpinEntries :=
  fun i j => Matrix.adjugate X i j

private theorem bk_smooth_adj : ContDiff ℝ ∞ bkSmoothAdj := by
  have he : bkSmoothAdj = (fun X : SpinEntries => fun i j =>
      (!![X 1 1, -X 0 1; -X 1 0, X 0 0] : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    funext X
    exact Matrix.adjugate_fin_two X
  rw [he]
  rw [contDiff_pi]
  intro i
  rw [contDiff_pi]
  intro j
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ∞ (fun X : SpinEntries => X 1 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun X : SpinEntries => -X 0 1)
    fun_prop
  · change ContDiff ℝ ∞ (fun X : SpinEntries => -X 1 0)
    fun_prop
  · change ContDiff ℝ ∞ (fun X : SpinEntries => X 0 0)
    fun_prop

private theorem bk_smooth_garding_integral {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (φ : SpinEntries → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : V) :
    bkSmoothVector ρ (∫ y, φ (bkSpinEntries y) • ρ.operator y v ∂bkCHHHaar) := by
  intro g
  let U := Metric.ball (bkSpinEntries g) 1
  let B := bkSpinEntries ⁻¹' Metric.closedBall (bkSpinEntries g) 1
  let S := bkSpinEntries ⁻¹' tsupport φ
  have hB : IsCompact B := spinEntries_closed.isProperMap.isCompact_preimage (isCompact_closedBall _ _)
  have hS : IsCompact S := spinEntries_closed.isProperMap.isCompact_preimage hc
  let T := B * S
  have hT : IsCompact T := hB.mul hS
  let p (y : BKSpinGroup) : SpinEntries × V := (bkSpinEntries y, ρ.operator y v)
  have hp : Continuous p := spinEntries_closed.continuous.prodMk (ρ.strong_continuous v)
  let Ψ (X : SpinEntries) (a : SpinEntries × V) : V :=
    φ (spinEntryProduct (bkSmoothAdj X) a.1) • a.2
  have hΨ : ContDiff ℝ ∞ Ψ.uncurry := by
    change ContDiff ℝ ∞ (fun a : SpinEntries × (SpinEntries × V) =>
      φ (spinEntryProduct (bkSmoothAdj a.1) a.2.1) • a.2.2)
    exact (hφ.comp (spinEntryProduct_smooth.comp
      ((bk_smooth_adj.comp contDiff_fst).prodMk contDiff_snd.fst))).smul contDiff_snd.snd
  let F (X : SpinEntries) : V := ∫ y in T, Ψ X (p y) ∂bkCHHHaar
  have hF : ContDiff ℝ ∞ F :=
    bk_smooth_parametric_compact hT hT.measurableSet hT.measure_ne_top p hp Ψ hΨ
  refine ⟨U, F, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num), hF.contDiffOn, ?_⟩
  intro h hh
  have hhB : h ∈ B := Metric.ball_subset_closedBall hh
  have hadj : bkSmoothAdj (bkSpinEntries h) = bkSpinEntries h⁻¹ :=
    (Matrix.SpecialLinearGroup.coe_inv h).symm
  have hprod (y : BKSpinGroup) :
      spinEntryProduct (bkSmoothAdj (bkSpinEntries h)) (bkSpinEntries y) = bkSpinEntries (h⁻¹*y) := by
    rw [hadj]
    rfl
  change (∫ y in T, Ψ (bkSpinEntries h) (p y) ∂bkCHHHaar) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · erw [← (ρ.operator h).toLinearIsometry.integral_comp_comm]
    conv_rhs => rw [← integral_mul_left_eq_self _ h⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Ψ, p]
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [hprod, map_smul, ← ρ.map_mul, mul_inv_cancel_left])
  · intro y hy
    dsimp only [Ψ, p]
    rw [hprod]
    have hz : φ (bkSpinEntries (h⁻¹ * y)) = 0 := by
      by_contra hn
      apply hy
      simpa only [mul_inv_cancel_left] using
        (Set.mul_mem_mul hhB (show h⁻¹ * y ∈ S from subset_tsupport _ hn))
    rw [hz, zero_smul]

private theorem bk_smooth_kavg_contDiff (φ : SpinEntries → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ContDiff ℝ ∞ (fun X : SpinEntries =>
      ∫ k : bkRayleighCompactSubgroup,
        (bkSU2Char n k : ℂ) * (φ (spinEntryProduct (bkSpinEntries k.val⁻¹) X) : ℂ) ∂bkCHHKHaar) := by
  let p (k : bkRayleighCompactSubgroup) : SpinEntries × ℂ :=
    (bkSpinEntries k.val⁻¹, (bkSU2Char n k : ℂ))
  have hp : Continuous p :=
    ((spinEntries_closed.continuous.comp continuous_inv).comp continuous_subtype_val).prodMk
      (bkCHHSU2Char_continuous n)
  let Ψ (X : SpinEntries) (a : SpinEntries × ℂ) : ℂ := a.2 * (φ (spinEntryProduct a.1 X) : ℂ)
  have hΨ : ContDiff ℝ ∞ Ψ.uncurry := by
    change ContDiff ℝ ∞ (fun a : SpinEntries × (SpinEntries × ℂ) =>
      a.2.2 * (φ (spinEntryProduct a.2.1 a.1) : ℂ))
    exact contDiff_snd.snd.mul
      (Complex.ofRealCLM.contDiff.comp (hφ.comp (spinEntryProduct_smooth.comp (contDiff_snd.fst.prodMk contDiff_fst))))
  simpa only [Measure.restrict_univ, p, Ψ] using
    (bk_smooth_parametric_compact isCompact_univ MeasurableSet.univ
      (measure_ne_top bkCHHKHaar Set.univ) p hp Ψ hΨ)

private theorem bk_smooth_kavg_support (φ : SpinEntries → ℝ) (hc : HasCompactSupport φ) (n : ℕ) :
    HasCompactSupport (fun X : SpinEntries =>
      ∫ k : bkRayleighCompactSubgroup,
        (bkSU2Char n k : ℂ) * (φ (spinEntryProduct (bkSpinEntries k.val⁻¹) X) : ℂ) ∂bkCHHKHaar) := by
  let B : Set SpinEntries := Set.range (fun k : bkRayleighCompactSubgroup => bkSpinEntries k.val)
  have hB : IsCompact B := isCompact_range (spinEntries_closed.continuous.comp continuous_subtype_val)
  let T := (fun z : SpinEntries × SpinEntries => spinEntryProduct z.1 z.2) '' (B ×ˢ tsupport φ)
  have hT : IsCompact T := (hB.prod hc).image spinEntryProduct_smooth.continuous
  refine HasCompactSupport.of_support_subset_isCompact hT ?_
  intro X hX
  by_contra hn
  have hz (k : bkRayleighCompactSubgroup) : φ (spinEntryProduct (bkSpinEntries k.val⁻¹) X) = 0 := by
    by_contra ht
    apply hn
    refine ⟨(bkSpinEntries k.val, spinEntryProduct (bkSpinEntries k.val⁻¹) X),
      ⟨mem_range_self k, subset_tsupport _ ht⟩, ?_⟩
    let Y : BisectorMatrix := X
    change (k.val : BisectorMatrix) * (((k.val⁻¹ : BKSpinGroup) : BisectorMatrix) * Y) = Y
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  apply hX
  simp [hz]

private theorem bk_smooth_kavg_convolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ)
    (φ : SpinEntries → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (v : V) :
    bkKTypeProj ρ n (∫ y, φ (bkSpinEntries y) • ρ.operator y v ∂bkCHHHaar) =
      ((n : ℂ) + 1) • ∫ y, (∫ k : bkRayleighCompactSubgroup,
        (bkSU2Char n k : ℂ) * (φ (spinEntryProduct (bkSpinEntries k.val⁻¹) (bkSpinEntries y)) : ℂ) ∂bkCHHKHaar) •
        ρ.operator y v ∂bkCHHHaar := by
  let : SecondCountableTopology (Fin 2 → Fin 2 → ℂ) := inferInstance
  let : SecondCountableTopology BKSpinGroup := spinEntries_closed.isEmbedding.secondCountableTopology
  let : SecondCountableTopology bkRayleighCompactSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace BKSpinGroup := spinEntries_closed.locallyCompactSpace
  let G (y : BKSpinGroup) := φ (bkSpinEntries y)
  let χ (k : bkRayleighCompactSubgroup) : ℂ := bkSU2Char n k
  let T (p : bkRayleighCompactSubgroup × BKSpinGroup) : V :=
    (χ p.1 * (G (p.1.val⁻¹ * p.2) : ℂ)) • ρ.operator p.2 v
  have hcG : Continuous G := hφ.comp spinEntries_closed.continuous
  have hK : IsCompact (Set.range (fun k : bkRayleighCompactSubgroup => k.val)) :=
    isCompact_range continuous_subtype_val
  let S := bkSpinEntries ⁻¹' tsupport φ
  have hS : IsCompact S := spinEntries_closed.isProperMap.isCompact_preimage hc
  have hT : Continuous T :=
    (((bkCHHSU2Char_continuous n).comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (hcG.comp
        ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)))).smul
      ((ρ.strong_continuous v).comp continuous_snd)
  have hi : Integrable T (bkCHHKHaar.prod bkCHHHaar) := by
    refine hT.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_univ.prod (hK.mul hS)) ?_)
    rintro ⟨k,y⟩ h
    change T (k,y) ≠ 0 at h
    have hg : G (k.val⁻¹ * y) ≠ 0 := by
      intro hz
      apply h
      simp [T, hz]
    exact ⟨mem_univ _, by
      simpa only [mul_inv_cancel_left] using
        (Set.mul_mem_mul
          (mem_range_self (f := fun k : bkRayleighCompactSubgroup => k.val) k) (show k.val⁻¹ * y ∈ S from subset_tsupport _ hg))⟩
  have hL (k : bkRayleighCompactSubgroup) :
      χ k • (ρ.operator k.val) (∫ y, G y • ρ.operator y v ∂bkCHHHaar) =
        ∫ y, T (k,y) ∂bkCHHHaar := by
    change χ k • (ρ.operator k.val).toLinearIsometry
      (∫ y, G y • ρ.operator y v ∂bkCHHHaar) = _
    rw [← (ρ.operator k.val).toLinearIsometry.integral_comp_comm, ← integral_smul]
    conv_lhs => rw [← integral_mul_left_eq_self _ k.val⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change χ k • (ρ.operator k.val) (G (k.val⁻¹ * y) • ρ.operator (k.val⁻¹ * y) v) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, ← ρ.map_mul,
      mul_inv_cancel_left, smul_smul]
    rfl
  change ((n : ℂ) + 1) • ∫ k, χ k • (ρ.operator k.val)
      (∫ y, G y • ρ.operator y v ∂bkCHHHaar) ∂bkCHHKHaar = _
  congr 1
  simp_rw [hL]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [T]
  (rw [integral_smul_const]; dsimp only [Kontorovich.ApollonianLocalGlobal.bkCHHKHaar]; rfl)

public theorem bkSmoothVector_kType_garding {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ)
    (φ : SpinEntries → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : V) :
    bkSmoothVector ρ (bkKTypeProj ρ n (∫ y, φ (bkSpinEntries y) • ρ.operator y v ∂bkCHHHaar)) := by
  rw [bk_smooth_kavg_convolution ρ n φ hφ.continuous hc v]
  let Ψ (X : SpinEntries) := ∫ k : bkRayleighCompactSubgroup,
    (bkSU2Char n k : ℂ) * (φ (spinEntryProduct (bkSpinEntries k.val⁻¹) X) : ℂ) ∂bkCHHKHaar
  have hh := bk_smooth_garding_integral ρ Ψ (bk_smooth_kavg_contDiff φ hφ n)
    (bk_smooth_kavg_support φ hc n) v
  intro g
  obtain ⟨U, F, hU, hg, hF, he⟩ := hh g
  refine ⟨U, fun X => ((n : ℂ) + 1) • F X, hU, hg, contDiffOn_const.smul hF, ?_⟩
  intro y hy
  ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [he y hy, map_smul])

end Kontorovich.ApollonianLocalGlobal
