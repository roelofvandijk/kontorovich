module

public import Kontorovich.ApollonianLocalGlobal.CountingInputs
public import Kontorovich.ApollonianLocalGlobal.EffectiveGap
import Kontorovich.ApollonianLocalGlobal.BisectorEndpoint
import Kontorovich.ApollonianLocalGlobal.BisectorModelDensity
import Kontorovich.ApollonianLocalGlobal.BisectorOrbitDense
import Kontorovich.ApollonianLocalGlobal.BisectorRiesz
import Kontorovich.ApollonianLocalGlobal.BisectorRadialErrorAmbient
import Kontorovich.ApollonianLocalGlobal.BisectorRieszLimit
import Kontorovich.ApollonianLocalGlobal.SphericalExclusion
import Kontorovich.ApollonianLocalGlobal.SpinBoundaryData
import Kontorovich.ApollonianLocalGlobal.GroundStateTransfer
import Kontorovich.ApollonianLocalGlobal.GroundNormalization
import Kontorovich.ApollonianLocalGlobal.MixingDecay
import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
import Kontorovich.ApollonianLocalGlobal.PSDivergence
import Kontorovich.ApollonianLocalGlobal.SpinCapMass
import Kontorovich.ApollonianLocalGlobal.SpinHaar
import Kontorovich.ApollonianLocalGlobal.SpinScalar
import Kontorovich.ApollonianLocalGlobal.SpinTestIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit positive rational bisector cap saving `capExplicitSaving : ℚ` (BK (4.10))
and effective counting-input certificate `bk_counting_inputs_effective`, together with
the concrete positive rational saving `explicitMargin : ℚ` and `explicitEta : ℚ`
for Bourgain–Kontorovich Theorem 1.2. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate ContDiff

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- Concrete positive rational lower bound on the common bisector cap saving `δ - θ` in (4.10). -/
def capExplicitSaving : ℚ := scalarExplicitGap / 16000

theorem capExplicitSaving_pos : (0 : ℚ) < capExplicitSaving := by
  unfold capExplicitSaving
  exact div_pos scalarExplicitGap_pos (by norm_num)

/-- Concrete positive rational margin fed into `effectiveSaving` for Theorem 1.2. -/
def explicitMargin : ℚ := capExplicitSaving / 22

theorem explicitMargin_pos : (0 : ℚ) < explicitMargin := by
  unfold explicitMargin
  exact div_pos capExplicitSaving_pos (by norm_num)

/-- Concrete positive rational power saving `η` for Bourgain–Kontorovich Theorem 1.2. -/
def explicitEta : ℚ := effectiveSaving explicitMargin

private theorem scalarExplicitGap_le_small : (scalarExplicitGap : ℝ) ≤ 1 / 100 := by
  have hcast : (scalarExplicitGap : ℝ) = ((3 : ℝ) ^ 11234000)⁻¹ := by
    unfold scalarExplicitGap; push_cast; rw [one_div, inv_pow]
  rw [hcast]
  calc ((3 : ℝ) ^ 11234000)⁻¹
      ≤ ((3 : ℝ) ^ 5)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ 1 / 100 := by norm_num

theorem explicitEta_pos : (0 : ℚ) < explicitEta := by
  unfold explicitEta effectiveSaving
  have hg : (0 : ℚ) < explicitMargin := explicitMargin_pos
  positivity

theorem explicitEta_lt_one : explicitEta < 1 := by
  have hg : (0 : ℚ) < explicitMargin := explicitMargin_pos
  have hg1 : explicitMargin < 1 := by
    have hR : (explicitMargin : ℝ) < 1 := by
      unfold explicitMargin capExplicitSaving; push_cast; linarith [scalarExplicitGap_le_small]
    exact_mod_cast hR
  have hq : explicitMargin / 240 < 1 := by linarith
  have ha : explicitMargin / 64 * explicitMargin / 6 < 1 := by
    nlinarith [mul_self_lt_mul_self hg.le hg1]
  have ha' := pow_lt_one₀ (by positivity : 0 ≤ explicitMargin / 64 * explicitMargin / 6) ha (by decide : (2 : ℕ) ≠ 0)
  have h := mul_le_mul_of_nonneg_left ha'.le (by positivity : 0 ≤ explicitMargin / 240)
  unfold explicitEta effectiveSaving
  linarith

/-! ### Section 1: Explicit Riesz Hölder and angular ray error with `q = (s - 1) / 4` -/

private theorem eff_bcr_angular_real {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (m : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure m] [m.IsMulLeftInvariant] :
    let q := (s - 1) / 4
    ∃ C : ℝ, 0 < C ∧
      ∀ (e v : SpinLp 1 μ) (F : C(BisectorSphere, ℂ)),
      (∀ a, ⟪(spinRegular 1 μ).operator a e, e⟫_ℂ = bkSphericalCoefficient s a) →
      (v, F) ∈ bcrOrbitGraph (spinRegular 1 μ) e s →
      (∀ᵐ z ∂bkSphereArea, (bcrRiesz s F z).im = 0) →
      ∀ (x y : BisectorSphere) (r u t : ℝ), 1 ≤ t →
        ‖(Real.exp ((2 - s) * t) : ℂ) * ⟪(spinRegular 1 μ).operator (bkCartanRay t)
            (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) u) v),
            bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x r) v⟫_ℂ -
          ((∫ z in bisectorCap x r, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) *
           conj ((∫ z in bisectorCap y u, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) / ((s - 1 : ℝ) : ℂ)‖ ≤
          C * ‖F‖ * ‖F‖ * Real.exp (-2 * q * t) := by
  intro q
  obtain ⟨M, hM, hh⟩ := bcrRiesz_holder_explicit hs hs'
  have hq' : 0 < q := by dsimp [q]; linarith
  have hsq : 1 < s - q := by dsimp [q]; linarith
  have hp : 0 ≤ (s - q - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsq.le)
  have hk : 0 < 2 * (s - 1)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hs))
  refine ⟨M * (s - q - 1)⁻¹ + 2 * (s - 1)⁻¹,
    add_pos_of_nonneg_of_pos (mul_nonneg hM.le hp) hk, ?_⟩
  intro e v F he hv hre x y r u t ht
  let ρ := spinRegular 1 μ
  obtain ⟨U, hU, hu, hN, _⟩ := bcr_model_angular_average ρ m hs hs' hv
    (Φ := bisectorCap x r) Metric.isOpen_ball
  obtain ⟨W, hW, hw, _, hS⟩ := bcr_model_angular_average ρ m hs hs' hv
    (Φ := bisectorCap (sphereNeg y) u) Metric.isOpen_ball
  have heq : sphereNeg ⁻¹' bisectorCap (sphereNeg y) u = bisectorCap y u := by
    ext z; change dist (-z.val) (-y.val) < u ↔ dist z.val y.val < u; rw [dist_neg_neg]
  rw [heq] at hS
  have hB0 : 0 ≤ ‖F‖ := norm_nonneg F
  have hmain := bcr_model_main_term_riesz hq' hsq hs' (mul_nonneg hM.le hB0) hB0
    (bcrRiesz s U) (fun z => conj (W z)) (bcrRiesz_continuous hs hs' U.continuous)
    W.continuous.star (fun z => by
      simpa only [dist_comm z bkNorthPole] using hh U U.continuous ‖F‖
        (fun w => (U.norm_coe_le_norm w).trans hu) z bkNorthPole)
    (fun z => by rw [Complex.norm_conj]; exact (W.norm_coe_le_norm z).trans hw) t ht
  dsimp only at hmain
  rw [bcrRiesz_conj, hN, hS] at hmain
  have heqR (S : Set BisectorSphere) :
      ((∫ z in S, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) =
        ∫ z in S, bcrRiesz s F z ∂bkSphereArea := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hre] with z hz
    exact Complex.ext rfl (by simpa using hz.symm)
  rw [heqR, heqR]
  unfold bcrAngularAverage
  erw [bcr_model_pair ρ hs hs' he hW hU]
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hnormF := bcrRiesz_norm_le hs hs' U.continuous (fun w => (U.norm_coe_le_norm w).trans hu) bkNorthPole
  rw [hN] at hnormF
  calc (M * ‖F‖) * ‖F‖ * (s - q - 1)⁻¹ +
        ‖∫ z in bisectorCap x r, bcrRiesz s F z ∂bkSphereArea‖ * ‖F‖ * (2 * (s - 1)⁻¹)
      ≤ M * ‖F‖ * ‖F‖ * (s - q - 1)⁻¹ + ‖F‖ * ‖F‖ * (2 * (s - 1)⁻¹) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormF hB0) hk.le)
    _ = (M * (s - q - 1)⁻¹ + 2 * (s - 1)⁻¹) * ‖F‖ * ‖F‖ := by ring

/-! ### Section 2: Effective level-1 mixing and explicit `CapRate` -/

private theorem eff_projected_bump (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    {Θ C : ℝ} (hC : 0 < C)
    (hmix : ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), BKQuotientGroundComplement 1 (h3BaseDomain 1) φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤ C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g)
    (P : SpinSmoothPair 1 μ) {L ε : ℝ} (hε : 0 < ε) (hP : P.size ≤ L * ε ^ (-(5 : ℝ))) :
    ∀ g, ‖P.coefficient g - P.ground φ g‖ ≤
      C * L * L * ε ^ (-(10 : ℝ)) * bkMixingDecay Θ g := by
  let ρ := spinRegular 1 μ
  let H := spin_translate_orthogonal ρ (spinGroundLifts 1 μ φ)
  let W := H.choose
  let _ : CompleteSpace W := H.choose_spec.choose
  have hs := H.choose_spec.choose_spec.1
  have hm := H.choose_spec.choose_spec.2
  have hl := spinGround_memLp 1 μ φ hφ hi hn (spin_scalar_measure 1 μ)
  obtain ⟨v, U, _, τ, he, ht, hu, ⟨D⟩⟩ := spin_regular_subspace 1 μ φ hi hp hl (spin_scalar_measure 1 μ)
  let lift (x : SpinSmoothBump 1 μ) : U :=
    ⟨W.starProjection x.v, hu _ ((hm _).mp (W.starProjection_apply_mem _) v he)⟩
  have hsm (x : SpinSmoothBump 1 μ) : bkSmoothVector τ (lift x) :=
    bkSmoothVector_restrict ρ U τ ht (spin_project_smooth ρ W hs _ x.smooth)
  have hsob (x : SpinSmoothBump 1 μ) : bkSobolevTwo τ (lift x) ≤ bkSobolevTwo ρ x.v := by
    rw [bkSobolevTwo_restrict ρ U τ ht]
    exact spin_project_sobolev ρ W hs _ x.first x.second
  have hb := bk_bump_coefficient_envelope τ (lift P.x) (lift P.y) Θ ε C L L hε hC.le
    ((hsob P.x).trans ((le_max_left _ _).trans hP))
    ((hsob P.y).trans ((le_max_right _ _).trans hP))
    (fun g => hmix τ D _ _ g (hsm P.x) (hsm P.y))
  intro g
  have hx : P.coefficient g = P.ground φ g + ⟪τ.operator g (lift P.x), lift P.y⟫_ℂ := by
    rw [← U.subtypeₗᵢ.inner_map_map, ht]
    exact spin_project_split ρ W hs P.x.v P.y.v g
  rw [hx, add_sub_cancel_left]
  exact hb g

private theorem eff_level_one_mixing {δ gap : ℝ} (hδ1 : (101 / 100 : ℝ) ≤ δ) (hδ2 : δ < 2)
    (hη₁ : 0 < gap) (hη₁_le : gap ≤ 1 / 100)
    (φ : BKH3Coordinates → ℝ) (hφ_sm : ContDiffOn ℝ ∞ φ bkH3)
    (hgap₁ : ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
      bkH3Invariant (bkAppendixH3Subgroup 1) f →
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) (h3BaseDomain 1) →
      IntegrableOn (bkH3EnergyDensity f) (h3BaseDomain 1) →
      bkH3ScalarProduct (h3BaseDomain 1) f φ = 0 →
      (δ * (2 - δ) + gap) * bkH3ScalarProduct (h3BaseDomain 1) f f ≤
        ∫ z in h3BaseDomain 1, bkH3EnergyDensity f z) :
    ∃ C_mix : ℝ, 0 < C_mix ∧
      ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V), BKQuotientGroundComplement 1 (h3BaseDomain 1) φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤ C_mix * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (δ - gap / 8) g := by
  let d_mix : ℝ := gap / 4
  let τ : ℝ := δ - d_mix
  let Θ : ℝ := δ - gap / 8
  have hτ1 : 1 < τ := by dsimp [τ, d_mix]; linarith
  have hτΘ : τ < Θ := by dsimp [τ, Θ, d_mix]; linarith
  have hΘδ : Θ < δ := by dsimp [Θ]; linarith
  obtain ⟨C_mix, hCmix, hmix_raw⟩ := bk_mixing_with_gap.{0} τ Θ hτ1 hτΘ (hΘδ.trans hδ2)
  refine ⟨C_mix, hCmix, fun {V} _ _ _ ρ model v w g hv hw => ?_⟩
  refine hmix_raw ρ (fun s hs_s hs₂ hweak => ?_) v w g hv hw
  have hm : 0 < (s - τ) * (s + τ - 2) := mul_pos (sub_pos.mpr hs_s) (by linarith)
  have hp : 0 ≤ d_mix * (4 - 2 * δ + d_mix) := mul_nonneg (by dsimp [d_mix]; positivity) (by dsimp [d_mix]; linarith)
  have hsep : s * (2 - s) < δ * (2 - δ) + gap := by
    have h1 : s * (2 - s) < τ * (2 - τ) := by nlinarith only [hm]
    have h2 : τ * (2 - τ) ≤ δ * (2 - δ) + 2 * d_mix := by dsimp [τ]; nlinarith only [hp]
    dsimp [d_mix] at *; linarith
  let ε := (δ * (2 - δ) + gap - s * (2 - s)) / 2
  obtain ⟨f, hf, hfi, hfL2, hfEn, hfOrth, hfNorm, hfUp⟩ :=
    bk_spherical_rayleigh_witness 1 (h3BaseDomain 1) φ hφ_sm ρ model s ε (hτ1.trans hs_s) hs₂
      (by dsimp [ε]; linarith) hweak
  have hlo := hgap₁ f hf hfi hfL2 hfEn hfOrth
  rw [hfNorm, mul_one] at hlo
  dsimp [ε] at hfUp; linarith

private theorem eff_ground_displaced_eval (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {δ D κ d_gr L₀ C_rad B_mod C_ang L_ep a T h : ℝ}
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (m : Measure bkRayleighCompactSubgroup) [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
    (hs : 1 < δ) (hδ2 : δ < 2) (hκ : 0 < κ) (hd_gr : 0 < d_gr) (hL₀ : 0 < L₀)
    (hCrad : 0 < C_rad) (hBmod : 0 < B_mod) (hCang : 0 < C_ang) (hLep : 0 < L_ep)
    (ha : 0 < a) (h5 : 5 ≤ T) (hε_1 : T ^ (-a) ≤ 1) (hε_160 : T ^ (-a) ≤ 1 / 160) (hh : |h| = T ^ (-a))
    (e v : SpinLp 1 μ) (K : SpinKernel μ)
    (hcoeff : ∀ g, ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ = bkSphericalCoefficient δ g)
    (hp : ∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
      ∫ y, K.ψ y * ((d_gr * ∫ ξ : BisectorSphere, psKernel δ (spinFoot y) ξ.val *
        psKernel δ (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ)
    (hF_ex : ∃ F : C(BisectorSphere, ℂ), (v, F) ∈ bcrOrbitGraph (spinRegular 1 μ) e δ ∧ ‖F‖ ≤ B_mod * bkSobolevTwo (spinRegular 1 μ) v)
    (hvsob : bkSobolevTwo (spinRegular 1 μ) v ≤ L₀ * (T ^ (-a)) ^ (-(5 : ℝ)))
    (hpair : ∀ (e v : SpinLp 1 μ) (F : C(BisectorSphere, ℂ)),
      (∀ g, ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ = bkSphericalCoefficient δ g) →
      (v, F) ∈ bcrOrbitGraph (spinRegular 1 μ) e δ →
      (∀ᵐ z ∂bkSphereArea, (bcrRiesz δ F z).im = 0) →
      ∀ (x y : BisectorSphere) (r u t : ℝ), 1 ≤ t →
        ‖(Real.exp ((2 - δ) * t) : ℂ) * ⟪(spinRegular 1 μ).operator (bkCartanRay t)
            (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) u) v),
            bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x r) v⟫_ℂ -
          ((∫ z in bisectorCap x r, (bcrRiesz δ F z).re ∂bkSphereArea : ℝ) : ℂ) *
           conj ((∫ z in bisectorCap y u, (bcrRiesz δ F z).re ∂bkSphereArea : ℝ) : ℂ) / ((δ - 1 : ℝ) : ℂ)‖ ≤
          C_ang * ‖F‖ * ‖F‖ * Real.exp (-2 * ((δ - 1) / 4) * t))
    (hcap_ep : ∀ (D_fn : BisectorSphere → ℝ), Continuous D_fn →
      (∀ (f : BisectorSphere → ℝ), Continuous f →
        (∫ x, f x * D_fn x ∂bkSphereArea) =
          ∫ y, K.F (bkSpinEntries y) * (d_gr * ∫ ξ : BisectorSphere,
            psKernel δ (spinFoot y) ξ.val * f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ) →
      ∀ (x : BisectorSphere) (r : ℝ), bisectorCapBoundaryBound ν D κ x r →
        ∀ h' : ℝ, |h'| = T ^ (-a) →
          |(∫ z in bisectorCap x (r + 1200 * h'), D_fn z ∂bkSphereArea) -
            d_gr * (ν (bisectorCap x r)).toReal| ≤ L_ep * (T ^ (-a)) ^ min κ 1)
    (hRad : ∀ (A : BisectorCartan) {Φ Ψ : Set BisectorSphere}, IsOpen Φ → IsOpen Ψ →
      ∀ {s q L T' : ℝ}, 1 < s → s < 2 → 0 < 2 * q → 2 * q < s - 1 → 2 < T' →
      ∀ (ρ : BKUnitaryAction (SpinLp 1 μ)) (v w : SpinLp 1 μ) (z : ℂ),
        (∀ t, 1 ≤ t →
          ‖(Real.exp ((2 - s) * t) : ℂ) *
            ⟪ρ.operator (bkCartanRay t) (bcrAngularAverage m ρ Ψ v), bcrAngularAverage m ρ Φ w⟫_ℂ -
            z‖ ≤ L * Real.exp (-2 * q * t)) →
        ‖(∫ g in bisectorAmbientBall A Φ Ψ T', ⟪ρ.operator g v, w⟫_ℂ ∂μ) -
          (C_rad : ℂ) * z * ((T' ^ s / s : ℝ) : ℂ)‖ ≤
          C_rad * (2 * Real.exp 1 + 6) * (‖v‖ * ‖w‖ + L + ‖z‖) * T' ^ (s - 2 * q))
    (x y : BisectorSphere) (r u : ℝ)
    (hx : bisectorCapBoundaryBound ν D κ x r) (hy : bisectorCapBoundaryBound ν D κ y u) :
    let q := (δ - 1) / 4
    let σ := min κ 1
    let M_ang := max (L_ep * (2 * d_gr + L_ep) / (δ - 1)) (C_ang * (B_mod * L₀) * (B_mod * L₀))
    let P_gr := d_gr ^ 2 / (δ - 1)
    let H_gr := 4 * C_rad * (2 * Real.exp 1 + 6) * (L₀ * L₀ + 2 * M_ang + P_gr) +
      (C_rad / δ) * (4 * M_ang + 240 * P_gr)
    let β := max (δ - 2 * q + 10 * a) (max (δ - a * σ) (δ - a))
    |(∫ g in bisectorAmbientBall A (bisectorCap x (r + 1200 * h))
        (bisectorCap (sphereNeg y) (u + 1200 * h)) ((1 + 80 * h) * T),
        ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ ∂μ).re -
      (C_rad / δ) * P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * T ^ δ| ≤
      H_gr * T ^ β := by
  intro q σ M_ang P_gr H_gr β
  have hpos : 0 < T := by linarith
  let ε := T ^ (-a)
  have hε : 0 < ε := Real.rpow_pos_of_pos hpos _
  have hq : 0 < 2 * q := by dsimp [q]; linarith
  have hqs : 2 * q < δ - 1 := by dsimp [q]; linarith
  have hσ : 0 < σ := lt_min hκ one_pos
  have hMang : 0 ≤ M_ang := le_trans (by positivity) (le_max_right _ _)
  have hPgr : 0 < P_gr := div_pos (pow_pos hd_gr 2) (by linarith)
  obtain ⟨hU, _⟩ := bcr_displaced_radius h5 hε_160 hh
  obtain ⟨F, hF, hF'⟩ := hF_ex
  have ha_test := bcr_model_test_all (spinRegular 1 μ) hs hδ2 (bcr_orbit_dense hs hδ2) hcoeff hF K ν d_gr hp
  obtain ⟨hr_test, him_test⟩ := bcr_model_test_real hs hδ2 K ν d_gr ha_test
  have hc := hcap_ep (fun z => (bcrRiesz δ F z).re)
    (Complex.continuous_re.comp (bcrRiesz_continuous hs hδ2 F.continuous))
    (fun f hf => hr_test ⟨f, hf⟩)
  let X := ∫ z in bisectorCap x (r + 1200 * h), (bcrRiesz δ F z).re ∂bkSphereArea
  let Y := ∫ z in bisectorCap y (u + 1200 * h), (bcrRiesz δ F z).re ∂bkSphereArea
  have hprob (S : Set BisectorSphere) : (ν S).toReal ≤ 1 := by
    have hle : ν S ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle
  let z_lim : ℂ := (X : ℂ) * conj (Y : ℂ) / ((δ - 1 : ℝ) : ℂ)
  have hz_lim : ‖z_lim - ((P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal : ℝ) : ℂ)‖ ≤
      M_ang * ε ^ σ := by
    have hσ_nn : 0 ≤ ε ^ σ := Real.rpow_nonneg hε.le _
    exact (bcr_mass_product hs hd_gr hLep ENNReal.toReal_nonneg (hprob _) ENNReal.toReal_nonneg
      (hprob _) hσ_nn (Real.rpow_le_one hε.le hε_1 hσ.le)
      (hc x r hx h hh) (hc y u hy h hh)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ_nn)
  have hRay : ∀ t : ℝ, 1 ≤ t →
      ‖(Real.exp ((2 - δ) * t) : ℂ) *
        ⟪(spinRegular 1 μ).operator (bkCartanRay t)
          (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) (u + 1200 * h)) v),
          bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x (r + 1200 * h)) v⟫_ℂ - z_lim‖ ≤
        M_ang * ε ^ (-(10 : ℝ)) * Real.exp (-2 * q * t) := fun t ht => by
    refine (hpair e v F hcoeff hF him_test x y _ _ t ht).trans ?_
    have hf : ‖F‖ ≤ B_mod * L₀ * ε ^ (-(5 : ℝ)) :=
      hF'.trans ((mul_le_mul_of_nonneg_left hvsob hBmod.le).trans_eq (mul_assoc _ _ _).symm)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc C_ang * ‖F‖ * ‖F‖ ≤ C_ang * (B_mod * L₀ * ε ^ (-(5 : ℝ))) * (B_mod * L₀ * ε ^ (-(5 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf hCang.le) hf (norm_nonneg _) (by positivity)
      _ = C_ang * (B_mod * L₀) * (B_mod * L₀) * ε ^ (-(10 : ℝ)) := by
          rw [show -(10 : ℝ) = -5 + -5 by norm_num, Real.rpow_add hε]; ring
      _ ≤ M_ang * ε ^ (-(10 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  let I := ∫ g in bisectorAmbientBall A (bisectorCap x (r + 1200 * h))
    (bisectorCap (sphereNeg y) (u + 1200 * h)) ((1 + 80 * h) * T),
    ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ ∂μ
  have hI := hRad A Metric.isOpen_ball Metric.isOpen_ball hs hδ2 hq hqs hU (spinRegular 1 μ) v v z_lim hRay
  have hv_n : ‖v‖ ≤ L₀ * ε ^ (-(5 : ℝ)) := by
    refine le_trans ?_ hvsob; unfold bkSobolevTwo
    have h1 : 0 ≤ ∑ i, ‖bkKDerivative (spinRegular 1 μ) i v‖ := by positivity
    have h2 : 0 ≤ ∑ i, ∑ j, ‖bkKDerivative (spinRegular 1 μ) i (bkKDerivative (spinRegular 1 μ) j v)‖ := by positivity
    linarith
  have hv2 : ‖v‖ * ‖v‖ ≤ (L₀ * ε ^ (-(5 : ℝ))) ^ 2 := by
    rw [pow_two]; exact mul_le_mul hv_n hv_n (norm_nonneg _) (by positivity)
  have hI' : ‖I - (C_rad : ℂ) * z_lim * ((((1 + 80 * h) * T) ^ δ / δ : ℝ) : ℂ)‖ ≤
      C_rad * (2 * Real.exp 1 + 6) * ((L₀ * ε ^ (-(5 : ℝ))) ^ 2 + M_ang * ε ^ (-(10 : ℝ)) + ‖z_lim‖) *
        ((1 + 80 * h) * T) ^ (δ - 2 * q) :=
    hI.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hv2 le_rfl) le_rfl) (by positivity)) (Real.rpow_nonneg (by linarith) _))
  have hXY : (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal ≤ 1 :=
    (mul_le_of_le_one_left ENNReal.toReal_nonneg (hprob _)).trans (hprob _)
  have hm0 : 0 ≤ P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal :=
    mul_nonneg (mul_nonneg hPgr.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hm1 : P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal ≤ P_gr := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hPgr.le hXY
  have hfinal := bcr_displaced_ground_error I z_lim hs hδ2 hq hqs hσ ha h5 hε_160 hh
    hCrad hMang hL₀.le hm0 hm1 hz_lim hI'
  rw [show (C_rad / δ) * P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * T ^ δ =
    (C_rad / δ) * (P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal) * T ^ δ by ring]
  exact hfinal

private theorem eff_complete_caps (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {δ D κ gap : ℝ}
    (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ1 : (101 / 100 : ℝ) ≤ δ) (hδ2 : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (_hν : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hκ_lo : (1 / 100 : ℝ) ≤ κ)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hinv : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral δ ν))
    (hφNorm : bkH3ScalarProduct (h3BaseDomain 1) (c₀ • psPoissonIntegral δ ν) (c₀ • psPoissonIntegral δ ν) = 1)
    (hη₁ : 0 < gap) (hη₁_le : gap ≤ 1 / 100)
    (hgap₁ : ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
      bkH3Invariant (bkAppendixH3Subgroup 1) f →
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) (h3BaseDomain 1) →
      IntegrableOn (bkH3EnergyDensity f) (h3BaseDomain 1) →
      bkH3ScalarProduct (h3BaseDomain 1) f (c₀ • psPoissonIntegral δ ν) = 0 →
      (δ * (2 - δ) + gap) * bkH3ScalarProduct (h3BaseDomain 1) f f ≤
        ∫ z in h3BaseDomain 1, bkH3EnergyDensity f z) :
    ∃ R : CapRate A δ D κ ν, gap / 16000 ≤ δ - R.θ := by
  have hs : 1 < δ := by linarith
  have hκ : 0 < κ := by linarith
  let φ : BKH3Coordinates → ℝ := c₀ • psPoissonIntegral δ ν
  have hφ_sm : ContDiffOn ℝ ∞ φ bkH3 := contDiffOn_const.smul (ps_poisson_integral_smooth δ ν)
  have hφ_inv : bkH3Invariant (bkAppendixH3Subgroup 1) φ := fun g z hz => by
    simp only [φ, Pi.smul_apply, hinv g z hz]
  have hφ_pos : ∀ z ∈ bkH3, 0 < φ z := fun z hz =>
    mul_pos hc₀ (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero ν) hz)
  let Θ : ℝ := δ - gap / 8
  have hΘ1 : 1 < Θ := by dsimp [Θ]; linarith
  obtain ⟨C_mix, hCmix, hmix⟩ := eff_level_one_mixing hδ1 hδ2 hη₁ hη₁_le φ hφ_sm hgap₁
  obtain ⟨H_int, hHint, hint⟩ := bcr_mixing_integral μ
  obtain ⟨L₀, r₀_raw, hL₀, hr₀_raw, _, hK_raw⟩ := bkSmallBump_sobolevTwo_bound μ
  obtain ⟨B_sm, hBsm, hsmall⟩ := bcr_small_radius A (hδ ▸ hδ2) (hδ ▸ hs)
  let M_mix : ℝ := C_mix * L₀ * L₀ * H_int
  have hMmix : 0 < M_mix := by positivity
  let r₀ : ℝ := min r₀_raw (1 / 4096)
  have hr₀ : 0 < r₀ := lt_min hr₀_raw (by norm_num)
  have hr₀' : r₀ ≤ 1 / 4096 := min_le_right _ _
  obtain ⟨e, d_gr, hd_gr, he₀, hcoeff, hcyc⟩ := bcr_ground_model_with_sobolev (μ := μ) hs hc₀ ν hinv hφNorm
  obtain ⟨m, C_rad, hm, hm', hCrad, hRad⟩ := bcr_angular_radial_error μ
  let _ : IsProbabilityMeasure m := hm
  let _ : m.IsMulLeftInvariant := hm'.toIsMulLeftInvariant
  obtain ⟨B_mod, hBmod, hmodel⟩ := bcr_smooth_model hs hδ2
  obtain ⟨C_ang, hCang, hpair⟩ := eff_bcr_angular_real (μ := μ) hs hδ2 m
  obtain ⟨ε₀_ep, L_ep, hε₀_ep, hLep, hcap_ep⟩ := bcr_endpoint_cap_approx (μ := μ) (s := δ) (D₀ := D) (κ := κ) hd_gr ν
  let q : ℝ := (δ - 1) / 4
  let σ : ℝ := min κ 1
  have hσ : 0 < σ := lt_min hκ one_pos
  have hσ_lo : (1 / 100 : ℝ) ≤ σ := le_min hκ_lo (by norm_num)
  let a : ℝ := gap / 160
  have ha : 0 < a := by dsimp [a]; positivity
  let β : ℝ := max (δ - 2 * q + 10 * a) (max (δ - a * σ) (δ - a))
  have hβ : β < δ := max_lt (by dsimp [q, a]; linarith) (max_lt (sub_lt_self _ (mul_pos ha hσ)) (sub_lt_self _ ha))
  let θ : ℝ := max (Θ + 10 * a) (max β (2 * a))
  have hθ_lt : θ < δ := max_lt (by dsimp [Θ, a]; linarith) (max_lt hβ (by dsimp [a]; linarith))
  have hθ_save : gap / 16000 ≤ δ - θ := by
    have h1 : gap / 16000 ≤ δ - (Θ + 10 * a) := by dsimp [Θ, a]; linarith
    have h2 : gap / 16000 ≤ δ - (δ - 2 * q + 10 * a) := by dsimp [q, a]; linarith
    have h3 : gap / 16000 ≤ δ - (δ - a * σ) := by
      have : a * (1 / 100) ≤ a * σ := mul_le_mul_of_nonneg_left hσ_lo ha.le
      dsimp [a] at *; linarith
    have h4 : gap / 16000 ≤ δ - (δ - a) := by dsimp [a]; linarith
    have h5 : gap / 16000 ≤ δ - 2 * a := by dsimp [a]; linarith
    have hβ_le : β ≤ δ - gap / 16000 :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    have hθ_le : θ ≤ δ - gap / 16000 :=
      max_le (by linarith) (max_le hβ_le (by linarith))
    linarith
  let M_ang := max (L_ep * (2 * d_gr + L_ep) / (δ - 1)) (C_ang * (B_mod * L₀) * (B_mod * L₀))
  have hMang : 0 ≤ M_ang := le_trans (by positivity) (le_max_right _ _)
  let ε₀ : ℝ := min ε₀_ep 1
  have hε₀ : 0 < ε₀ := lt_min hε₀_ep one_pos
  let P_gr := d_gr ^ 2 / (δ - 1)
  have hPgr : 0 < P_gr := div_pos (pow_pos hd_gr 2) (by linarith)
  let H_gr := 4 * C_rad * (2 * Real.exp 1 + 6) * (L₀ * L₀ + 2 * M_ang + P_gr) +
    (C_rad / δ) * (4 * M_ang + 240 * P_gr)
  have hHgr : 0 ≤ H_gr := by dsimp [H_gr]; positivity
  let hhε : ℝ := min (min ε₀ (1 / 160)) r₀
  have hhhε : 0 < hhε := lt_min (lt_min hε₀ (by norm_num)) hr₀
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_neg_atTop ha).eventually (gt_mem_nhds hhhε))
  refine ⟨⟨(C_rad / δ) * P_gr, θ, H_gr + M_mix * 2 ^ Θ + B_sm, max 5 T₁, by positivity,
    by linarith [(le_max_of_le_right (le_max_right β (2 * a)) : 2 * a ≤ θ)], hθ_lt, by positivity,
    le_max_of_le_left (by norm_num), ?_⟩, hθ_save⟩
  intro x y r u hr hr' hu₀ hu₁ hx hy T hT
  have h5 : 5 ≤ T := (le_max_left _ _).trans hT
  have hT1 : T₁ ≤ T := (le_max_right _ _).trans hT
  have hpos : 0 < T := by linarith
  have ht1 : 1 ≤ T := by linarith
  let ε := T ^ (-a)
  have hε : 0 < ε := Real.rpow_pos_of_pos hpos _
  have hε_all : ε ≤ hhε := (hT₁ T hT1).le
  have hε_r0 : ε ≤ r₀ := hε_all.trans (min_le_right _ _)
  have hε_r0raw : ε ≤ r₀_raw := hε_r0.trans (min_le_left _ _)
  have hε_4096 : ε ≤ 1 / 4096 := hε_r0.trans hr₀'
  have hε_ep : ε ≤ ε₀_ep := (hε_all.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_1 : ε ≤ 1 := (hε_all.trans (min_le_left _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_160 : ε ≤ 1 / 160 := (hε_all.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hR : 4 ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith)
  obtain ⟨K, hKB, hKF, _, hKsize⟩ := hK_raw ε hε hε_r0raw
  obtain ⟨_, _, _, _, _, _, hKbase_eq, _⟩ := K.data 1 ⊤ 1
  have hPsize : K.base.size ≤ L₀ * ε ^ (-(5 : ℝ)) := by
    rw [SpinSmoothPair.size, ← hKbase_eq, max_self]; exact hKsize
  have hmix_K := eff_projected_bump μ φ hφ_sm.continuousOn hφ_inv hφ_pos hφNorm hCmix hmix K.base hε hPsize
  obtain ⟨v, hv, hp, hcl, hvs, hvnorm⟩ := hcyc K
  have hvsob : bkSobolevTwo (spinRegular 1 μ) v ≤ L₀ * ε ^ (-(5 : ℝ)) := hvnorm.trans hKsize
  let d_sh := 600 * (ε + ε⁻¹⁻¹)
  let L_sh := (1 - 80 * ε) * T
  let U_sh := (1 + 80 * ε) * T
  let S_sh := fun h t => bisectorAmbientBall A (bisectorCap x (r + h)) (bisectorCap (sphereNeg y) (u + h)) t
  let P_sh := fun h t => (∫ g in S_sh h t, K.base.coefficient g ∂μ).re
  let G_sh := fun h t => (∫ g in S_sh h t, K.base.ground φ g ∂μ).re
  let N_sh := ((bisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r)
    (bisectorCap y u) bisectorFullArc T).ncard : ℝ)
  let I_sh := ((spin_height_finite 1 ε⁻¹).toFinset.card : ℝ)
  let E_sh := M_mix * ε ^ (-(10 : ℝ)) * (2 * T) ^ Θ + B_sm * ε⁻¹ ^ 2
  have hL_sh : 2 < L_sh := by dsimp [L_sh]; nlinarith only [h5, hε, hε_160]
  have hU_sh : 2 < U_sh := by dsimp [U_sh]; nlinarith only [h5, hε, hε_160]
  have hL_le : L_sh ≤ 2 * T := by dsimp [L_sh]; nlinarith only [h5, hε, hε_160]
  have hU_le : U_sh ≤ 2 * T := by dsimp [U_sh]; nlinarith only [h5, hε, hε_160]
  have hsand_raw := bcr_sharp_sandwich K A hpos hR hε hε_4096 hKB x y r u
    (bcr_open_ball μ A Metric.isOpen_ball Metric.isOpen_ball hL_sh).measurableSet
    (bcr_open_ball μ A Metric.isOpen_ball Metric.isOpen_ball hU_sh).measurableSet
  change P_sh (-d_sh) L_sh ≤ N_sh + I_sh ∧ N_sh ≤ P_sh d_sh U_sh + I_sh at hsand_raw
  have hcmp (h t : ℝ) (ht' : 2 < t) (ht'' : t ≤ 2 * T) :
      |P_sh h t - G_sh h t| ≤ M_mix * ε ^ (-(10 : ℝ)) * (2 * T) ^ Θ := by
    have hsub : S_sh h t ⊆ {g | bisectorFrobeniusSq g ≤ t} := fun g hg => hg.2.2.2.le
    have hi (f : BKSpinGroup → ℂ) (hf : Continuous f) : IntegrableOn f (S_sh h t) μ :=
      (hf.continuousOn.integrableOn_compact (isCompact_spin_radial_le t)).mono_set hsub
    have he : ‖∫ g in S_sh h t, (K.base.coefficient g - K.base.ground φ g) ∂μ‖ ≤ M_mix * ε ^ (-(10 : ℝ)) * t ^ Θ :=
      (hint hΘ1 ht' (by positivity : 0 ≤ C_mix * L₀ * L₀ * ε ^ (-(10 : ℝ)))
        A (bisectorCap x (r + h)) (bisectorCap (sphereNeg y) (u + h)) _ hmix_K).trans_eq (by dsimp [M_mix]; ring)
    rw [integral_sub (hi _ K.base.coefficient_continuous) (hi _ (K.base.ground_continuous _))] at he
    refine (Complex.abs_re_le_norm _).trans (he.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [ht']) ht'' (by linarith only [hΘ1])) (by positivity)
  have hI_sm : I_sh ≤ B_sm * ε⁻¹ ^ 2 := hsmall ε⁻¹ (by linarith only [hR])
  have hcmp_m := (abs_le.mp (hcmp (-d_sh) L_sh hL_sh hL_le)).1
  have hcmp_p := (abs_le.mp (hcmp d_sh U_sh hU_sh hU_le)).2
  have hsand : G_sh (-d_sh) L_sh - E_sh ≤ N_sh ∧ N_sh ≤ G_sh d_sh U_sh + E_sh := by
    dsimp only [E_sh]
    constructor <;> linarith only [hsand_raw.1, hsand_raw.2, hI_sm, hcmp_m, hcmp_p]
  have hF_ex := hmodel (spinRegular 1 μ) e he₀ hcoeff v hcl hvs
  have hground_ev (h : ℝ) (hh : |h| = ε) :=
    eff_ground_displaced_eval μ A ν m hs hδ2 hκ hd_gr hL₀ hCrad hBmod hCang hLep ha h5 hε_1 hε_160 hh
      e v K hcoeff hp hF_ex hvsob hpair (hcap_ep ε hε hε_ep K hKB) hRad x y r u hx hy
  have hplus := (abs_le.mp (hground_ev ε (abs_of_pos hε))).2
  have hminus := (abs_le.mp (hground_ev (-ε) ((abs_neg _).trans (abs_of_pos hε)))).1
  dsimp only [G_sh, S_sh, d_sh, L_sh, U_sh, E_sh, N_sh, φ] at hsand
  simp_rw [hv] at hsand
  rw [inv_inv, show 600 * (ε + ε) = 1200 * ε by ring, ← mul_neg 1200 ε,
    show 1 - 80 * ε = 1 + 80 * (-ε) by ring] at hsand
  have hm_pow : M_mix * ε ^ (-(10 : ℝ)) * (2 * T) ^ Θ ≤ M_mix * 2 ^ Θ * T ^ θ := by
    unfold ε
    rw [← Real.rpow_mul hpos.le, Real.mul_rpow (by norm_num) hpos.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)) (by positivity))
    rw [Real.rpow_add hpos, show -a * -(10 : ℝ) = 10 * a by ring]; ring
  have hb_pow : B_sm * ε⁻¹ ^ 2 ≤ B_sm * T ^ θ := by
    have hrp : ε⁻¹ = T ^ a := by unfold ε; rw [Real.rpow_neg hpos.le, inv_inv]
    rw [hrp, sq, ← Real.rpow_add hpos, ← two_mul]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_of_le_right (le_max_right _ _))) hBsm
  have hh_pow : H_gr * T ^ β ≤ H_gr * T ^ θ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_of_le_right (le_max_left _ _))) hHgr
  have hplus' : (∫ g in bisectorAmbientBall A (bisectorCap x (r + 1200 * ε))
      (bisectorCap (sphereNeg y) (u + 1200 * ε)) ((1 + 80 * ε) * T),
      ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ ∂μ).re -
    (C_rad / δ) * P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * T ^ δ ≤
      H_gr * T ^ β := hplus
  have hminus' : -(H_gr * T ^ β) ≤
    (∫ g in bisectorAmbientBall A (bisectorCap x (r + 1200 * -ε))
      (bisectorCap (sphereNeg y) (u + 1200 * -ε)) ((1 + 80 * -ε) * T),
      ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ ∂μ).re -
    (C_rad / δ) * P_gr * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * T ^ δ := hminus
  rw [show bisectorFullArc.length = 1 from rfl, mul_one]
  apply abs_le.mpr
  constructor <;> linarith only [hsand.1, hsand.2, hplus', hminus', hm_pow, hb_pow, hh_pow]

/-! ### Section 3: Effective counting inputs and explicit `BKApprox` -/

theorem bk_counting_inputs_effective :
    ∃ b : BKCountingInputs,
      (scalarExplicitGap : ℝ) ≤ b.scalarGap ∧
      (capExplicitSaving : ℝ) ≤ b.δ - b.common.θ := by
  obtain ⟨A, d, M, ν, hprob, hd, hd₁, hd₂, hν, hM, hglobal, hpoles⟩ := shell_base_geometry
  let _ : IsProbabilityMeasure ν := hprob
  have hd101 : (101 / 100 : ℝ) ≤ d := by
    rw [hd]; exact (Growth.exponent_bounds A).1
  -- Explicit κ = min (d - 1) (1 / 2) ≥ 1 / 100
  obtain ⟨Cκ, hcap⟩ := spin_cap_of_global_measure_explicit ν d M hd₁ hd₂ hM hglobal
  let κ : ℝ := min (d - 1) (1 / 2)
  have hκ_lo : (1 / 100 : ℝ) ≤ κ := le_min (by linarith) (by norm_num)
  have hκ : 0 < κ := by linarith
  have hκ' : κ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨D, hD, hρ⟩ := exists_spin_cap_radius ν Cκ κ hκ hκ' hcap
  -- Build normalized Poisson ground state φ = c₀ • psPoissonIntegral d ν
  have hdiv : ¬ Summable (fun g : bkAppendixH3Subgroup 1 => Real.exp (-d * A.radial g.val)) :=
    ps_divergence_of_cap (bkAppendixH3Subgroup 1) A hd (zero_lt_one.trans hd₁) hν hκ hcap
  have hinv_ps : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral d ν) :=
    ps_invariant_of_orbital_limit (bkAppendixH3Subgroup 1) A (spin_height_finite 1) hd
      (zero_lt_one.trans hd₁) hdiv le_rfl hν
  let D₀ := h3BaseDomain 1
  have hD₀ := h3BaseDomain_fundamental 1
  have hL2 : IntegrableOn (fun z => psPoissonIntegral d ν z * psPoissonIntegral d ν z / z.2 ^ 3) D₀ :=
    patterson_sullivan_square_integrable A d hd hd₁ hd₂ ν hν hκ hcap D₀ hD₀
  have hpos_ps : ∀ z ∈ bkH3, 0 < psPoissonIntegral d ν z :=
    fun _ hz => ps_poisson_integral_pos d ν (IsProbabilityMeasure.ne_zero ν) hz
  have hnorm_pos : 0 < bkH3ScalarProduct D₀ (psPoissonIntegral d ν) (psPoissonIntegral d ν) := by
    obtain ⟨φ₀, _, _, _, hφ₀norm, _⟩ := normalize_h3_ground (spin_height_finite 1) hD₀
      (psPoissonIntegral d ν) (ps_poisson_integral_smooth d ν) hinv_ps hpos_ps hL2
      (fun _ hz => ps_poisson_integral_laplace d ν hz)
    by_contra! hle
    have hnn : 0 ≤ bkH3ScalarProduct D₀ (psPoissonIntegral d ν) (psPoissonIntegral d ν) :=
      setIntegral_nonneg hD₀.1 fun z hz =>
        div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz) 3).le
    have hz0 : bkH3ScalarProduct D₀ (psPoissonIntegral d ν) (psPoissonIntegral d ν) = 0 := le_antisymm hle hnn
    have hae : (fun z => psPoissonIntegral d ν z * psPoissonIntegral d ν z / z.2 ^ 3) =ᵐ[volume.restrict D₀] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_restrict_mem hD₀.1] with z hz
        exact div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz) 3).le) hL2).mp hz0
    have hDpos : 0 < volume D₀ := by
      by_contra! h0
      have : volume.restrict D₀ = 0 := Measure.restrict_eq_zero.mpr (nonpos_iff_eq_zero.mp h0)
      unfold bkH3ScalarProduct at hφ₀norm; rw [this, integral_zero_measure] at hφ₀norm; norm_num at hφ₀norm
    have hne : (volume.restrict D₀) ≠ 0 := fun h => hDpos.ne' (by
      simpa [Measure.restrict_apply hD₀.1] using congrArg (fun m : Measure BKH3Coordinates => m D₀) h)
    let _ : NeZero (volume.restrict D₀) := ⟨hne⟩
    obtain ⟨z, hz, h0⟩ := ((ae_restrict_mem hD₀.1).and hae).exists
    exact (div_pos (mul_pos (hpos_ps z (hD₀.2.1 hz)) (hpos_ps z (hD₀.2.1 hz)))
      (pow_pos (hD₀.2.1 hz) 3)).ne' h0
  let c₀ : ℝ := (Real.sqrt (bkH3ScalarProduct D₀ (psPoissonIntegral d ν) (psPoissonIntegral d ν)))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  let φ : BKH3Coordinates → ℝ := c₀ • psPoissonIntegral d ν
  have hφ_sm : ContDiffOn ℝ ∞ φ bkH3 := contDiffOn_const.smul (ps_poisson_integral_smooth d ν)
  have hφ_inv : bkH3Invariant (bkAppendixH3Subgroup 1) φ := fun g z hz => by
    simp only [φ, Pi.smul_apply, hinv_ps g z hz]
  have hφ_pos : ∀ z ∈ bkH3, 0 < φ z := fun z hz => mul_pos hc₀ (hpos_ps z hz)
  have hφ_norm : bkH3ScalarProduct D₀ φ φ = 1 := by
    have heq (z : BKH3Coordinates) : φ z * φ z / z.2 ^ 3 =
        c₀ ^ 2 * (psPoissonIntegral d ν z * psPoissonIntegral d ν z / z.2 ^ 3) := by
      simp only [φ, Pi.smul_apply, smul_eq_mul]; ring
    simp only [bkH3ScalarProduct, heq, integral_const_mul]
    change c₀ ^ 2 * bkH3ScalarProduct D₀ (psPoissonIntegral d ν) (psPoissonIntegral d ν) = 1
    dsimp [c₀]; rw [inv_pow, Real.sq_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
  have hφ_eig : ∀ z ∈ bkH3, bkH3Laplace φ z = d * (2 - d) * φ z := fun z hz => by
    unfold φ
    rw [h3_laplace_smul, ps_poisson_integral_laplace d ν hz, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  -- Effective bisector cap rate
  obtain ⟨μ, _⟩ := spin_haar_exists
  obtain ⟨common, hcommon_save_raw⟩ := eff_complete_caps μ A (D := max D 8) (κ := min κ (1 / 2))
    (gap := (scalarExplicitGap : ℝ)) hd hd101 hd₂ ν hν (le_min hκ_lo (by norm_num)) hc₀ hinv_ps hφ_norm
    (by exact_mod_cast scalarExplicitGap_pos) scalarExplicitGap_le_small
    (bkH3_level_one_base_gap_explicit hd101 hd₂ ν hc₀ hφ_inv hφ_norm)
  have hcommon_save : (capExplicitSaving : ℝ) ≤ d - common.θ := by
    have hcast : (capExplicitSaving : ℝ) = (scalarExplicitGap : ℝ) / 16000 := by
      unfold capExplicitSaving; push_cast; ring
    rwa [hcast]
  -- Effective uniform spectral gap
  have hscalar := bk_apollonian_combinatorial_to_geometric_effective hd101 hd₂ ν hc₀ hφ_inv hφ_norm
  refine ⟨⟨A, d, D, κ, ν, hprob, hd, hd₁, hd₂, hν, hD, hκ, hρ, hpoles, common,
    φ, hφ_sm, hφ_inv, hφ_pos, hφ_norm, hφ_eig, (scalarExplicitGap : ℝ),
    by exact_mod_cast scalarExplicitGap_pos, hscalar⟩, le_rfl, hcommon_save⟩

/-- Concrete effective `BKApprox` certificate with exponent equal to `explicitEta`. -/
theorem exists_explicit_counting_approx :
    ∃ (b : BKCountingInputs) (e : BKApprox b), e.exponent = explicitEta := by
  obtain ⟨b, hgap, hcap⟩ := bk_counting_inputs_effective
  let lap : LowerApprox b.scalarGap :=
    ⟨fun _ => scalarExplicitGap, fun _ => hgap, ⟨0, scalarExplicitGap_pos⟩⟩
  let cap : LowerApprox (b.δ - b.common.θ) :=
    ⟨fun _ => capExplicitSaving, fun _ => hcap, ⟨0, capExplicitSaving_pos⟩⟩
  let e : BKApprox b := b.fromGaps lap cap
  refine ⟨b, e, ?_⟩
  rw [e.exponent_eq]
  unfold explicitEta
  congr 1
  have hdim_b : e.dimension.bound = 1 / 100 := rfl
  have hlap_b : e.laplace.bound = scalarExplicitGap := rfl
  have hrad_b : e.radial.bound = capExplicitSaving := rfl
  have hang_b : e.angular.bound = capExplicitSaving := rfl
  unfold BKApprox.margin
  rw [hdim_b, hlap_b, hrad_b, hang_b, min_self]
  have hle1 : capExplicitSaving ≤ scalarExplicitGap / 8 := by
    unfold capExplicitSaving
    have h0 := scalarExplicitGap_pos
    linarith
  have hle2 : capExplicitSaving ≤ (1 / 100 : ℚ) / 4 := by
    have hR : (capExplicitSaving : ℝ) ≤ (((1 / 100 : ℚ) / 4 : ℚ) : ℝ) := by
      unfold capExplicitSaving; push_cast; linarith [scalarExplicitGap_le_small]
    exact_mod_cast hR
  have hmin : min (min ((1 / 100 : ℚ) / 4) (scalarExplicitGap / 8)) capExplicitSaving = capExplicitSaving :=
    min_eq_right (le_min hle2 hle1)
  rw [hmin]
  rfl

end Kontorovich.ApollonianLocalGlobal
