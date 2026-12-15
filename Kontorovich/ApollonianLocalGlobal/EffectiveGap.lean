module

public import Kontorovich.ApollonianLocalGlobal.EffectiveExpansion
public import Kontorovich.ApollonianLocalGlobal.GapBaseMain
public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Kontorovich.ApollonianLocalGlobal.GroundNormalization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit positive rational spectral gap `scalarExplicitGap : ℚ` for the Apollonian
congruence covers `bkAppendixH3Subgroup q` (BK (4.6)), proved directly from:
1. Exact pointwise `PSKernel` Harnack bounds `(h3Height z)^(-δ) ≤ psKernel δ z v ≤ (h3Height z)^δ`.
2. Explicit level-1 `L²` tail capture for `φ` via `bkH3_ground_energy_quotient_compact` and
   `bkH3_level_q_ims_end_bound_explicit` (`C_ims = 1024`, `bkShiftConst ≤ 21`).
3. Explicit single-box weighted Poincaré (`poincare_3d_box_weighted`) and `bkH3_orbit_card_le`.
4. Explicit parabolic generator-tube height, speed, Harnack, and overlap bounds combined with
   `varju_theorem_A1_effective`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff ENNReal Matrix Topology

/-! ### Section 1: Exact `PSKernel` Harnack bounds -/

private theorem ps_q_add_neg {z : BKH3Coordinates} (hz : z ∈ bkH3) (v : PSBoundaryVector) :
    psQ z v + psQ z (-v) = z.2 * h3Height z := by
  have hy : z.2 ≠ 0 := (show 0 < z.2 from hz).ne'
  unfold psQ h3Height psCoord
  simp only [PiLp.neg_apply, Complex.sq_norm, Complex.normSq_apply, ite_true,
    show (1 : Fin 3) ≠ 0 by decide, ite_false]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    Complex.reCLM_apply, Complex.imCLM_apply]
  field_simp [hy]
  ring

private theorem ps_q_mul_neg_ge (v : BisectorSphere) (z : BKH3Coordinates) :
    z.2 ^ 2 ≤ psQ z v.val * psQ z (-v.val) := by
  have hv : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
    have hn : ‖v.val‖ = 1 := by
      have h := Metric.mem_sphere.mp v.property; rwa [dist_zero_right] at h
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
    rw [hn, Fin.sum_univ_three] at h
    simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm
  let x := psCoord 0 z
  let y := psCoord 1 z
  let r2 := x ^ 2 + y ^ 2 + z.2 ^ 2
  let S := (r2 + 1) / 2
  let D := (r2 - 1) / 2
  let L := v.val 0 * x + v.val 1 * y + v.val 2 * D
  have hq1 : psQ z v.val = S - L := by
    unfold psQ; dsimp [S, L, D, r2, x, y]; ring
  have hq2 : psQ z (-v.val) = S + L := by
    unfold psQ; simp only [PiLp.neg_apply]; dsimp [S, L, D, r2, x, y]; ring
  have hcs : L ^ 2 ≤ x ^ 2 + y ^ 2 + D ^ 2 := by
    have hdiff : (v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2) * (x ^ 2 + y ^ 2 + D ^ 2) - L ^ 2 =
        (v.val 0 * y - v.val 1 * x) ^ 2 + (v.val 0 * D - v.val 2 * x) ^ 2 +
        (v.val 1 * D - v.val 2 * y) ^ 2 := by dsimp [L]; ring
    rw [hv, one_mul] at hdiff
    nlinarith [sq_nonneg (v.val 0 * y - v.val 1 * x), sq_nonneg (v.val 0 * D - v.val 2 * x),
      sq_nonneg (v.val 1 * D - v.val 2 * y)]
  have hSD : S ^ 2 - D ^ 2 = r2 := by dsimp [S, D]; ring
  rw [hq1, hq2]
  nlinarith [hSD, hcs, show r2 - x ^ 2 - y ^ 2 = z.2 ^ 2 by dsimp [r2]; ring]

theorem ps_kernel_harnack_bounds {δ : ℝ} (hδ0 : 0 < δ) (v : BisectorSphere)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    (h3Height z) ^ (-δ) ≤ psKernel δ z v.val ∧ psKernel δ z v.val ≤ (h3Height z) ^ δ := by
  have hy : 0 < z.2 := hz
  have hh_ge : 2 ≤ h3Height z := h3Height_ge_two hz
  have hh_pos : 0 < h3Height z := by linarith
  let vneg : BisectorSphere := ⟨-v.val, by
    have hv := Metric.mem_sphere.mp v.property
    rw [dist_zero_right] at hv
    rw [Metric.mem_sphere, dist_zero_right]; simp [hv]⟩
  have hqp : 0 < psQ z v.val := ps_q_pos v hz
  have hqn : 0 < psQ z (-v.val) := ps_q_pos vneg hz
  have hsum : psQ z v.val + psQ z (-v.val) = z.2 * h3Height z := ps_q_add_neg hz v.val
  have hmul : z.2 ^ 2 ≤ psQ z v.val * psQ z (-v.val) := ps_q_mul_neg_ge v z
  have hlo1 : (h3Height z)⁻¹ ≤ z.2 / psQ z v.val := by
    rw [← one_div, div_le_div_iff₀ hh_pos hqp, one_mul]; linarith
  have hhi1 : z.2 / psQ z v.val ≤ h3Height z := by
    rw [div_le_iff₀ hqp]
    have hqn_le : psQ z (-v.val) ≤ z.2 * h3Height z := by linarith
    have h1 : z.2 * z.2 ≤ psQ z v.val * (z.2 * h3Height z) :=
      (by nlinarith : z.2 * z.2 = z.2 ^ 2) ▸ hmul.trans (mul_le_mul_of_nonneg_left hqn_le hqp.le)
    nlinarith
  rw [ps_kernel_rpow δ v hz]
  constructor
  · rw [Real.rpow_neg hh_pos.le, ← Real.inv_rpow hh_pos.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hh_pos.le) hlo1 hδ0.le
  · exact Real.rpow_le_rpow (div_nonneg hy.le hqp.le) hhi1 hδ0.le

theorem ps_poisson_harnack_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {z : BKH3Coordinates} (hz : z ∈ bkH3) {H : ℝ} (hH : h3Height z ≤ H) :
    1 / H ^ 2 ≤ psPoissonIntegral δ ν z ∧ psPoissonIntegral δ ν z ≤ H ^ 2 := by
  have hh_ge : 2 ≤ h3Height z := h3Height_ge_two hz
  have hh_pos : 0 < h3Height z := by linarith
  have hH_ge : 1 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hInt : Integrable (fun v : BisectorSphere => psKernel δ z v.val) ν := by
    let _ : CompactSpace BisectorSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcont : Continuous (fun v : BisectorSphere => psKernel δ z v.val) :=
      (ps_kernel_smooth δ).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val) fun v => ⟨hz, ps_q_pos v hz⟩
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprob : (ν univ).toReal = 1 := by simp [measure_univ]
  have hlo : (h3Height z) ^ (-δ) ≤ psPoissonIntegral δ ν z := by
    unfold psPoissonIntegral
    have hc : (h3Height z) ^ (-δ) = ∫ _ : BisectorSphere, (h3Height z) ^ (-δ) ∂ν := by
      rw [integral_const, smul_eq_mul, Measure.real_def, hprob, one_mul]
    rw [hc]
    exact integral_mono (integrable_const _) hInt fun v => (ps_kernel_harnack_bounds hδ0 v hz).1
  have hhi : psPoissonIntegral δ ν z ≤ (h3Height z) ^ δ := by
    unfold psPoissonIntegral
    have hc : (h3Height z) ^ δ = ∫ _ : BisectorSphere, (h3Height z) ^ δ ∂ν := by
      rw [integral_const, smul_eq_mul, Measure.real_def, hprob, one_mul]
    rw [hc]
    exact integral_mono hInt (integrable_const _) fun v => (ps_kernel_harnack_bounds hδ0 v hz).2
  have hpow_hi : (h3Height z) ^ δ ≤ H ^ 2 := by
    calc (h3Height z) ^ δ ≤ H ^ δ := Real.rpow_le_rpow hh_pos.le hH hδ0.le
      _ ≤ H ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH_ge hδ2
      _ = H ^ 2 := Real.rpow_two H
  have hpow_lo : 1 / H ^ 2 ≤ (h3Height z) ^ (-δ) := by
    rw [Real.rpow_neg hh_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hh_pos _) hpow_hi
  exact ⟨hpow_lo.trans hlo, hhi.trans hpow_hi⟩

/-! ### Section 2: Explicit level-1 tail bound for any normalized eigenfunction `φ` -/

theorem bkH3_eigen_tail_lt_quarter {δ : ℝ} (hδ1 : (101 / 100 : ℝ) ≤ δ) (hδ2 : δ < 2)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφNorm : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) :
    let D₀ := h3BaseDomain 1
    let T₁ := Real.exp (18 * 8000 + bkShiftConst + 1)
    let K₁ := {z ∈ D₀ | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T₁}
    (∫ z in D₀ \ K₁, φ z * φ z / z.2 ^ 3) < 1 / 4 := by
  intro D₀ T₁ K₁
  have hD₀ := h3BaseDomain_fundamental 1
  have hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₀ := by
    by_contra hni; unfold bkH3ScalarProduct at hφNorm; rw [integral_undef hni] at hφNorm; norm_num at hφNorm
  have hgap : (1 / 10000 : ℝ) ≤ 1 - δ * (2 - δ) := by
    have : 1 - δ * (2 - δ) = (δ - 1) ^ 2 := by ring
    rw [this]; nlinarith
  have hgap_pos : (0 : ℝ) < 1 - δ * (2 - δ) := by linarith
  obtain ⟨hK₁m, hK₁sub, hIms⟩ := bkH3_level_q_ims_end_bound_explicit δ hφ hφInv hφPos hφEigen 1 8000 (by norm_num) D₀ hD₀
  have hstep (M : ℕ) : (∫ z in (D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}, φ z * φ z / z.2 ^ 3) ≤ 1 / 5 := by
    let R₂ : ℝ := max ((M : ℝ) + 1) 8000
    have hR₂_ge : 8000 ≤ R₂ := le_max_right _ _
    have hR₂_1 : 1 ≤ R₂ := by linarith
    have hR₂_M : (M : ℝ) + 1 ≤ R₂ := le_max_left _ _
    let w : BKH3Coordinates → ℝ := fun z => bkH3Exhaustion R₂ z * φ z
    have hw_cd : ContDiffOn ℝ ∞ w bkH3 := (bkH3Exhaustion_contDiffOn hR₂_1).mul hφ
    have hw_inv : bkH3Invariant (bkAppendixH3Subgroup 1) w := fun g z hz => by
      dsimp [w]; rw [bkH3Exhaustion_invariant R₂ g z hz, hφInv g z hz]
    have hw_supp : ∀ z ∈ bkH3, w z ≠ 0 →
        ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ Real.exp (18 * R₂ + bkShiftConst + 1) := by
      intro z hz hne
      exact bkH3Exhaustion_support_orbit hR₂_1 hz fun h0 => hne (by simp [w, h0])
    obtain ⟨hInt_u, hInt_Ew, hInt_L2w, hground⟩ :=
      bkH3_ground_energy_quotient_compact 1 hD₀ hφ hφInv hφPos hφEigen hw_cd hw_inv hw_supp
    have hquot_eq : EqOn (fun z => φ z ^ 2 * bkH3EnergyDensity (fun x => w x / φ x) z)
        (fun z => φ z ^ 2 * bkH3EnergyDensity (bkH3Exhaustion R₂) z) D₀ := by
      intro z hz
      have hzb := hD₀.2.1 hz
      have hev : (fun x => w x / φ x) =ᶠ[𝓝 z] bkH3Exhaustion R₂ := by
        filter_upwards [bkH3_isOpen.mem_nhds hzb] with x hx
        dsimp [w]; exact mul_div_cancel_right₀ _ (hφPos x hx).ne'
      dsimp only; congr 1; unfold bkH3EnergyDensity bkH3Partial; rw [hev.fderiv_eq]
    have hexcess : (∫ z in D₀, bkH3EnergyDensity w z) - δ * (2 - δ) * bkH3ScalarProduct D₀ w w ≤
        256 / 8000 ^ 2 := by
      rw [← hground, setIntegral_congr_fun hD₀.1 hquot_eq]
      have hle_pt : ∀ z ∈ D₀, φ z ^ 2 * bkH3EnergyDensity (bkH3Exhaustion R₂) z ≤
          (256 / 8000 ^ 2) * (φ z * φ z / z.2 ^ 3) := by
        intro z hz
        have hzb : 0 < z.2 := hD₀.2.1 hz
        have hE := bkH3Exhaustion_energy_le_explicit R₂ hR₂_1 z hzb
        have hRsq : 256 / R₂ ^ 2 ≤ 256 / 8000 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hR₂_ge 2)
        have hE' : bkH3EnergyDensity (bkH3Exhaustion R₂) z ≤ (256 / 8000 ^ 2) * (1 / z.2 ^ 3) :=
          hE.trans (mul_le_mul_of_nonneg_right hRsq (by positivity))
        calc φ z ^ 2 * bkH3EnergyDensity (bkH3Exhaustion R₂) z
            ≤ φ z ^ 2 * ((256 / 8000 ^ 2) * (1 / z.2 ^ 3)) := mul_le_mul_of_nonneg_left hE' (sq_nonneg _)
          _ = (256 / 8000 ^ 2) * (φ z * φ z / z.2 ^ 3) := by ring
      have hInt_rhs : IntegrableOn (fun z => (256 / 8000 ^ 2) * (φ z * φ z / z.2 ^ 3)) D₀ :=
        hφInt.const_mul _
      calc (∫ z in D₀, φ z ^ 2 * bkH3EnergyDensity (bkH3Exhaustion R₂) z)
          ≤ ∫ z in D₀, (256 / 8000 ^ 2) * (φ z * φ z / z.2 ^ 3) :=
            setIntegral_mono_on (hInt_u.congr_fun hquot_eq hD₀.1) hInt_rhs hD₀.1 hle_pt
        _ = (256 / 8000 ^ 2) * bkH3ScalarProduct D₀ φ φ := integral_const_mul _ _
        _ = 256 / 8000 ^ 2 := by rw [hφNorm, mul_one]
    have hw_L2_le : bkH3ScalarProduct D₀ w w ≤ 1 := by
      rw [← hφNorm]
      refine setIntegral_mono_on hInt_L2w hφInt hD₀.1 fun z hz => ?_
      have hb := bkH3Exhaustion_bounds R₂ z
      have hsq : bkH3Exhaustion R₂ z ^ 2 ≤ 1 := by nlinarith
      dsimp [w]
      have h1 : (bkH3Exhaustion R₂ z * φ z) * (bkH3Exhaustion R₂ z * φ z) =
          bkH3Exhaustion R₂ z ^ 2 * (φ z * φ z) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (mul_self_nonneg _) hsq) (pow_pos (hD₀.2.1 hz) 3).le
    have hims := hIms w hw_cd hw_inv hInt_L2w hInt_Ew
    have hsub_int : (∫ z in (D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}, φ z * φ z / z.2 ^ 3) ≤
        ∫ z in D₀ \ K₁, w z * w z / z.2 ^ 3 := by
      have hmS : MeasurableSet ((D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}) :=
        (hD₀.1.diff hK₁m).inter (measurableSet_le (by unfold h3Height; fun_prop) measurable_const)
      have heq : EqOn (fun z => φ z * φ z / z.2 ^ 3) (fun z => w z * w z / z.2 ^ 3)
          ((D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}) := by
        intro z hz
        have hzb := hD₀.2.1 hz.1.1
        have hle_exp : h3Height z ≤ Real.exp R₂ := by
          have h1 : (M : ℝ) + 1 ≤ Real.exp R₂ := by linarith [Real.add_one_le_exp R₂]
          exact hz.2.trans h1
        have hchi : bkH3Exhaustion R₂ z = 1 := bkH3Exhaustion_eq_one_of_height hR₂_1 hzb hle_exp
        simp [w, hchi]
      rw [setIntegral_congr_fun hmS heq]
      exact setIntegral_mono_set (hInt_L2w.mono_set sdiff_subset)
        ((ae_restrict_iff' (hD₀.1.diff hK₁m)).mpr (Eventually.of_forall fun z hz =>
          div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1) 3).le))
        (Eventually.of_forall inter_subset_left)
    have hprod : (1 - δ * (2 - δ)) * (∫ z in (D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}, φ z * φ z / z.2 ^ 3) ≤
        1280 / 8000 ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsub_int hgap_pos.le
      have h2 : (1024 / 8000 ^ 2) * bkH3ScalarProduct D₀ w w ≤ 1024 / 8000 ^ 2 := by nlinarith
      dsimp only [K₁, T₁] at h1 ⊢
      linarith
    have hnn : 0 ≤ ∫ z in (D₀ \ K₁) ∩ {z | h3Height z ≤ (M : ℝ) + 1}, φ z * φ z / z.2 ^ 3 :=
      setIntegral_nonneg ((hD₀.1.diff hK₁m).inter (measurableSet_le (by unfold h3Height; fun_prop) measurable_const))
        fun z hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1.1) 3).le
    nlinarith
  -- Monotone convergence over `M : ℕ`
  have htail_le : (∫ z in D₀ \ K₁, φ z * φ z / z.2 ^ 3) ≤ 1 / 5 := by
    let E := D₀ \ K₁
    have hEm : MeasurableSet E := hD₀.1.diff hK₁m
    let S (M : ℕ) : Set BKH3Coordinates := E ∩ {z | h3Height z ≤ (M : ℝ) + 1}
    have hSm (M : ℕ) : MeasurableSet (S M) :=
      hEm.inter (measurableSet_le (by unfold h3Height; fun_prop) measurable_const)
    let F (M : ℕ) (z : BKH3Coordinates) : ℝ≥0∞ := (S M).indicator (fun w => ENNReal.ofReal (φ w * φ w / w.2 ^ 3)) z
    have hmono : Monotone F := fun m n hmn z => by
      by_cases hm : z ∈ S m
      · have hm2 : h3Height z ≤ (m : ℝ) + 1 := hm.2
        have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        have hn : z ∈ S n := ⟨hm.1, show h3Height z ≤ (n : ℝ) + 1 by linarith⟩
        simp [F, hm, hn]
      · simp [F, hm]
    have hsup (z : BKH3Coordinates) : (⨆ M, F M z) = E.indicator (fun w => ENNReal.ofReal (φ w * φ w / w.2 ^ 3)) z := by
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        refine le_antisymm (iSup_le fun M => by by_cases h : z ∈ S M <;> simp [F, h]) ?_
        exact le_iSup_of_le (Nat.ceil (h3Height z)) (by
          have hmem : z ∈ S (Nat.ceil (h3Height z)) :=
            ⟨hz, show h3Height z ≤ (Nat.ceil (h3Height z) : ℝ) + 1 by linarith [Nat.le_ceil (h3Height z)]⟩
          simp [F, hmem])
      · rw [indicator_of_notMem hz]
        refine le_antisymm (iSup_le fun M => by simp [F, show z ∉ S M from fun h => hz h.1]) zero_le
    have hFmeas (M : ℕ) : AEMeasurable (F M) volume :=
      (aemeasurable_indicator_iff (hSm M)).mpr
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((hφInt.mono_set (inter_subset_left.trans sdiff_subset)).1.aemeasurable))
    have hlint_le : (∫⁻ z in E, ENNReal.ofReal (φ z * φ z / z.2 ^ 3)) ≤ ENNReal.ofReal (1 / 5) := by
      rw [← lintegral_indicator hEm, ← lintegral_congr hsup,
        lintegral_iSup' hFmeas (Eventually.of_forall fun _ _ _ h => hmono h _)]
      refine iSup_le fun M => ?_
      rw [lintegral_indicator (hSm M)]
      have hintM : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) (S M) :=
        hφInt.mono_set (inter_subset_left.trans sdiff_subset)
      rw [← ofReal_integral_eq_lintegral_ofReal hintM (by
        filter_upwards [ae_restrict_mem (hSm M)] with z hz
        exact div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1.1) 3).le)]
      exact ENNReal.ofReal_le_ofReal (hstep M)
    have hEint : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) E := hφInt.mono_set sdiff_subset
    rw [integral_eq_lintegral_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem hEm] with z hz
      exact div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1) 3).le) hEint.1]
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hlint_le |>.trans_eq (ENNReal.toReal_ofReal (by norm_num))
  linarith

/-! ### Section 3: Explicit height, overlap, and speed bounds for `bkGeneratorMatrixPath` -/

theorem h3Height_act_le_frob_mul (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    h3Height (bkH3Act g z) ≤ bisectorFrobeniusSq g * h3Height z := by
  have hy : 0 < z.2 := hz
  have hrow (u v : ℂ) : bisectorRowForm (h3Chart z) u v ≤ h3Height z * (Complex.normSq u + Complex.normSq v) := by
    unfold bisectorRowForm h3Chart h3Height
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    have hsq1 : ‖z.1‖ ^ 2 = z.1.re * z.1.re + z.1.im * z.1.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    rw [hsq1]
    have hdiff : ((z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) / z.2 + 1 / z.2) *
        (u.re * u.re + u.im * u.im + (v.re * v.re + v.im * v.im)) -
        ((u.re * ((z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) / z.2) - u.im * 0 +
            (v.re * (z.1.re / z.2) - v.im * (-z.1.im / z.2))) * u.re -
          (u.re * 0 + u.im * ((z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) / z.2) +
            (v.re * (-z.1.im / z.2) + v.im * (z.1.re / z.2))) * -u.im +
          ((u.re * (z.1.re / z.2) - u.im * (z.1.im / z.2) + (v.re * (1 / z.2) - v.im * 0)) * v.re -
            (u.re * (z.1.im / z.2) + u.im * (z.1.re / z.2) + (v.re * 0 + v.im * (1 / z.2))) * -v.im)) =
        (((u.re - (z.1.re * v.re + z.1.im * v.im)) ^ 2 +
          (u.im - (z.1.re * v.im - z.1.im * v.re)) ^ 2) +
          z.2 ^ 2 * (v.re ^ 2 + v.im ^ 2)) / z.2 := by
      field_simp [hy.ne']; ring
    have hpos_diff : 0 ≤ (((u.re - (z.1.re * v.re + z.1.im * v.im)) ^ 2 +
          (u.im - (z.1.re * v.im - z.1.im * v.re)) ^ 2) +
          z.2 ^ 2 * (v.re ^ 2 + v.im ^ 2)) / z.2 := by positivity
    linarith
  rw [h3Height_eq_chart_trace, h3Chart_action g hz,
    bisectorHyperbolicAction_diagonal, bisectorHyperbolicAction_diagonal]
  have hsum : bisectorFrobeniusSq g * h3Height z =
      h3Height z * (Complex.normSq (g 0 0) + Complex.normSq (g 0 1)) +
      h3Height z * (Complex.normSq (g 1 0) + Complex.normSq (g 1 1)) := by
    simp only [bisectorFrobeniusSq, Fin.sum_univ_two]; ring
  rw [hsum]
  exact add_le_add (hrow (g 0 0) (g 0 1)) (hrow (g 1 0) (g 1 1))

private theorem bkGenNilpotent_norm_le (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) :
    let M := (bkAppendixSpinEmbedding a).val
    let N := if M.trace = 2 then M - 1 else -M - 1
    N * N = 0 ∧ ∀ i j : Fin 2, ‖N i j‖ ≤ 4 := by
  obtain ⟨⟨k, inv, sgn⟩, -, rfl⟩ := Finset.mem_image.mp ha
  have hbase_mat (k : Fin 3) :
      ((bkAppendixSpinEmbedding (bkAppendixGenerator k)).val = !![1, 4; 0, 1] ∨
       (bkAppendixSpinEmbedding (bkAppendixGenerator k)).val = !![1, 0; 1, 1] ∨
       (bkAppendixSpinEmbedding (bkAppendixGenerator k)).val = !![1 + 2 * Complex.I, 4; 1, 1 - 2 * Complex.I]) := by
    fin_cases k
    · left; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, bkAppendixGenerator,
          bkAppendixMatrix, GaussianInt.toComplex_def₂]; apply Complex.ext <;> simp)
    · right; left; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, bkAppendixGenerator,
          bkAppendixMatrix, GaussianInt.toComplex_def₂]; apply Complex.ext <;> simp)
    · right; right; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, bkAppendixGenerator,
          bkAppendixMatrix, GaussianInt.toComplex_def₂]; apply Complex.ext <;> simp)
  have hchk (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) (htr : A.trace = 2)
      (hnorm : ∀ i j, ‖(A - 1) i j‖ ≤ 4) :
      let N := if A.trace = 2 then A - 1 else -A - 1
      N * N = 0 ∧ ∀ i j : Fin 2, ‖N i j‖ ≤ 4 := by
    dsimp only; rw [ite_eq_left htr]
    refine ⟨?_, hnorm⟩
    rw [Matrix.det_fin_two] at hA; rw [Matrix.trace_fin_two] at htr
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination A 0 0 * htr - hA
    · linear_combination A 0 1 * htr
    · linear_combination A 1 0 * htr
    · linear_combination A 1 1 * htr - hA
  have hchk_neg (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1) (htr : A.trace = 2)
      (hnorm : ∀ i j, ‖(A - 1) i j‖ ≤ 4) :
      let N := if (-A).trace = 2 then (-A) - 1 else -(-A) - 1
      N * N = 0 ∧ ∀ i j : Fin 2, ‖N i j‖ ≤ 4 := by
    have htr' : (-A).trace ≠ 2 := by rw [Matrix.trace_neg, htr]; norm_num
    dsimp only; rw [ite_eq_right htr', neg_neg]
    have h := hchk A hA htr hnorm; simpa [htr] using h
  have hinv_ok (g : BKH3Spin) (htr : g.val.trace = 2) (hnorm : ∀ i j, ‖(g.val - 1) i j‖ ≤ 4) :
      (g⁻¹).val.trace = 2 ∧ ∀ i j, ‖((g⁻¹).val - 1) i j‖ ≤ 4 := by
    have hinv_m : (g⁻¹).val = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [hinv_m]
    refine ⟨by rw [Matrix.trace_fin_two] at htr ⊢; simp; linear_combination htr, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · simpa using hnorm 1 1
    · simpa using hnorm 0 1
    · simpa using hnorm 1 0
    · simpa using hnorm 0 0
  have hbase_ok : (bkAppendixSpinEmbedding (bkAppendixGenerator k)).val.trace = 2 ∧
      ∀ i j, ‖((bkAppendixSpinEmbedding (bkAppendixGenerator k)).val - 1) i j‖ ≤ 4 := by
    rcases hbase_mat k with h | h | h <;> rw [h]
    · refine ⟨by simp [Matrix.trace_fin_two]; norm_num, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp
    · refine ⟨by simp [Matrix.trace_fin_two]; norm_num, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp
    · refine ⟨by simp [Matrix.trace_fin_two]; ring, fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
  set g0 : BKGaussianSL2 := if inv then (bkAppendixGenerator k)⁻¹ else bkAppendixGenerator k
  have hg0 : (bkAppendixSpinEmbedding g0).val.trace = 2 ∧
      ∀ i j, ‖((bkAppendixSpinEmbedding g0).val - 1) i j‖ ≤ 4 := by
    cases inv
    · exact hbase_ok
    · simp only [g0, ite_true, map_inv]
      exact hinv_ok _ hbase_ok.1 hbase_ok.2
  cases sgn
  · exact hchk _ (bkAppendixSpinEmbedding g0).det_coe hg0.1 hg0.2
  · have hneg_coe : (bkAppendixSpinEmbedding (-g0)).val = -(bkAppendixSpinEmbedding g0).val := by
      ext r c; simp [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map]
    simp only [ite_true]
    rw [hneg_coe]
    exact hchk_neg _ (bkAppendixSpinEmbedding g0).det_coe hg0.1 hg0.2

theorem bkGeneratorTube_height_le {T : ℝ} {K : Set BKH3Coordinates} (hKsub : K ⊆ bkH3)
    (hK : ∀ z ∈ K, h3Height z ≤ T) {p : BKH3Coordinates} (hp : p ∈ bkGeneratorTube K) :
    h3Height p ≤ 100 * T := by
  obtain ⟨⟨a, ha⟩, ⟨s, z⟩, ⟨hs, hz⟩, rfl⟩ := mem_iUnion.mp hp
  have hzb : z ∈ bkH3 := hKsub hz
  have hN := (bkGenNilpotent_norm_le a ha).2
  have hfrob : bisectorFrobeniusSq (bkGeneratorMatrixPath a ha s) ≤ 100 := by
    unfold bisectorFrobeniusSq
    have hentry (i j : Fin 2) : Complex.normSq ((bkGeneratorMatrixPath a ha s) i j) ≤ 25 := by
      have h1 : ‖(bkGeneratorMatrixPath a ha s) i j‖ ≤ 5 := by
        change ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (s : ℂ) * _‖ ≤ 5
        have h10 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij]
        have hs1 : ‖(s : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2
        calc ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (s : ℂ) * _‖
            ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ + ‖(s : ℂ) * _‖ := norm_add_le _ _
          _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ + ‖(s : ℂ)‖ * ‖_‖ := by rw [norm_mul]
          _ ≤ 1 + 1 * 4 := add_le_add h10 (mul_le_mul hs1 (hN i j) (norm_nonneg _) zero_le_one)
          _ = 5 := by norm_num
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg ((bkGeneratorMatrixPath a ha s) i j)]
    simp only [Fin.sum_univ_two]
    linarith [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  have hh_nn : 0 ≤ h3Height z := by linarith [h3Height_ge_two hzb]
  calc h3Height (bkH3Act (bkGeneratorMatrixPath a ha s) z)
      ≤ bisectorFrobeniusSq (bkGeneratorMatrixPath a ha s) * h3Height z := h3Height_act_le_frob_mul _ hzb
    _ ≤ 100 * T := mul_le_mul hfrob (hK z hz) hh_nn (by norm_num)

private theorem bkGeneratorMatrixPath_add (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) (s t : ℝ) :
    bkGeneratorMatrixPath a ha (s + t) = bkGeneratorMatrixPath a ha t * bkGeneratorMatrixPath a ha s := by
  have hN2 := (bkGenNilpotent_norm_le a ha).1
  set N : Matrix (Fin 2) (Fin 2) ℂ := if (bkAppendixSpinEmbedding a).val.trace = 2
    then (bkAppendixSpinEmbedding a).val - 1 else -(bkAppendixSpinEmbedding a).val - 1
  apply Matrix.SpecialLinearGroup.ext; intro i j
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((s + t : ℝ) : ℂ) • N) i j =
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) + (t : ℂ) • N) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • N)) i j
  have hmul : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (t : ℂ) • N) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • N) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((s + t : ℝ) : ℂ) • N := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hN2, smul_zero, add_zero, add_assoc, ← add_smul, Complex.ofReal_add]
    rw [add_comm (t : ℂ)]
  rw [hmul]

private theorem bkGeneratorPath_deriv_zero_bound (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators)
    {w : BKH3Coordinates} (hw : w ∈ bkH3) {H : ℝ} (hH2 : 2 ≤ H) (hhw : h3Height w ≤ H) :
    let v0 := deriv (fun h : ℝ => bkH3Act (bkGeneratorMatrixPath a ha h) w) 0
    (∑ j : Fin 3, bkH3VelocityCoord v0 j ^ 2) ≤ (20 * H ^ 3) ^ 2 * w.2 ^ 2 := by
  intro v0
  have hwy : 0 < w.2 := hw
  have hHpos : 0 < H := by linarith
  have hw_inv : 1 / w.2 ≤ H := by
    unfold h3Height at hhw; linarith [show 0 ≤ (‖w.1‖ ^ 2 + w.2 ^ 2) / w.2 by positivity]
  have hw_y : w.2 ≤ H := by
    have : w.2 ≤ h3Height w := by
      unfold h3Height
      have : (‖w.1‖ ^ 2 + w.2 ^ 2) / w.2 + 1 / w.2 - w.2 = ‖w.1‖ ^ 2 / w.2 + 1 / w.2 := by
        field_simp [hwy.ne']; ring
      linarith [show 0 ≤ ‖w.1‖ ^ 2 / w.2 + 1 / w.2 by positivity]
    exact this.trans hhw
  have hw_z : ‖w.1‖ ≤ H := by
    have h1 : ‖w.1‖ ^ 2 / w.2 ≤ H := by
      unfold h3Height at hhw
      have : (‖w.1‖ ^ 2 + w.2 ^ 2) / w.2 + 1 / w.2 - ‖w.1‖ ^ 2 / w.2 = (w.2 ^ 2 + 1) / w.2 := by
        field_simp [hwy.ne']; ring
      linarith [show 0 ≤ (w.2 ^ 2 + 1) / w.2 by positivity]
    have h2 : ‖w.1‖ ^ 2 ≤ H ^ 2 := by
      have := (div_le_iff₀ hwy).mp h1; nlinarith [hw_y, hHpos]
    nlinarith [norm_nonneg w.1]
  set N : Matrix (Fin 2) (Fin 2) ℂ := if (bkAppendixSpinEmbedding a).val.trace = 2
    then (bkAppendixSpinEmbedding a).val - 1 else -(bkAppendixSpinEmbedding a).val - 1
  have hN : ∀ i j : Fin 2, ‖N i j‖ ≤ 4 := (bkGenNilpotent_norm_le a ha).2
  set c0 := N 0 0; set c1 := N 0 1; set c2 := N 1 0; set c3 := N 1 1
  let b : ℝ → ℂ := fun h => 1 + (h : ℂ) * (c2 * w.1 + c3)
  let den : ℝ → ℝ := fun h => (b h).re ^ 2 + (b h).im ^ 2 + h ^ 2 * ‖c2‖ ^ 2 * w.2 ^ 2
  let num : ℝ → ℂ := fun h =>
    (w.1 + (h : ℂ) * (c0 * w.1 + c1)) * star (b h) +
    (1 + (h : ℂ) * c0) * ((h : ℂ) * star c2) * ((w.2 : ℂ) ^ 2)
  have hpath_eq (h : ℝ) : bkH3Act (bkGeneratorMatrixPath a ha h) w = (num h / (den h : ℂ), w.2 / den h) := by
    have hA00 : (bkGeneratorMatrixPath a ha h) 0 0 = 1 + (h : ℂ) * c0 := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (h : ℂ) • N) 0 0 = _; simp [c0]
    have hA01 : (bkGeneratorMatrixPath a ha h) 0 1 = (h : ℂ) * c1 := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (h : ℂ) • N) 0 1 = _; simp [c1]
    have hA10 : (bkGeneratorMatrixPath a ha h) 1 0 = (h : ℂ) * c2 := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (h : ℂ) • N) 1 0 = _; simp [c2]
    have hA11 : (bkGeneratorMatrixPath a ha h) 1 1 = 1 + (h : ℂ) * c3 := by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (h : ℂ) • N) 1 1 = _; simp [c3]
    have hb_eq : (bkGeneratorMatrixPath a ha h) 1 0 * w.1 + (bkGeneratorMatrixPath a ha h) 1 1 = b h := by
      rw [hA10, hA11]; dsimp [b]; ring
    have ha_eq : (bkGeneratorMatrixPath a ha h) 0 0 * w.1 + (bkGeneratorMatrixPath a ha h) 0 1 =
        w.1 + (h : ℂ) * (c0 * w.1 + c1) := by
      rw [hA00, hA01]; ring
    have hden_eq : ‖(bkGeneratorMatrixPath a ha h) 1 0 * w.1 + (bkGeneratorMatrixPath a ha h) 1 1‖ ^ 2 +
        ‖(bkGeneratorMatrixPath a ha h) 1 0‖ ^ 2 * w.2 ^ 2 = den h := by
      rw [hb_eq, hA10, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, Complex.normSq_apply, sq, sq]; dsimp [den]; ring
    have hnum_eq : ((bkGeneratorMatrixPath a ha h) 0 0 * w.1 + (bkGeneratorMatrixPath a ha h) 0 1) *
          star ((bkGeneratorMatrixPath a ha h) 1 0 * w.1 + (bkGeneratorMatrixPath a ha h) 1 1) +
        (bkGeneratorMatrixPath a ha h) 0 0 * star ((bkGeneratorMatrixPath a ha h) 1 0) * ((w.2 : ℂ) ^ 2) =
        num h := by
      rw [ha_eq, hb_eq, hA00, hA10, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      dsimp [num]; ring
    unfold bkH3Act; dsimp only; rw [hden_eq, hnum_eq]
  have hb_d : HasDerivAt b (c2 * w.1 + c3) 0 := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (c2 * w.1 + c3)).const_add (1 : ℂ)
    simpa [b] using h1
  have hbre_d : HasDerivAt (fun h => (b h).re) (c2 * w.1 + c3).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hb_d
  have hbim_d : HasDerivAt (fun h => (b h).im) (c2 * w.1 + c3).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hb_d
  have hden_d : HasDerivAt den (2 * (c2 * w.1 + c3).re) 0 := by
    have h1 : HasDerivAt (fun h => (b h).re ^ 2) (2 * (b 0).re ^ (2 - 1) * (c2 * w.1 + c3).re) 0 := hbre_d.pow 2
    have h2 : HasDerivAt (fun h => (b h).im ^ 2) (2 * (b 0).im ^ (2 - 1) * (c2 * w.1 + c3).im) 0 := hbim_d.pow 2
    have h3 : HasDerivAt (fun h : ℝ => h ^ 2 * ‖c2‖ ^ 2 * w.2 ^ 2) 0 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (‖c2‖ ^ 2)).mul_const (w.2 ^ 2)
    have htot : HasDerivAt den (2 * (b 0).re ^ (2 - 1) * (c2 * w.1 + c3).re +
        2 * (b 0).im ^ (2 - 1) * (c2 * w.1 + c3).im + 0) 0 := (h1.fun_add h2).fun_add h3
    have hb0 : b 0 = 1 := by simp [b]
    convert htot using 1; simp [hb0]
  have hden0 : den 0 = 1 := by simp [den, b]
  have hy_d : HasDerivAt (fun h => w.2 / den h) (-2 * w.2 * (c2 * w.1 + c3).re) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) w.2).div hden_d (by rw [hden0]; norm_num)
    rw [hden0] at h1
    convert h1 using 1; ring
  have hstar_b_d : HasDerivAt (fun h => star (b h)) (star (c2 * w.1 + c3)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hb_d
  have hnum_d : HasDerivAt num
      ((c0 * w.1 + c1) + w.1 * star (c2 * w.1 + c3) + star c2 * ((w.2 : ℂ) ^ 2)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => w.1 + (h : ℂ) * (c0 * w.1 + c1)) (c0 * w.1 + c1) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (c0 * w.1 + c1)).const_add w.1
    have h2 : HasDerivAt (fun h : ℝ => (1 + (h : ℂ) * c0)) c0 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c0).const_add (1 : ℂ)
    have h3 : HasDerivAt (fun h : ℝ => (h : ℂ) * star c2) (star c2) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (star c2)
    have hprod1 := h1.mul hstar_b_d
    have hprod2 := (h2.mul h3).mul_const ((w.2 : ℂ) ^ 2)
    have htot := hprod1.add hprod2
    have hb0 : b 0 = 1 := by simp [b]
    convert htot using 1
    simp [hb0]
  have hnum0 : num 0 = w.1 := by simp [num, b]
  have hdenC_d : HasDerivAt (fun h : ℝ => (den h : ℂ)) ((2 * (c2 * w.1 + c3).re : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hden_d
  have hzc_d : HasDerivAt (fun h => num h / (den h : ℂ))
      (((c0 * w.1 + c1) + w.1 * star (c2 * w.1 + c3) + star c2 * ((w.2 : ℂ) ^ 2)) -
        w.1 * ((2 * (c2 * w.1 + c3).re : ℝ) : ℂ)) 0 := by
    have h1 := hnum_d.div hdenC_d (by rw [hden0]; simp)
    rw [hden0, hnum0] at h1
    convert h1 using 1; simp
  set dz : ℂ := ((c0 * w.1 + c1) + w.1 * star (c2 * w.1 + c3) + star c2 * ((w.2 : ℂ) ^ 2)) -
      w.1 * ((2 * (c2 * w.1 + c3).re : ℝ) : ℂ)
  set dy : ℝ := -2 * w.2 * (c2 * w.1 + c3).re
  have hv0_eq : v0 = (dz, dy) := by
    have hfun : (fun h : ℝ => bkH3Act (bkGeneratorMatrixPath a ha h) w) =
        fun h => (num h / (den h : ℂ), w.2 / den h) := funext hpath_eq
    dsimp [v0]; rw [hfun]; exact (HasDerivAt.prodMk hzc_d hy_d).deriv
  have hcw_le : ‖c2 * w.1 + c3‖ ≤ 4 * H + 4 := by
    calc ‖c2 * w.1 + c3‖ ≤ ‖c2 * w.1‖ + ‖c3‖ := norm_add_le _ _
      _ = ‖c2‖ * ‖w.1‖ + ‖c3‖ := by rw [norm_mul]
      _ ≤ 4 * H + 4 := add_le_add (mul_le_mul (hN 1 0) hw_z (norm_nonneg _) (by norm_num)) (hN 1 1)
  have hre_le : |(c2 * w.1 + c3).re| ≤ 4 * H + 4 :=
    (Complex.abs_re_le_norm _).trans hcw_le
  have hdz_eq : dz = c0 * w.1 + c1 - w.1 * (c2 * w.1 + c3) + star c2 * ((w.2 : ℂ) ^ 2) := by
    dsimp [dz]
    have hconj : star (c2 * w.1 + c3) - ((2 * (c2 * w.1 + c3).re : ℝ) : ℂ) = -(c2 * w.1 + c3) := by
      apply Complex.ext <;> simp <;> ring
    rw [Complex.star_def, Complex.add_re] at hconj
    linear_combination w.1 * hconj
  have hdz_le : ‖dz‖ ≤ 16 * H ^ 2 := by
    rw [hdz_eq]
    have h1 : ‖c0 * w.1 + c1‖ ≤ 4 * H + 4 := by
      calc ‖c0 * w.1 + c1‖ ≤ ‖c0 * w.1‖ + ‖c1‖ := norm_add_le _ _
        _ = ‖c0‖ * ‖w.1‖ + ‖c1‖ := by rw [norm_mul]
        _ ≤ 4 * H + 4 := add_le_add (mul_le_mul (hN 0 0) hw_z (norm_nonneg _) (by norm_num)) (hN 0 1)
    have h2 : ‖w.1 * (c2 * w.1 + c3)‖ ≤ H * (4 * H + 4) := by
      rw [norm_mul]; exact mul_le_mul hw_z hcw_le (norm_nonneg _) hHpos.le
    have h3 : ‖star c2 * ((w.2 : ℂ) ^ 2)‖ ≤ 4 * H ^ 2 := by
      rw [norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_of_nonneg hwy.le]
      exact mul_le_mul (hN 1 0) (pow_le_pow_left₀ hwy.le hw_y 2) (sq_nonneg _) (by norm_num)
    have htri : ‖c0 * w.1 + c1 - w.1 * (c2 * w.1 + c3) + star c2 * ((w.2 : ℂ) ^ 2)‖ ≤
        ‖c0 * w.1 + c1‖ + ‖w.1 * (c2 * w.1 + c3)‖ + ‖star c2 * ((w.2 : ℂ) ^ 2)‖ := by
      calc _ ≤ ‖c0 * w.1 + c1 - w.1 * (c2 * w.1 + c3)‖ + ‖star c2 * ((w.2 : ℂ) ^ 2)‖ := norm_add_le _ _
        _ ≤ (‖c0 * w.1 + c1‖ + ‖w.1 * (c2 * w.1 + c3)‖) + _ := add_le_add (norm_sub_le _ _) le_rfl
    nlinarith
  have hdz_div : ‖dz‖ ≤ 16 * H ^ 3 * w.2 := by
    have hmul : 1 ≤ H * w.2 := by
      have := (div_le_iff₀ hwy).mp hw_inv; linarith
    calc ‖dz‖ ≤ 16 * H ^ 2 := hdz_le
      _ ≤ 16 * H ^ 2 * (H * w.2) := le_mul_of_one_le_right (by positivity) hmul
      _ = 16 * H ^ 3 * w.2 := by ring
  have hdy_le : |dy| ≤ 12 * H * w.2 := by
    dsimp [dy]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hwy]
    have hre' : |(c2 * w.1).re + c3.re| ≤ 4 * H + 4 := by simpa using hre_le
    nlinarith
  rw [hv0_eq, Fin.sum_univ_three]
  simp only [bkH3VelocityCoord, Fin.isValue, ite_true, ite_false,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hsqz : dz.re ^ 2 + dz.im ^ 2 = ‖dz‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq1 : ‖dz‖ ^ 2 ≤ (16 * H ^ 3 * w.2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdz_div 2
  have hsq2 : dy ^ 2 ≤ (12 * H * w.2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy_le 2
  have hH3 : H ≤ H ^ 3 := by nlinarith
  have h12 : (12 * H * w.2) ^ 2 ≤ (12 * H ^ 3 * w.2) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  rw [hsqz]
  nlinarith

theorem bkGeneratorPath_speed_explicit {T : ℝ} (hT2 : 2 ≤ T) {K : Set BKH3Coordinates}
    (hKsub : K ⊆ bkH3) (hK : ∀ z ∈ K, h3Height z ≤ T) :
    bkHasGenSpeed K (20 * (100 * T) ^ 3) := by
  intro a ha s hs z hz
  have hzb : z ∈ bkH3 := hKsub hz
  let w := bkH3Act (bkGeneratorMatrixPath a.val ha s) z
  have hw : w ∈ bkH3 := bkH3Act_mem _ hzb
  have hwp : w ∈ bkGeneratorTube K :=
    mem_iUnion.mpr ⟨⟨a.val, ha⟩, (s, z), ⟨hs, hz⟩, rfl⟩
  have hhw : h3Height w ≤ 100 * T := bkGeneratorTube_height_le hKsub hK hwp
  have hshift : (fun v : ℝ => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) =
      fun v => bkH3Act (bkGeneratorMatrixPath a.val ha (v - s)) w := by
    funext v
    have h1 : v = s + (v - s) := by ring
    conv_lhs => rw [h1]
    rw [bkGeneratorMatrixPath_add a.val ha s (v - s), bkH3Act_mul _ _ hzb]
  have hderiv_eq : deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s =
      deriv (fun h => bkH3Act (bkGeneratorMatrixPath a.val ha h) w) 0 := by
    rw [hshift]
    have hcomp := deriv_comp_sub_const (f := fun h => bkH3Act (bkGeneratorMatrixPath a.val ha h) w) s s
    simpa [sub_self] using hcomp
  rw [hderiv_eq]
  exact bkGeneratorPath_deriv_zero_bound a.val ha hw (by linarith) hhw

/-! ### Section 4: Explicit level-1 base gap and uniform cover gap `scalarExplicitGap` -/

/-- Concrete positive rational lower bound on the uniform Apollonian spectral gap (BK (4.6)). -/
def scalarExplicitGap : ℚ := (1 / 3 : ℚ) ^ 11234000

theorem scalarExplicitGap_pos : (0 : ℚ) < scalarExplicitGap := by
  unfold scalarExplicitGap; positivity

private theorem orbit_overlap_cast_le (m : ℕ) :
    ((3 ^ m + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := m)]

private theorem exp_le_three_pow {x : ℝ} {n : ℕ} (hx : x ≤ (n : ℝ)) :
    Real.exp x ≤ (3 : ℝ) ^ n := by
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp x ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr hx
    _ = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le he3 n

private theorem bkH3_height_box_max_height {T : ℝ} (hT2 : 2 ≤ T) {z : BKH3Coordinates}
    (hz : z ∈ (bkH3HeightBox T hT2).toSet) : h3Height z ≤ 4 * T ^ 3 := by
  have hTpos : 0 < T := by linarith
  have hy_pos : 0 < z.2 := (bkH3HeightBox T hT2).subset_bkH3 hz
  dsimp only [BKH3Box.toSet, bkH3HeightBox] at hz
  have hy : 1 / T ≤ z.2 := hz.2.2.1
  have hy_le : z.2 ≤ T := hz.2.2.2
  have hx1 : z.1.re ^ 2 ≤ T ^ 2 := by nlinarith [hz.1.1, hz.1.2]
  have hx2 : z.1.im ^ 2 ≤ T ^ 2 := by nlinarith [hz.2.1.1, hz.2.1.2]
  have hinv : 1 / z.2 ≤ T := by
    rw [div_le_iff₀ hy_pos]
    have := (div_le_iff₀ hTpos).mp hy
    linarith
  have hnorm : ‖z.1‖ ^ 2 ≤ 2 * T ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
  unfold h3Height
  have h1 : (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 ≤ 3 * T ^ 3 := by
    rw [div_le_iff₀ hy_pos]
    have hnum : ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 3 * T ^ 2 := by nlinarith
    have hmul : 1 ≤ T * z.2 := by have := (div_le_iff₀ hTpos).mp hy; linarith
    calc ‖z.1‖ ^ 2 + z.2 ^ 2 ≤ 3 * T ^ 2 := hnum
      _ ≤ 3 * T ^ 2 * (T * z.2) := le_mul_of_one_le_right (by positivity) hmul
      _ = 3 * T ^ 3 * z.2 := by ring
  nlinarith

private theorem bkShiftConst_exp_ge_two {R : ℝ} (hR : 1 ≤ R) :
    2 ≤ Real.exp (18 * R + bkShiftConst + 1) := by
  have hz0 : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := show (0 : ℝ) < 1 by norm_num
  have hht0 : h3Height ((0 : ℂ), (1 : ℝ)) ≤ Real.exp 1 := by
    unfold h3Height; norm_num; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hex1 : bkH3Exhaustion 1 ((0 : ℂ), (1 : ℝ)) ≠ 0 := by
    rw [bkH3Exhaustion_eq_one_of_height le_rfl hz0 hht0]; norm_num
  obtain ⟨g, hg⟩ := bkH3Exhaustion_support_orbit le_rfl hz0 hex1
  have h2 : 2 ≤ Real.exp (18 * 1 + bkShiftConst + 1) :=
    (h3Height_ge_two (bkH3Act_mem g.val hz0)).trans hg
  exact h2.trans (Real.exp_le_exp.mpr (by linarith))

theorem bkH3_level_one_base_gap_explicit {δ : ℝ} (hδ1 : (101 / 100 : ℝ) ≤ δ) (hδ2 : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) (c₀ • psPoissonIntegral δ ν))
    (hφNorm : bkH3ScalarProduct (h3BaseDomain 1) (c₀ • psPoissonIntegral δ ν) (c₀ • psPoissonIntegral δ ν) = 1) :
    let D₀ := h3BaseDomain 1
    let φ := c₀ • psPoissonIntegral δ ν
    ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
      bkH3Invariant (bkAppendixH3Subgroup 1) f →
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₀ → IntegrableOn (bkH3EnergyDensity f) D₀ →
      bkH3ScalarProduct D₀ f φ = 0 →
      (δ * (2 - δ) + (scalarExplicitGap : ℝ)) * bkH3ScalarProduct D₀ f f ≤
        ∫ z in D₀, bkH3EnergyDensity f z := by
  intro D₀ φ
  have hD₀ := h3BaseDomain_fundamental 1
  have hδ0 : 0 < δ := by linarith
  have hφ : ContDiffOn ℝ ∞ φ bkH3 := contDiffOn_const.smul (ps_poisson_integral_smooth δ ν)
  have hφPos : ∀ z ∈ bkH3, 0 < φ z := fun z hz =>
    mul_pos hc₀ (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero ν) hz)
  have hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z := fun z hz => by
    unfold φ
    rw [h3_laplace_smul, ps_poisson_integral_laplace δ ν hz, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hφInt₀ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₀ := by
    by_contra hni; unfold bkH3ScalarProduct at hφNorm; rw [integral_undef hni] at hφNorm; norm_num at hφNorm
  have hgap_end : (1 / 10000 : ℝ) ≤ 1 - δ * (2 - δ) := by
    have : 1 - δ * (2 - δ) = (δ - 1) ^ 2 := by ring
    rw [this]; nlinarith
  have hgap_lt : δ * (2 - δ) < 1 := by linarith
  let T₁ : ℝ := Real.exp (18 * 8000 + bkShiftConst + 1)
  have hT₁_ge : 2 ≤ T₁ := bkShiftConst_exp_ge_two (by norm_num)
  have hT₁_le : T₁ ≤ (3 : ℝ) ^ 144022 := by
    apply exp_le_three_pow
    have := bkShiftConst_le_21; norm_num; linarith
  obtain ⟨hK₁m, hK₁sub, hIms_D0⟩ :=
    bkH3_level_q_ims_end_bound_explicit δ hφ hφInv hφPos hφEigen 1 8000 (by norm_num) D₀ hD₀
  let K₁ : Set BKH3Coordinates := {z ∈ D₀ | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T₁}
  have hK₁_eq : K₁ = {z ∈ D₀ | h3Height z ≤ T₁} := by
    ext z
    refine ⟨fun ⟨hzD, g, hg⟩ => ⟨hzD, le_trans ?_ hg⟩,
      fun ⟨hzD, hh⟩ => ⟨hzD, 1, by change h3Height (bkH3Act 1 z) ≤ T₁; rwa [bkH3Act_one hzD.1]⟩⟩
    rcases Prod.Lex.toLex_le_toLex.mp (hzD.2 g) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have htail : (∫ z in D₀ \ K₁, φ z * φ z / z.2 ^ 3) < 1 / 4 :=
    bkH3_eigen_tail_lt_quarter hδ1 hδ2 hφ hφInv hφPos hφNorm hφEigen
  let B₁ : BKH3Box := bkH3HeightBox T₁ hT₁_ge
  let H₁ : ℝ := 4 * T₁ ^ 3
  have hH₁_pos : 0 < H₁ := by positivity
  let m_φ : ℝ := c₀ / H₁ ^ 2
  let M_φ : ℝ := c₀ * H₁ ^ 2
  have hm_pos : 0 < m_φ := by positivity
  have hM_ge : m_φ ≤ M_φ := by
    dsimp [m_φ, M_φ]; rw [div_le_iff₀ (sq_pos_of_pos hH₁_pos)]
    have hT1_3 : 1 ≤ T₁ ^ 3 := one_le_pow₀ (by linarith)
    have hH₁_1 : 1 ≤ H₁ := by dsimp [H₁]; linarith
    have : 1 ≤ H₁ ^ 4 := one_le_pow₀ hH₁_1
    nlinarith [show H₁ ^ 2 * H₁ ^ 2 = H₁ ^ 4 by ring]
  have hbounds : ∀ z ∈ B₁.toSet, m_φ ≤ φ z ∧ φ z ≤ M_φ := fun z hz => by
    have hps := ps_poisson_harnack_bounds hδ0 hδ2.le ν (B₁.subset_bkH3 hz) (bkH3_height_box_max_height hT₁_ge hz)
    simp only [φ, Pi.smul_apply, smul_eq_mul, m_φ, M_φ]
    constructor
    · rw [show c₀ / H₁ ^ 2 = c₀ * (1 / H₁ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hps.1 hc₀.le
    · exact mul_le_mul_of_nonneg_left hps.2 hc₀.le
  let c_B : ℝ := B₁.weightedPoincareConst m_φ M_φ
  have hcB_pos : 0 < c_B := B₁.weightedPoincareConst_pos hm_pos (lt_of_lt_of_le hm_pos hM_ge)
  have hcB_le : c_B ≤ (3 : ℝ) ^ (30 * 144022 + 13) := by
    have hratio : M_φ / m_φ = H₁ ^ 4 := by
      dsimp [m_φ, M_φ]; field_simp [hc₀.ne', hH₁_pos.ne']
    have hdiam : B₁.diamSq ≤ 9 * T₁ ^ 2 := by
      unfold BKH3Box.diamSq BKH3Box.len₁ BKH3Box.len₂ BKH3Box.len₃; dsimp [B₁, bkH3HeightBox]
      have h1 : 0 < 1 / T₁ := by positivity
      have h2 : (T₁ - 1 / T₁) ^ 2 ≤ T₁ ^ 2 := by nlinarith [show 1 / T₁ ≤ T₁ by rw [div_le_iff₀ (by linarith)]; nlinarith]
      nlinarith
    have hba : B₁.b₃ / B₁.a₃ ^ 3 = T₁ ^ 4 := by
      dsimp [B₁, bkH3HeightBox]; field_simp [(by linarith : T₁ ≠ 0)]
    have hcB_eq : c_B = H₁ ^ 8 * ((3 / 2) * T₁ ^ 4 * B₁.diamSq) := by
      unfold c_B BKH3Box.weightedPoincareConst; rw [hratio, hba]; ring
    rw [hcB_eq]
    have hT_pow : T₁ ^ 30 ≤ ((3 : ℝ) ^ 144022) ^ 30 := pow_le_pow_left₀ (by linarith) hT₁_le 30
    calc H₁ ^ 8 * ((3 / 2) * T₁ ^ 4 * B₁.diamSq)
        ≤ (4 * T₁ ^ 3) ^ 8 * ((3 / 2) * T₁ ^ 4 * (9 * T₁ ^ 2)) := by gcongr
      _ = ((27 / 2) * 4 ^ 8) * T₁ ^ 30 := by ring
      _ ≤ (3 : ℝ) ^ 13 * ((3 : ℝ) ^ 144022) ^ 30 := by
            exact mul_le_mul (by norm_num) hT_pow (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (30 * 144022 + 13) := by rw [← pow_mul, ← pow_add]
  let M_orb : ℕ := 3 ^ (48 * 144022 + 32)
  have hM_orb : ∀ {z : BKH3Coordinates}, z ∈ bkH3 → ∀ F : Finset (bkAppendixH3Subgroup 1),
      (∀ g ∈ F, bkH3Act g.val z ∈ B₁.toSet) → F.card ≤ M_orb := by
    intro z hz F hF
    have hsub : F ⊆ (h3Height_finite hz H₁).toFinset := fun g hg =>
      (Set.Finite.mem_toFinset _).mpr (bkH3_height_box_max_height hT₁_ge (hF g hg))
    have hH₁_2 : 2 ≤ H₁ := by
      have hT1_3 : 1 ≤ T₁ ^ 3 := one_le_pow₀ (by linarith)
      dsimp [H₁]; linarith
    have hcard_R : (F.card : ℝ) ≤ (5 * H₁ ^ 2) ^ 8 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (bkH3_orbit_card_le hz hH₁_2)
    have hle_R : (5 * H₁ ^ 2) ^ 8 ≤ (M_orb : ℝ) := by
      have hT6 : T₁ ^ 48 ≤ ((3 : ℝ) ^ 144022) ^ 48 := pow_le_pow_left₀ (by linarith) hT₁_le 48
      calc (5 * H₁ ^ 2) ^ 8 = 80 ^ 8 * T₁ ^ 48 := by dsimp [H₁]; ring
        _ ≤ (3 : ℝ) ^ 32 * ((3 : ℝ) ^ 144022) ^ 48 := by
              exact mul_le_mul (by norm_num) hT6 (by positivity) (by positivity)
        _ = (M_orb : ℝ) := by
          rw [← pow_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    exact Nat.cast_le.mp (hcard_R.trans hle_R)
  have hMov : ∀ {H : BKH3Coordinates → ℝ}, ContinuousOn H bkH3 → (∀ z ∈ bkH3, 0 ≤ H z) →
      bkH3Invariant (bkAppendixH3Subgroup 1) H → IntegrableOn (fun z => H z / z.2 ^ 3) D₀ →
      (∫ z in B₁.toSet, H z / z.2 ^ 3) ≤ ((M_orb + 1 : ℕ) : ℝ) * ∫ z in D₀, H z / z.2 ^ 3 :=
    fun h1 h2 h3 h4 => bkH3_compact_integral_le_overlap_of_bound B₁.isCompact B₁.subset_bkH3 M_orb hM_orb hD₀ h1 h2 h3 h4
  have hMov_le : ((M_orb + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (48 * 144022 + 33) :=
    orbit_overlap_cast_le (48 * 144022 + 32)
  have hcK_le : c_B * ((M_orb + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (78 * 144022 + 46) := by
    calc c_B * ((M_orb + 1 : ℕ) : ℝ)
        ≤ (3 : ℝ) ^ (30 * 144022 + 13) * (3 : ℝ) ^ (48 * 144022 + 33) :=
          mul_le_mul hcB_le hMov_le (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (78 * 144022 + 46) := by rw [← pow_add]
  have hε_small : (1024 : ℝ) / 8000 ^ 2 < (3 / 4) * (1 - δ * (2 - δ)) := by linarith only [hgap_end]
  obtain ⟨_, hgap_D0⟩ := bkH3_gap_of_ims_and_var (c_K := c_B * ((M_orb + 1 : ℕ) : ℝ))
    hD₀.1 hD₀.2.1 hK₁m hK₁sub hφPos hφInt₀ hφNorm hgap_lt (by positivity)
    (mul_nonneg hcB_pos.le (Nat.cast_nonneg _)) htail hε_small
  let W_K := ∫ z in K₁, φ z ^ 2 / z.2 ^ 3
  let γ := (1 - δ * (2 - δ)) - (1024 / 8000 ^ 2) / W_K
  let c_K := c_B * ((M_orb + 1 : ℕ) : ℝ)
  let η₁ := W_K * γ / (c_K * W_K * γ + 1 + (1024 / 8000 ^ 2) * c_K)
  have hWK_sum : W_K + (∫ z in D₀ \ K₁, φ z * φ z / z.2 ^ 3) = 1 := by
    rw [show W_K = ∫ z in K₁, φ z * φ z / z.2 ^ 3 by dsimp [W_K]; congr 1; funext z; ring,
      ← setIntegral_union disjoint_sdiff_self_right (hD₀.1.diff hK₁m) (hφInt₀.mono_set hK₁sub) (hφInt₀.mono_set sdiff_subset),
      union_sdiff_cancel hK₁sub]; exact hφNorm
  have hWK_gt : (3 / 4 : ℝ) < W_K := by linarith only [hWK_sum, htail]
  have hWK_le1 : W_K ≤ 1 := by
    have : 0 ≤ ∫ z in D₀ \ K₁, φ z * φ z / z.2 ^ 3 :=
      setIntegral_nonneg (hD₀.1.diff hK₁m) fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1) 3).le
    linarith only [this, hWK_sum]
  have hWK_pos : 0 < W_K := by linarith only [hWK_gt]
  have hγ_ge : (1 / 20000 : ℝ) ≤ γ := by
    have hdiv : (1024 / 8000 ^ 2 : ℝ) / W_K ≤ (1024 / 8000 ^ 2) / (3 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hWK_gt.le
    dsimp [γ]; linarith only [hgap_end, hdiv]
  have hγ_le1 : γ ≤ 1 := by
    have h1 : 0 ≤ δ * (2 - δ) := mul_nonneg hδ0.le (sub_nonneg.mpr hδ2.le)
    have h2 : 0 ≤ (1024 / 8000 ^ 2 : ℝ) / W_K := by positivity
    dsimp [γ]; linarith only [h1,h2]
  have hη₁_ge : (scalarExplicitGap : ℝ) ≤ η₁ := by
    have hnum_ge : ((3 : ℝ) ^ 11)⁻¹ ≤ W_K * γ := by
      have h0 : ((3 : ℝ) ^ 11)⁻¹ ≤ (3 / 4) * (1 / 20000) := by norm_num
      have h1 : (3 / 4 : ℝ) * (1 / 20000) ≤ W_K * γ := mul_le_mul hWK_gt.le hγ_ge (by norm_num) hWK_pos.le
      exact h0.trans h1
    have hcK_ge1 : (0 : ℝ) ≤ c_K := by positivity
    have hden_le : c_K * W_K * γ + 1 + (1024 / 8000 ^ 2) * c_K ≤ (3 : ℝ) ^ (78 * 144022 + 47) := by
      have h1 : c_K * W_K * γ ≤ c_K := by
        rw [mul_assoc]
        exact mul_le_of_le_one_right hcK_ge1 ((mul_le_of_le_one_right hWK_pos.le hγ_le1).trans hWK_le1)
      have h2 : (1024 / 8000 ^ 2 : ℝ) * c_K ≤ c_K := mul_le_of_le_one_left hcK_ge1 (by norm_num)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (78 * 144022 + 46) := one_le_pow₀ (by norm_num)
      have hcK' : c_K ≤ (3 : ℝ) ^ (78 * 144022 + 46) := hcK_le
      calc c_K * W_K * γ + 1 + (1024 / 8000 ^ 2) * c_K
          ≤ c_K + (3 : ℝ) ^ (78 * 144022 + 46) + c_K := add_le_add (add_le_add h1 h3) h2
        _ ≤ (3 : ℝ) ^ (78 * 144022 + 46) * 3 := by
              refine (add_le_add (add_le_add hcK' le_rfl) hcK').trans_eq ?_
              exact (show ∀ x : ℝ, x + x + x = x * 3 from fun x => by ring) _
        _ = (3 : ℝ) ^ (78 * 144022 + 47) := by rw [← pow_succ]
    have hden_pos : 0 < c_K * W_K * γ + 1 + (1024 / 8000 ^ 2) * c_K := by positivity
    have hcast : (scalarExplicitGap : ℝ) = ((3 : ℝ) ^ 11234000)⁻¹ := by
      unfold scalarExplicitGap; push_cast; rw [one_div, inv_pow]
    rw [hcast]
    calc ((3 : ℝ) ^ 11234000)⁻¹
        ≤ ((3 : ℝ) ^ (78 * 144022 + 58))⁻¹ := inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by norm_num : 78 * 144022 + 58 ≤ 11234000))
      _ = ((3 : ℝ) ^ 11)⁻¹ / (3 : ℝ) ^ (78 * 144022 + 47) := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_add]
      _ ≤ W_K * γ / (c_K * W_K * γ + 1 + (1024 / 8000 ^ 2) * c_K) :=
            div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
  intro f hf hfInv hfL2₀ hfEn₀ horth₀
  have hfφInt₀ : IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₀ :=
    ((hfL2₀.add hφInt₀).const_mul (1 / 2)).mono'
      ((((hf.continuousOn.mul hφ.continuousOn).div (continuous_snd.pow 3).continuousOn
        fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hD₀.2.1).aestronglyMeasurable hD₀.1)
      (by filter_upwards [ae_restrict_mem hD₀.1] with z hz
          have hy3 : 0 < z.2 ^ 3 := pow_pos (hD₀.2.1 hz) 3
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hy3]; dsimp only [Pi.add_apply]
          have := div_le_div_of_nonneg_right
            (abs_le.mpr ⟨by nlinarith only [sq_nonneg (f z + φ z)], by nlinarith only [sq_nonneg (f z - φ z)]⟩ :
              |f z * φ z| ≤ (1 / 2) * (f z * f z + φ z * φ z)) hy3.le
          linarith [show (1 / 2) * (f z * f z + φ z * φ z) / z.2 ^ 3 =
            (1 / 2) * (f z * f z / z.2 ^ 3 + φ z * φ z / z.2 ^ 3) by ring])
  have hvar := bkH3_level_one_box_var_bound hT₁_ge hcB_pos hφ hφInv hφPos hφEigen hφInt₀ hK₁m hK₁sub
    (fun z hz => by have hzK : z ∈ K₁ := hz; rw [hK₁_eq] at hzK; exact h3Height_sublevel_subset_box hT₁_ge ⟨hD₀.2.1 hzK.1, hzK.2⟩)
    hWK_pos
    (fun u hu => poincare_3d_box_weighted B₁ (hφ.continuousOn.mono B₁.subset_bkH3) hu hm_pos hbounds)
    (fun h1 h2 h3 h4 => hMov h1 h2 h3 h4)
    hf hfInv hfL2₀ hfEn₀ hfφInt₀
  have hmain := hgap_D0 f hfL2₀ hfφInt₀ horth₀ (hIms_D0 f hf hfInv hfL2₀ hfEn₀) hvar
  have hMnn : 0 ≤ bkH3ScalarProduct D₀ f f :=
    setIntegral_nonneg hD₀.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz) 3).le
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hη₁_ge) hMnn).trans hmain

private theorem varjuExplicitGap_ge : ((3 : ℝ) ^ 220)⁻¹ ≤ (varjuExplicitGap : ℝ) := by
  have h1 : (1 : ℚ) / (3 ^ 220 : ℚ) ≤ varjuExplicitGap := by
    unfold varjuExplicitGap varjuRealExplicitGap sl2BrooksExplicitGap
    norm_num
  have h2 : (((1 : ℚ) / (3 ^ 220 : ℚ) : ℚ) : ℝ) ≤ (varjuExplicitGap : ℝ) := by exact_mod_cast h1
  simpa [one_div] using h2

/-- Effective uniform spectral gap transfer for all congruence covers `bkAppendixH3Subgroup q`
with concrete positive rational gap `scalarExplicitGap`. -/
theorem bk_apollonian_combinatorial_to_geometric_effective
    {δ : ℝ} (hδ1 : (101 / 100 : ℝ) ≤ δ) (hδ2 : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) (c₀ • psPoissonIntegral δ ν))
    (hφNorm : bkH3ScalarProduct (h3BaseDomain 1) (c₀ • psPoissonIntegral δ ν) (c₀ • psPoissonIntegral δ ν) = 1) :
    let φ := c₀ • psPoissonIntegral δ ν
    ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D →
      bkScalarGroundGap q D φ (δ * (2 - δ) + (scalarExplicitGap : ℝ)) := by
  intro φ
  let D₀ := h3BaseDomain 1
  have hD₀ := h3BaseDomain_fundamental 1
  have hδ0 : 0 < δ := by linarith
  have hφ : ContDiffOn ℝ ∞ φ bkH3 := contDiffOn_const.smul (ps_poisson_integral_smooth δ ν)
  have hφPos : ∀ z ∈ bkH3, 0 < φ z := fun z hz =>
    mul_pos hc₀ (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero ν) hz)
  have hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z := fun z hz => by
    unfold φ
    rw [h3_laplace_smul, ps_poisson_integral_laplace δ ν hz, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have hφInt₀ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₀ := by
    by_contra hni; unfold bkH3ScalarProduct at hφNorm; rw [integral_undef hni] at hφNorm; norm_num at hφNorm
  have hbase := bkH3_level_one_base_gap_explicit hδ1 hδ2 ν hc₀ hφInv hφNorm
  have hgap_end : (1 / 10000 : ℝ) ≤ 1 - δ * (2 - δ) := by
    have : 1 - δ * (2 - δ) = (δ - 1) ^ 2 := by ring
    rw [this]; nlinarith
  have hgap_pos : 0 < 1 - δ * (2 - δ) := by linarith
  -- Cover-uniform core concentration at R₀ = 6400
  let T₀ : ℝ := Real.exp (18 * 6400 + bkShiftConst + 1)
  have hT₀_ge : 2 ≤ T₀ := bkShiftConst_exp_ge_two (by norm_num)
  have hT₀_le : T₀ ≤ (3 : ℝ) ^ 115222 := by
    apply exp_le_three_pow
    have := bkShiftConst_le_21; norm_num; linarith
  let K_core : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ h3Height z ≤ T₀}
  have hKc : IsCompact K_core := h3Height_sublevel_compact T₀
  have hKsub : K_core ⊆ bkH3 := fun _ h => h.1
  have hKne : K_core.Nonempty :=
    ⟨(0, 1), show (0 : ℝ) < 1 by norm_num, by unfold h3Height; norm_num; linarith⟩
  let η₀ : ℝ := (1 - δ * (2 - δ)) / 4
  have hη₀_ge : (scalarExplicitGap : ℝ) ≤ η₀ := by
    have hcast : (scalarExplicitGap : ℝ) = ((3 : ℝ) ^ 11234000)⁻¹ := by
      unfold scalarExplicitGap; push_cast; rw [one_div, inv_pow]
    rw [hcast]
    have h1 : ((3 : ℝ) ^ 11234000)⁻¹ ≤ ((3 : ℝ) ^ 10)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 11234000))
    have h2 : ((3 : ℝ) ^ 10)⁻¹ ≤ (1 / 40000 : ℝ) := by norm_num
    exact (h1.trans h2).trans (by dsimp [η₀]; linarith only [hgap_end])
  -- Explicit tube bounds
  let H_tube : ℝ := 100 * T₀
  have hH_tube_pos : 0 < H_tube := by positivity
  let M_K : ℝ := (c₀ * T₀ ^ 2) ^ 2
  have hMK_pos : 0 < M_K := by positivity
  have hMK_ge : ∀ z ∈ K_core, φ z ^ 2 ≤ M_K := fun z hz => by
    have hps := (ps_poisson_harnack_bounds hδ0 hδ2.le ν hz.1 hz.2).2
    have hφ_le : φ z ≤ c₀ * T₀ ^ 2 := mul_le_mul_of_nonneg_left hps hc₀.le
    exact pow_le_pow_left₀ (hφPos z hz.1).le hφ_le 2
  let m_tube : ℝ := (c₀ / H_tube ^ 2) ^ 2
  have hm_tube_pos : 0 < m_tube := by positivity
  have hm_tube_le : ∀ p ∈ bkGeneratorTube K_core, m_tube ≤ φ p ^ 2 := fun p hp => by
    have hpb := bkGeneratorTube_subset hKsub hp
    have hht := bkGeneratorTube_height_le hKsub (fun _ h => h.2) hp
    have hps := (ps_poisson_harnack_bounds hδ0 hδ2.le ν hpb hht).1
    have hφ_ge : c₀ / H_tube ^ 2 ≤ φ p := by
      rw [show c₀ / H_tube ^ 2 = c₀ * (1 / H_tube ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left hps hc₀.le
    exact pow_le_pow_left₀ (by positivity) hφ_ge 2
  let L : ℝ := 20 * H_tube ^ 3
  have hspeed : bkHasGenSpeed K_core L := bkGeneratorPath_speed_explicit hT₀_ge hKsub fun _ h => h.2
  let M_orb : ℕ := 3 ^ (16 * 115222 + 80)
  have hM_orb : ∀ {z : BKH3Coordinates}, z ∈ bkH3 → ∀ F : Finset (bkAppendixH3Subgroup 1),
      (∀ g ∈ F, bkH3Act g.val z ∈ bkGeneratorTube K_core) → F.card ≤ M_orb := by
    intro z hz F hF
    have hsub : F ⊆ (h3Height_finite hz H_tube).toFinset := fun g hg =>
      (Set.Finite.mem_toFinset _).mpr (bkGeneratorTube_height_le hKsub (fun _ h => h.2) (hF g hg))
    have hcard_R : (F.card : ℝ) ≤ (5 * H_tube ^ 2) ^ 8 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (bkH3_orbit_card_le hz (by dsimp [H_tube]; linarith))
    have hle_R : (5 * H_tube ^ 2) ^ 8 ≤ (M_orb : ℝ) := by
      have hT16 : T₀ ^ 16 ≤ ((3 : ℝ) ^ 115222) ^ 16 := pow_le_pow_left₀ (by linarith) hT₀_le 16
      calc (5 * H_tube ^ 2) ^ 8 = (5 * 100 ^ 2) ^ 8 * T₀ ^ 16 := by dsimp [H_tube]; ring
        _ ≤ (3 : ℝ) ^ 80 * ((3 : ℝ) ^ 115222) ^ 16 := by
              exact mul_le_mul (by norm_num) hT16 (by positivity) (by positivity)
        _ = (M_orb : ℝ) := by
          rw [← pow_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat]
    exact Nat.cast_le.mp (hcard_R.trans hle_R)
  have hMov : bkHasTubeOverlap D₀ K_core (M_orb + 1) :=
    bkH3_compact_integral_le_overlap_of_bound (bkGeneratorTube_isCompact hKc hKsub)
      (bkGeneratorTube_subset hKsub) M_orb hM_orb hD₀
  let ε : ℝ := (varjuExplicitGap : ℝ)
  have hε : 0 < ε := by dsimp [ε]; exact_mod_cast varjuExplicitGap_pos
  let C_perp : ℝ := 2 * M_K * L ^ 2 * ((M_orb + 1 : ℕ) : ℝ) / (ε * m_tube)
  have hC_perp_pos : 0 < C_perp := by positivity
  have hC_perp_le : C_perp ≤ (3 : ℝ) ^ (30 * 115222 + 358) := by
    have hratio : M_K / m_tube = 100 ^ 4 * T₀ ^ 8 := by
      dsimp [M_K, m_tube, H_tube]; field_simp [hc₀.ne', (by linarith : T₀ ≠ 0)]
    have hL2 : L ^ 2 = (20 ^ 2 * 100 ^ 6) * T₀ ^ 6 := by dsimp [L, H_tube]; ring
    have hMov_le : ((M_orb + 1 : ℕ) : ℝ) ≤ (3 : ℝ) ^ (16 * 115222 + 81) :=
      orbit_overlap_cast_le (16 * 115222 + 80)
    have hinv_ε : ε⁻¹ ≤ (3 : ℝ) ^ 220 := by
      rw [← inv_inv ((3 : ℝ) ^ 220)]
      exact inv_anti₀ (by positivity) varjuExplicitGap_ge
    have hEq : C_perp = (2 * (M_K / m_tube) * L ^ 2) * ((M_orb + 1 : ℕ) : ℝ) * ε⁻¹ := by
      dsimp [C_perp]; field_simp [hε.ne', hm_tube_pos.ne']
    rw [hEq, hratio, hL2]
    have hT14 : T₀ ^ 14 ≤ ((3 : ℝ) ^ 115222) ^ 14 := pow_le_pow_left₀ (by linarith) hT₀_le 14
    have hfront : 2 * (100 ^ 4 * T₀ ^ 8) * ((20 ^ 2 * 100 ^ 6) * T₀ ^ 6) ≤ (3 : ℝ) ^ (14 * 115222 + 57) := by
      calc 2 * (100 ^ 4 * T₀ ^ 8) * ((20 ^ 2 * 100 ^ 6) * T₀ ^ 6)
          = (800 * 100 ^ 10) * T₀ ^ 14 := by ring
        _ ≤ (3 : ℝ) ^ 57 * ((3 : ℝ) ^ 115222) ^ 14 :=
            mul_le_mul (by norm_num) hT14 (by positivity) (by positivity)
        _ = (3 : ℝ) ^ (14 * 115222 + 57) := by rw [← pow_mul, ← pow_add]
    calc (2 * (100 ^ 4 * T₀ ^ 8) * ((20 ^ 2 * 100 ^ 6) * T₀ ^ 6)) * ((M_orb + 1 : ℕ) : ℝ) * ε⁻¹
        ≤ (3 : ℝ) ^ (14 * 115222 + 57) * (3 : ℝ) ^ (16 * 115222 + 81) * (3 : ℝ) ^ 220 :=
          mul_le_mul (mul_le_mul hfront hMov_le (by positivity) (by positivity)) hinv_ε (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (30 * 115222 + 358) := by rw [← pow_add, ← pow_add]
  have hperp_ge : (scalarExplicitGap : ℝ) ≤ (1 / 2) / C_perp := by
    have hcast : (scalarExplicitGap : ℝ) = ((3 : ℝ) ^ 11234000)⁻¹ := by
      unfold scalarExplicitGap; push_cast; rw [one_div, inv_pow]
    rw [hcast]
    calc ((3 : ℝ) ^ 11234000)⁻¹
        ≤ ((3 : ℝ) ^ (30 * 115222 + 359))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 30 * 115222 + 359 ≤ 11234000))
      _ = (1 / 3 : ℝ) / (3 : ℝ) ^ (30 * 115222 + 358) := by
            rw [pow_succ, one_div, div_eq_mul_inv, ← mul_inv, mul_comm]
      _ ≤ (1 / 2 : ℝ) / C_perp :=
            div_le_div₀ (by norm_num) (by norm_num) hC_perp_pos hC_perp_le
  -- Now prove the uniform spectral gap at every level q ≥ 1
  intro q _ D hD f hf hfInv hfL2 hfEn horth
  obtain ⟨havg_cd, havg_inv⟩ := bkFibreAvg_smooth_inv hf hfInv
  obtain ⟨hperp_cd, hperp_inv, hperp_mean⟩ := bkFibrePerp_props hf hfInv
  obtain ⟨havg_L2, hperp_L2, hL2_split, havg_En, hperp_En, hEn_split⟩ :=
    bkFibre_L2_energy_split q hD₀ hD hf hfInv hfL2 hfEn
  have hgap_avg := hbase (bkFibreAvg q f) havg_cd havg_inv havg_L2 havg_En
    (bkFibreAvg_orth q hD₀ hD hφ hφInv hφInt₀ hf hfInv hfL2 horth)
  have havg_nn : 0 ≤ bkH3ScalarProduct D₀ (bkFibreAvg q f) (bkFibreAvg q f) :=
    setIntegral_nonneg hD₀.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz) 3).le
  have hp_nn : 0 ≤ bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) :=
    setIntegral_nonneg hD.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD.2.1 hz) 3).le
  have hgap_perp : (δ * (2 - δ) + (scalarExplicitGap : ℝ)) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
      ∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z := by
    by_cases hray : (∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z) ≤
        (δ * (2 - δ) + η₀) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f)
    · obtain ⟨hKqm, hKqsub, hIms_q⟩ :=
        bkH3_level_q_ims_end_bound_explicit δ hφ hφInv hφPos hφEigen q 6400 (by norm_num) D hD
      let K_q := {z ∈ D | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T₀}
      have hK_eq : {z ∈ D | ∃ g : bkAppendixH3Subgroup 1, bkH3Act g.val z ∈ K_core} = K_q := by
        ext z; simp only [K_q, K_core, mem_ofPred_eq]
        exact ⟨fun ⟨h1, g, _, h2⟩ => ⟨h1, g, h2⟩, fun ⟨h1, g, h2⟩ => ⟨h1, g, bkH3Act_mem g.val (hD.2.1 h1), h2⟩⟩
      have hMsum : (∫ z in K_q, bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3) +
          (∫ z in D \ K_q, bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3) =
          bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) := by
        unfold bkH3ScalarProduct
        rw [← setIntegral_union disjoint_sdiff_self_right (hD.1.diff hKqm) (hperp_L2.mono_set hKqsub)
          (hperp_L2.mono_set sdiff_subset), union_sdiff_cancel hKqsub]
      have hims_p := hIms_q (bkFibrePerp q f) hperp_cd hperp_inv hperp_L2 hperp_En
      have h1024 : (1024 : ℝ) / 6400 ^ 2 ≤ η₀ := by dsimp [η₀]; linarith
      have hcore_p : (1 / 2 : ℝ) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
          ∫ z in K_q, bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3 := by
        have h1 : (1 - δ * (2 - δ)) * (∫ z in D \ K_q, bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3) ≤
            ((1 - δ * (2 - δ)) / 2) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) := by
          have h2 : (1024 / 6400 ^ 2 : ℝ) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
              η₀ * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) :=
            mul_le_mul_of_nonneg_right h1024 hp_nn
          dsimp only [η₀, K_q, T₀] at hray h2 ⊢; linarith
        have htail_p : (∫ z in D \ K_q, bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3) ≤
            (1 / 2) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) := by nlinarith only [h1, hgap_pos]
        linarith
      have htube := bkH3_fibre_mean_zero_core_energy q hD₀ hD hKc hKsub hKne hε hm_tube_pos hMK_pos
        (varju_theorem_A1_effective q) hφ hφInv hφPos hφEigen hm_tube_le hMK_ge hspeed hMov
        hperp_cd hperp_inv hperp_L2 hperp_En hperp_mean
      rw [hK_eq] at htube
      have h3 : ((1 / 2) / C_perp) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
          (∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z) -
          δ * (2 - δ) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC_perp_pos]
        exact (hcore_p.trans htube).trans_eq (by dsimp [C_perp]; ring)
      have h4 := mul_le_mul_of_nonneg_right hperp_ge hp_nn
      linarith
    · exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl hη₀_ge) hp_nn).trans (le_of_not_ge hray)
  rw [hL2_split, hEn_split, mul_add]
  have hα_nn : 0 ≤ (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * (Fintype.card (BKAppendixQuotient q) : ℝ) / 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hgap_avg hα_nn
  linarith [show (δ * (2 - δ) + (scalarExplicitGap : ℝ)) * (((bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) *
      (Fintype.card (BKAppendixQuotient q) : ℝ) / 2) * bkH3ScalarProduct D₀ (bkFibreAvg q f) (bkFibreAvg q f)) =
    ((bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * (Fintype.card (BKAppendixQuotient q) : ℝ) / 2) *
      ((δ * (2 - δ) + (scalarExplicitGap : ℝ)) * bkH3ScalarProduct D₀ (bkFibreAvg q f) (bkFibreAvg q f)) by ring]

end Kontorovich.ApollonianLocalGlobal

