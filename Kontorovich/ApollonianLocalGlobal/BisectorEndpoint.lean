module

public import Kontorovich.ApollonianLocalGlobal.BisectorConcentration
public import Kontorovich.ApollonianLocalGlobal.SpinKernel
import all Kontorovich.ApollonianLocalGlobal.BisectorCountBump
import Kontorovich.ApollonianLocalGlobal.BisectorPerturb
import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative approximation of a displaced cap by a smoothed boundary density. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped Topology Classical Matrix

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace SpinEntries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

private theorem endpoint_action_continuous :
    Continuous (fun p : BKSpinGroup × BisectorSphere => bkBoundaryAction p.1⁻¹ p.2) := by
  let A (p : BKSpinGroup × BisectorSphere) :=
    bisectorHyperbolicAction p.1⁻¹ (spinLine p.2)
  have hA : Continuous A := by
    have hg : Continuous (fun p : BKSpinGroup × BisectorSphere =>
        ((p.1⁻¹ : BKSpinGroup) : BisectorMatrix)) :=
      by
        simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        fun_prop
    have hline := boundary_spinLine_continuous.comp
      (continuous_snd : Continuous (Prod.snd : BKSpinGroup × BisectorSphere → BisectorSphere))
    dsimp only [A, bisectorHyperbolicAction]
    fun_prop
  have ht : Continuous (fun p => (A p).trace) := by
    simp only [Matrix.trace]
    fun_prop
  have hne (p : BKSpinGroup × BisectorSphere) : (A p).trace ≠ 0 :=
    (bk_projector_trace_pos p.1⁻¹ p.2).2
  exact (bkProjVec_continuous.comp ((ht.inv₀ hne).smul hA)).subtype_mk _

private def endpointRamp (x : BisectorSphere) (R : ℝ) (n : ℕ) (z : BisectorSphere) : ℝ :=
  min 1 (max 0 ((n : ℝ) * (R - dist z x)))

private theorem endpoint_ramp_integral (D : BisectorSphere → ℝ) (hD : Continuous D)
    (x : BisectorSphere) (R : ℝ) :
    Tendsto (fun n => ∫ z, endpointRamp x R n z * D z ∂bkSphereArea) atTop
      (𝓝 (∫ z in bisectorCap x R, D z ∂bkSphereArea)) := by
  have hm : MeasurableSet (bisectorCap x R) := Metric.isOpen_ball.measurableSet
  rw [← integral_indicator hm]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖D z‖)
  · intro n
    have hc : Continuous (endpointRamp x R n) := by unfold endpointRamp; fun_prop
    exact (hc.mul hD).aestronglyMeasurable
  · exact hD.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro n
    filter_upwards with z
    have h₀ : 0 ≤ endpointRamp x R n z := by unfold endpointRamp; positivity
    have h₁ : endpointRamp x R n z ≤ 1 := min_le_left _ _
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁
  · filter_upwards with z
    by_cases hz : dist z x < R
    · have hpos : 0 < R - dist z x := sub_pos.mpr hz
      have hmem : z ∈ bisectorCap x R := hz
      rw [Set.indicator_of_mem hmem]
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (1 / (R - dist z x))] with n hn
      have hle : 1 ≤ (n : ℝ) * (R - dist z x) := (div_le_iff₀ hpos).mp hn
      simp [endpointRamp, min_eq_left (hle.trans (le_max_right _ _))]
    · have hpos : R - dist z x ≤ 0 := sub_nonpos.mpr (le_of_not_gt hz)
      have hmem : z ∉ bisectorCap x R := hz
      rw [Set.indicator_of_notMem hmem]
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      simp [endpointRamp, max_eq_left (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg n) hpos)]

private theorem bcr_endpoint_cap_approx_of_perturbation {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    {s d D₀ κ L ε₁ : ℝ} (hd : 0 < d) (hL : 0 < L) (hε₁ : 0 < ε₁)
    (hpert : ∀ ε ∈ Ioo 0 ε₁, ∀ y ∈ spinSmallBall ε, ∀ ξ : BisectorSphere,
      dist (bkBoundaryAction y⁻¹ ξ) ξ ≤ L * ε ∧
        |psKernel s (spinFoot y) ξ.val - 1| ≤ L * ε)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν] :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : SpinKernel μ, K.B = spinSmallBall ε →
        ∀ D : BisectorSphere → ℝ, Continuous D →
          (∀ f : BisectorSphere → ℝ, Continuous f →
            (∫ x, f x * D x ∂bkSphereArea) =
              ∫ y, K.F (bkSpinEntries y) * (d * ∫ ξ : BisectorSphere,
                psKernel s (spinFoot y) ξ.val * f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ) →
          ∀ (x : BisectorSphere) (r : ℝ), bisectorCapBoundaryBound ν D₀ κ x r →
            ∀ h : ℝ, |h| = ε →
              |(∫ z in bisectorCap x (r + 1200 * h), D z ∂bkSphereArea) -
                d * (ν (bisectorCap x r)).toReal| ≤ C * ε ^ min κ 1 := by
  let B : ℝ := 1201 + L
  have hB : 0 < B := by dsimp [B]; linarith
  let C : ℝ := 1 + d * (max D₀ 0 * B ^ κ + L)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min (ε₁ / 2) (1 / B), C, lt_min (by positivity) (by positivity), hC, ?_⟩
  intro ε hε hsmall K hK D hD hId x r hb h hh
  have hε₁' : ε < ε₁ := (le_min_iff.mp hsmall).1.trans_lt (by linarith)
  have hεB : ε * B ≤ 1 := (le_div_iff₀ hB).mp (le_min_iff.mp hsmall).2
  have hεle : ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ B by dsimp [B]; linarith) hε.le
    linarith
  let w := B * ε
  have hw : 0 < w := mul_pos hB hε
  have hw₁ : w ≤ 1 := by simpa [w, mul_comm] using hεB
  have hwidth : w = 1200 * ε + L * ε + ε := by dsimp [w, B]; ring
  have hh' := abs_le.mp (le_of_eq hh)
  let R := r + 1200 * h
  let F (y : BKSpinGroup) := K.F (bkSpinEntries y)
  have hF (y : BKSpinGroup) : 0 ≤ F y := K.nonneg _
  have hFc : Continuous F := K.smooth.continuous.comp spinEntries_closed.continuous
  have hFs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact K.compact (fun y hy => K.support y hy)
  have hFi := hFc.integrable_of_hasCompactSupport (μ := μ) hFs
  have hFm : (∫ y, F y ∂μ) = 1 := K.mass
  let W (y : BKSpinGroup) (ξ : BisectorSphere) := psKernel s (spinFoot y) ξ.val
  let A (y : BKSpinGroup) (ξ : BisectorSphere) := bkBoundaryAction y⁻¹ ξ
  have hW (y : BKSpinGroup) (ξ : BisectorSphere) : 0 ≤ W y ξ := (Real.exp_pos _).le
  have hWc : Continuous (Function.uncurry W) :=
    (ps_kernel_smooth s).continuousOn.comp_continuous
      ((continuous_spinFoot.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨spinFoot_mem p.1, ps_q_pos p.2 (spinFoot_mem p.1)⟩)
  let f (n : ℕ) := endpointRamp x R n
  have hfc (n : ℕ) : Continuous (f n) := by unfold f endpointRamp; fun_prop
  have hf₀ (n : ℕ) (z : BisectorSphere) : 0 ≤ f n z := by dsimp [f, endpointRamp]; positivity
  have hf₁ (n : ℕ) (z : BisectorSphere) : f n z ≤ 1 := min_le_left _ _
  let J (n : ℕ) (y : BKSpinGroup) := ∫ ξ, W y ξ * f n (A y ξ) ∂ν
  have hprod (n : ℕ) : Continuous (Function.uncurry (fun y ξ => W y ξ * f n (A y ξ))) :=
    hWc.mul ((hfc n).comp endpoint_action_continuous)
  have hJc (n : ℕ) : Continuous (J n) := by
    let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs (SecondCountableTopology SpinEntries)
    let _ : SecondCountableTopology BKSpinGroup :=
      (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
    simpa only [J, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := ν) (hprod n)
        (isCompact_univ : IsCompact (univ : Set BisectorSphere)))
  have hJi (n : ℕ) : Integrable (fun y => F y * (d * J n y)) μ :=
    (hFc.mul (continuous_const.mul (hJc n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact K.compact
        fun y hy => K.support y (left_ne_zero_of_mul hy))
  let mLower := (ν (bisectorCap x (r - w))).toReal
  let mUpper := (ν (bisectorCap x (r + w))).toReal
  let m₀ := (ν (bisectorCap x r)).toReal
  have hJ (n : ℕ) (hn : ε⁻¹ ≤ (n : ℝ)) (y : BKSpinGroup) (hy : F y ≠ 0) :
      (1 - L * ε) * mLower ≤ J n y ∧ J n y ≤ (1 + L * ε) * mUpper := by
    have hy' : y ∈ spinSmallBall ε := hK ▸ K.support y hy
    have hp (ξ : BisectorSphere) := hpert ε ⟨hε, hε₁'⟩ y hy' ξ
    have hi : Integrable (fun ξ => W y ξ * f n (A y ξ)) ν :=
      ((hprod n).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmeas (a : ℝ) : MeasurableSet (bisectorCap x a) := Metric.isOpen_ball.measurableSet
    constructor
    · have hLower : ∀ ξ, (bisectorCap x (r - w)).indicator (fun _ => 1 - L * ε) ξ ≤
          W y ξ * f n (A y ξ) := by
        intro ξ
        by_cases hξ : ξ ∈ bisectorCap x (r - w)
        · rw [indicator_of_mem hξ]
          have hdist := dist_triangle (A y ξ) ξ x
          have hξ' : dist ξ x < r - w := hξ
          have hdisp : dist (A y ξ) ξ ≤ L * ε := (hp ξ).1
          have hgap : ε ≤ R - dist (A y ξ) x := by dsimp [R]; linarith [hh'.1]
          have hslope : 1 ≤ (n : ℝ) * (R - dist (A y ξ) x) :=
            ((inv_le_iff_one_le_mul₀ hε).mp hn).trans
              (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n))
          have hcut : f n (A y ξ) = 1 := min_eq_left (hslope.trans (le_max_right _ _))
          rw [hcut, mul_one]
          have hker : |W y ξ - 1| ≤ L * ε := (hp ξ).2
          linarith [(abs_le.mp hker).1]
        · rw [indicator_of_notMem hξ]
          exact mul_nonneg (hW y ξ) (hf₀ n _)
      have h := integral_mono ((integrable_const _).indicator (hmeas _)) hi hLower
      simpa only [J, integral_indicator_const _ (hmeas _), Measure.real, smul_eq_mul, mLower, mul_comm]
        using h
    · have hUpper : ∀ ξ, W y ξ * f n (A y ξ) ≤
          (bisectorCap x (r + w)).indicator (fun _ => 1 + L * ε) ξ := by
        intro ξ
        by_cases hξ : ξ ∈ bisectorCap x (r + w)
        · rw [indicator_of_mem hξ]
          have hker : |W y ξ - 1| ≤ L * ε := (hp ξ).2
          exact (mul_le_of_le_one_right (hW y ξ) (hf₁ n _)).trans (by linarith [(abs_le.mp hker).2])
        · rw [indicator_of_notMem hξ]
          have hdist := dist_triangle ξ (A y ξ) x
          rw [dist_comm ξ (A y ξ)] at hdist
          have hξ' : r + w ≤ dist ξ x := le_of_not_gt hξ
          have hdisp : dist (A y ξ) ξ ≤ L * ε := (hp ξ).1
          have hgap : R - dist (A y ξ) x ≤ 0 := by dsimp [R]; linarith [hh'.2]
          have hcut : f n (A y ξ) = 0 := by
            simp [f, endpointRamp, max_eq_left
              (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hgap)]
          rw [hcut, mul_zero]
      have h := integral_mono hi ((integrable_const _).indicator (hmeas _)) hUpper
      simpa only [J, integral_indicator_const _ (hmeas _), Measure.real, smul_eq_mul, mUpper, mul_comm]
        using h
  let I := ∫ z in bisectorCap x R, D z ∂bkSphereArea
  let lo := d * ((1 - L * ε) * mLower)
  let up := d * ((1 + L * ε) * mUpper)
  have hlim := endpoint_ramp_integral D hD x R
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (ε⁻¹)
  have hsand (n : ℕ) (hn : ε⁻¹ ≤ (n : ℝ)) :
      lo ≤ (∫ z, f n z * D z ∂bkSphereArea) ∧ (∫ z, f n z * D z ∂bkSphereArea) ≤ up := by
    rw [hId (f n) (hfc n)]
    change lo ≤ (∫ y, F y * (d * J n y) ∂μ) ∧ (∫ y, F y * (d * J n y) ∂μ) ≤ up
    have hlo (y : BKSpinGroup) : F y * lo ≤ F y * (d * J n y) := by
      by_cases hy : F y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hJ n hn y hy).1 hd.le) (hF y)
    have hup (y : BKSpinGroup) : F y * (d * J n y) ≤ F y * up := by
      by_cases hy : F y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hJ n hn y hy).2 hd.le) (hF y)
    have hl := integral_mono (hFi.mul_const lo) (hJi n) hlo
    have hu := integral_mono (hJi n) (hFi.mul_const up) hup
    simpa only [integral_mul_const, hFm, one_mul] using And.intro hl hu
  have hlo : lo ≤ I := ge_of_tendsto hlim (hlarge.mono fun n hn => (hsand n hn).1)
  have hup : I ≤ up := le_of_tendsto hlim (hlarge.mono fun n hn => (hsand n hn).2)
  have hbc := bisectorCap_thickening_bound ν hw hw₁ hb
  have hminus : m₀ - mLower ≤ D₀ * w ^ κ := by
    have ht := (abs_le.mp hbc.2.2).1
    dsimp [m₀, mLower]; linarith
  have hplus : mUpper - m₀ ≤ D₀ * w ^ κ := (abs_le.mp hbc.2.1).2
  have hmLower : mLower ≤ 1 := measureReal_le_one
  have hmUpper : mUpper ≤ 1 := measureReal_le_one
  have hscale : 0 ≤ L * ε := by positivity
  have herrLower := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmLower hscale) hd.le
  have herrUpper := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmUpper hscale) hd.le
  have herr : |I - d * m₀| ≤ d * (D₀ * w ^ κ + L * ε) := by
    apply abs_le.mpr
    dsimp [lo] at hlo
    dsimp [up] at hup
    constructor
    · nlinarith only [hlo, mul_le_mul_of_nonneg_left hminus hd.le, herrLower]
    · nlinarith only [hup, mul_le_mul_of_nonneg_left hplus hd.le, herrUpper]
  have hq₁ := Real.rpow_le_rpow_of_exponent_ge hε hεle (min_le_left κ 1)
  have hq₂ : ε ≤ ε ^ min κ 1 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hε hεle (min_le_right κ 1)
  have hκ : D₀ * w ^ κ ≤ (max D₀ 0 * B ^ κ) * ε ^ min κ 1 := by
    calc
      _ ≤ max D₀ 0 * w ^ κ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = (max D₀ 0 * B ^ κ) * ε ^ κ := by
        dsimp only [w]
        rw [Real.mul_rpow hB.le hε.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq₁ (by positivity)
  have hu : d * (D₀ * w ^ κ + L * ε) ≤ C * ε ^ min κ 1 := by
    calc
      _ ≤ d * ((max D₀ 0 * B ^ κ) * ε ^ min κ 1 + L * (ε ^ min κ 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hκ (mul_le_mul_of_nonneg_left hq₂ hL.le)) hd.le
      _ = (d * (max D₀ 0 * B ^ κ + L)) * ε ^ min κ 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  exact herr.trans hu

/-- A smeared boundary density gives the original cap mass up to the
boundary-thickening and Poisson-kernel errors. -/
theorem bcr_endpoint_cap_approx {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    {s d D₀ κ : ℝ} (hd : 0 < d) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν] :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ K : SpinKernel μ, K.B = spinSmallBall ε →
        ∀ D : BisectorSphere → ℝ, Continuous D →
          (∀ f : BisectorSphere → ℝ, Continuous f →
            (∫ x, f x * D x ∂bkSphereArea) =
              ∫ y, K.F (bkSpinEntries y) * (d * ∫ ξ : BisectorSphere,
                psKernel s (spinFoot y) ξ.val * f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ) →
          ∀ (x : BisectorSphere) (r : ℝ), bisectorCapBoundaryBound ν D₀ κ x r →
            ∀ h : ℝ, |h| = ε →
              |(∫ z in bisectorCap x (r + 1200 * h), D z ∂bkSphereArea) -
                d * (ν (bisectorCap x r)).toReal| ≤ C * ε ^ min κ 1 := by
  obtain ⟨L, hL, ε₁, hε₁, hpert⟩ := spinSmallBall_boundary_kernel_bounds s
  exact bcr_endpoint_cap_approx_of_perturbation hd hL hε₁ hpert ν

end Kontorovich.ApollonianLocalGlobal
