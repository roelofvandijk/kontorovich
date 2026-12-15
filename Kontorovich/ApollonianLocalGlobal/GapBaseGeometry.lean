module

public import Kontorovich.ApollonianLocalGlobal.GapBasePoincare
public import Kontorovich.ApollonianLocalGlobal.GapBaseExhaustionHardy
public import Kontorovich.ApollonianLocalGlobal.GapBaseTubes
public import Kontorovich.ApollonianLocalGlobal.H3Domain
public import Kontorovich.ApollonianLocalGlobal.H3ConeGeometry
public import Kontorovich.ApollonianLocalGlobal.H3HalfChamber
public import Kontorovich.ApollonianLocalGlobal.H3Perm
public import Kontorovich.ApollonianLocalGlobal.ChamberFaces
public import Kontorovich.ApollonianLocalGlobal.ChamberMoves
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit level-1 Apollonian geometry, IMS localization, end Hardy inequalities,
compact-core box cover, level-1 base spectral gap, and cover-uniform compact-core
concentration for `bkAppendixH3Subgroup 1` and its congruence covers `bkAppendixH3Subgroup q`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff ENNReal Matrix Topology

/-! ### Section 1: Pushforwards, open doubled chamber, and level-`q` fibre unfolding -/

private theorem bkH3_open : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd

private theorem bkH3_energy_contOn {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) :
    ContinuousOn (bkH3EnergyDensity f) bkH3 :=
  (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hf).continuousOn).pow 2).div
    continuousOn_snd fun _ hz => ne_of_gt hz

private theorem bkH3_measurable_indicator_of_contOn {F : BKH3Coordinates → ℝ}
    (hFc : ContinuousOn F bkH3) : Measurable (bkH3.indicator fun z => ENNReal.ofReal (F z)) := by
  have h1 : Measurable (bkH3.indicator F) := measurable_of_isOpen fun U hU => by
    have heq : bkH3.indicator F ⁻¹' U = (bkH3 ∩ F ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then bkH3ᶜ else ∅) := by
      ext z; by_cases hz : z ∈ bkH3 <;> simp [indicator, hz]
    rw [heq]
    exact (hFc.isOpen_inter_preimage bkH3_open hU).measurableSet.union
      (by split_ifs; exact bkH3_open.measurableSet.compl; exact MeasurableSet.empty)
  have heq : (bkH3.indicator fun z => ENNReal.ofReal (F z)) = fun z => ENNReal.ofReal (bkH3.indicator F z) := by
    funext z; by_cases hz : z ∈ bkH3 <;> simp [indicator, hz]
  rw [heq]; exact ENNReal.measurable_ofReal.comp h1

private theorem bkH3_integrableOn_of_lintegral {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {S : Set α} (hSm : MeasurableSet S)
    {F : α → ℝ} (hFc : ContinuousOn F S) (hFnn : ∀ z ∈ S, 0 ≤ F z)
    (hfin : (∫⁻ z in S, ENNReal.ofReal (F z) ∂μ) < ⊤) : IntegrableOn F S μ := by
  refine ⟨hFc.aestronglyMeasurable hSm, (hasFiniteIntegral_iff_norm F).mpr ?_⟩
  rwa [setLIntegral_congr_fun hSm fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z hz)]]

private theorem bkH3_lintegral_lt_top_of_integrable {S : Set BKH3Coordinates} (hSm : MeasurableSet S)
    {F : BKH3Coordinates → ℝ} (hFnn : ∀ z ∈ S, 0 ≤ F z) (hInt : IntegrableOn F S) :
    (∫⁻ z in S, ENNReal.ofReal (F z)) < ⊤ := by
  have h := (hasFiniteIntegral_iff_norm F).mp hInt.2
  rwa [setLIntegral_congr_fun hSm fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z hz)]] at h

private theorem bkH3Act_neg_one {z : BKH3Coordinates} (hz : z ∈ bkH3) : bkH3Act (-1 : BKH3Spin) z = z := by
  apply h3Chart_inj (bkH3Act_mem (-1) hz) hz; rw [h3Chart_action (-1) hz]
  simp [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]

private theorem bkH3Act_injOn (g : BKH3Spin) {S : Set BKH3Coordinates} (hS : S ⊆ bkH3) : InjOn (bkH3Act g) S :=
  fun x hx y hy he => by
    have e := congrArg (bkH3Act g⁻¹) he
    rwa [← bkH3Act_mul _ _ (hS hx), ← bkH3Act_mul _ _ (hS hy), inv_mul_cancel,
      bkH3Act_one (hS hx), bkH3Act_one (hS hy)] at e

private theorem bkH3Act_image_lintegral_hyp (g : BKH3Spin) {S : Set BKH3Coordinates}
    (hs : MeasurableSet S) (hsub : S ⊆ bkH3) (H : BKH3Coordinates → ℝ≥0∞) :
    MeasurableSet (bkH3Act g '' S) ∧
      (∫⁻ w in bkH3Act g '' S, H w * ENNReal.ofReal (1 / w.2 ^ 3)) =
        ∫⁻ z in S, H (bkH3Act g z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hd : ∀ z ∈ S, HasFDerivWithinAt (bkH3Act g) (fderiv ℝ (bkH3Act g) z) S z :=
    fun z hz => (bkH3Act_differentiable g (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hs hd (bkH3Act_injOn g hsub), ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd (bkH3Act_injOn g hsub)]
  refine lintegral_congr_ae ?_; filter_upwards [ae_restrict_mem hs] with z hz
  have ha : 0 < z.2 := hsub hz; have hb : 0 < (bkH3Act g z).2 := bkH3Act_mem g ha
  rw [bkH3Act_abs_det g ha, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

private theorem bkH3Act_image_energy_lintegral (g : BKH3Spin) {S : Set BKH3Coordinates}
    (hs : MeasurableSet S) (hsub : S ⊆ bkH3) {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) :
    (∫⁻ w in bkH3Act g '' S, ENNReal.ofReal (bkH3EnergyDensity f w)) =
      ∫⁻ z in S, ENNReal.ofReal (bkH3EnergyDensity (fun x => f (bkH3Act g x)) z) := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hd : ∀ z ∈ S, HasFDerivWithinAt (bkH3Act g) (fderiv ℝ (bkH3Act g) z) S z :=
    fun z hz => (bkH3Act_differentiable g (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd (bkH3Act_injOn g hsub)]
  refine lintegral_congr_ae ?_; filter_upwards [ae_restrict_mem hs] with z hz
  have ha : 0 < z.2 := hsub hz; have hb : 0 < (bkH3Act g z).2 := bkH3Act_mem g ha
  have hdiff := (hf.differentiableOn (by simp) _ hb).differentiableAt (bkH3_open.mem_nhds hb)
  rw [bkH3Act_abs_det g ha, ← ENNReal.ofReal_mul (by positivity), ← bkH3EnergyDensity_comp_act g ha hdiff]

private theorem bkH3_hardy_pullback (h : BKH3Spin) {S T : Set BKH3Coordinates}
    (hSm : MeasurableSet S) (hSsub : S ⊆ bkH3) (hTm : MeasurableSet T) (hTsub : T ⊆ bkH3)
    (himg : bkH3Act h '' S = T) {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    (hL2 : (∫⁻ z in S, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) < ⊤)
    (hEn : (∫⁻ z in S, ENNReal.ofReal (bkH3EnergyDensity g z)) < ⊤)
    (hT_hardy : let g' := fun w => g (bkH3Act h⁻¹ w)
      IntegrableOn (fun w => g' w ^ 2 / w.2 ^ 3) T → IntegrableOn (bkH3EnergyDensity g') T →
      (∫⁻ w in T, ENNReal.ofReal (g' w ^ 2 / w.2 ^ 3)) ≤ ∫⁻ w in T, ENNReal.ofReal (bkH3EnergyDensity g' w)) :
    (∫⁻ z in S, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤ ∫⁻ z in S, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  let g' (w : BKH3Coordinates) : ℝ := g (bkH3Act h⁻¹ w)
  have hg' : ContDiffOn ℝ ∞ g' bkH3 := hg.comp (bkH3Act_contDiffOn h⁻¹) fun _ hz => bkH3Act_mem _ hz
  have hcomp : ∀ z ∈ bkH3, g' (bkH3Act h z) = g z := fun z hz => by
    dsimp [g']; rw [← bkH3Act_mul _ _ hz, inv_mul_cancel, bkH3Act_one hz]
  have hL : (∫⁻ w in T, ENNReal.ofReal (g' w ^ 2 / w.2 ^ 3)) = ∫⁻ z in S, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3) := by
    have h1 := (bkH3Act_image_lintegral_hyp h hSm hSsub (fun w => ENNReal.ofReal (g' w ^ 2))).2; rw [himg] at h1
    trans (∫⁻ w in T, ENNReal.ofReal (g' w ^ 2) * ENNReal.ofReal (1 / w.2 ^ 3))
    · exact setLIntegral_congr_fun hTm fun _ _ => by rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
    · rw [h1]; exact setLIntegral_congr_fun hSm fun z hz => by
        rw [hcomp z (hSsub hz), ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
  have hE : (∫⁻ w in T, ENNReal.ofReal (bkH3EnergyDensity g' w)) = ∫⁻ z in S, ENNReal.ofReal (bkH3EnergyDensity g z) := by
    rw [← himg, bkH3Act_image_energy_lintegral h hSm hSsub hg']
    refine setLIntegral_congr_fun hSm fun z hz => ?_
    have hev : (fun x => g' (bkH3Act h x)) =ᶠ[𝓝 z] g := Filter.eventually_of_mem (bkH3_open.mem_nhds (hSsub hz)) hcomp
    unfold bkH3EnergyDensity bkH3Partial; rw [hev.fderiv_eq]
  rw [← hL, ← hE]
  exact hT_hardy (bkH3_integrableOn_of_lintegral hTm (((hg'.continuousOn.pow 2).div (continuous_snd.pow 3).continuousOn
      fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hTsub)
      (fun _ hw => div_nonneg (sq_nonneg _) (pow_pos (hTsub hw) 3).le) (hL.symm ▸ hL2))
    (bkH3_integrableOn_of_lintegral hTm ((bkH3_energy_contOn hg').mono hTsub)
      (fun _ hw => bkH3EnergyDensity_nonneg g' (hTsub hw)) (hE.symm ▸ hEn))

def bkH3DoubledClosed : Set BKH3Coordinates :=
  {z | z ∈ bkH3 ∧ ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0}

def bkH3DoubledOpen : Set BKH3Coordinates :=
  {z | z ∈ bkH3 ∧ ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re < 0}

private theorem bkH3Act_image_null (g : BKH3Spin) {N : Set BKH3Coordinates} (hN : N ⊆ bkH3) (h0 : volume N = 0) :
    volume (bkH3Act g '' N) = 0 := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null h0
  let M' := M ∩ bkH3
  have h := bkH3Act_image_lintegral_hyp g (hMm.inter bkH3_open.measurableSet) inter_subset_right (fun w => ENNReal.ofReal (w.2 ^ 3))
  refine measure_mono_null (image_mono (subset_inter hNM hN)) ?_
  have h1 : (∫⁻ w in bkH3Act g '' M', ENNReal.ofReal (w.2 ^ 3) * ENNReal.ofReal (1 / w.2 ^ 3)) = volume (bkH3Act g '' M') := by
    rw [← setLIntegral_one]; refine setLIntegral_congr_fun h.1 ?_
    rintro _ ⟨z, hz, rfl⟩; have hy : 0 < (bkH3Act g z).2 := bkH3Act_mem g hz.2
    dsimp only
    rw [← ENNReal.ofReal_mul (pow_nonneg hy.le 3), mul_one_div_cancel (pow_ne_zero 3 hy.ne'), ENNReal.ofReal_one]
  rw [h1, Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hM0), lintegral_zero_measure] at h; exact h.2

private theorem bkH3_plane_re_null (c : ℝ) : volume {z : BKH3Coordinates | z ∈ bkH3 ∧ z.1.re = c} = 0 := by
  refine measure_mono_null (t := {z : BKH3Coordinates | z.1.re = c}) (fun _ h => h.2) ?_
  rw [Measure.volume_eq_prod, show {z : BKH3Coordinates | z.1.re = c} = {w : ℂ | w.re = c} ×ˢ univ by ext z; simp, Measure.prod_prod]
  have h1 : {w : ℂ | w.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by ext w; simp [Complex.measurableEquivRealProd]
  rw [h1, ← Measure.map_apply Complex.measurableEquivRealProd.measurable ((measurableSet_singleton c).prod MeasurableSet.univ),
    Complex.volume_preserving_equiv_real_prod.map_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul, zero_mul]

private theorem bkH3_hemisphere_null (a b : ℝ) :
    volume {z : BKH3Coordinates | z ∈ bkH3 ∧ (z.1.re - a) ^ 2 + (z.1.im - b) ^ 2 + z.2 ^ 2 = 1} = 0 := by
  have hm : MeasurableSet {z : BKH3Coordinates | z ∈ bkH3 ∧ (z.1.re - a) ^ 2 + (z.1.im - b) ^ 2 + z.2 ^ 2 = 1} := by
    rw [Set.ofPred_and]
    exact bkH3_open.measurableSet.inter (measurableSet_eq_fun (by fun_prop) measurable_const)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  trans (∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume)
  · exact lintegral_congr fun w => measure_mono_null (t := {Real.sqrt (1 - (w.re - a) ^ 2 - (w.im - b) ^ 2)})
      (fun y hy => by
        rw [mem_singleton_iff, ← show y ^ 2 = 1 - (w.re - a) ^ 2 - (w.im - b) ^ 2 by linarith [hy.2],
          Real.sqrt_sq (show (0 : ℝ) < y from hy.1).le]) (by simp)
  · simp

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem bkH3_realFace_formulas {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    let x := decodeSpin (h3Chart z)
    x 3 = z.1.im / (2 * z.2) ∧ x 2 = (2 - z.1.im) / (2 * z.2) ∧
    x 1 = (z.1.re ^ 2 + (z.1.im - 1) ^ 2 + z.2 ^ 2 - 1) / (4 * z.2) ∧
    x 0 = ((z.1.re - 2) ^ 2 + (z.1.im - 1) ^ 2 + z.2 ^ 2 - 1) / (4 * z.2) ∧
    realFace x 0 = z.1.re / z.2 ∧ realFace x 1 = (2 - z.1.re) / z.2 ∧
    realFace x 2 = ((z.1.re - 1) ^ 2 + z.1.im ^ 2 + z.2 ^ 2 - 1) / (2 * z.2) ∧
    realFace x 3 = ((z.1.re - 1) ^ 2 + (z.1.im - 2) ^ 2 + z.2 ^ 2 - 1) / (2 * z.2) := by
  have hy : z.2 ≠ 0 := ne_of_gt hz
  have hre : (h3Chart z 0 1).re = z.1.re / z.2 := Complex.div_ofReal_re _ _
  have him : (h3Chart z 0 1).im = z.1.im / z.2 := Complex.div_ofReal_im _ _
  have h00 : (h3Chart z 0 0).re = (z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2) / z.2 := by
    change (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 = _; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h11 : (h3Chart z 1 1).re = 1 / z.2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [decodeSpin, realFace, realHeight, hre, him, h00, h11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> field_simp [hy] <;> ring

private theorem bkH3Doubled_diff_null : volume (bkH3DoubledClosed \ bkH3DoubledOpen) = 0 := by
  let S : Set BKH3Coordinates :=
    {z | z ∈ bkH3 ∧ z.1.re = 2} ∪ {z | z ∈ bkH3 ∧ z.1.re = -2} ∪
    {z | z ∈ bkH3 ∧ (z.1.re - 1) ^ 2 + (z.1.im - 0) ^ 2 + z.2 ^ 2 = 1} ∪
    {z | z ∈ bkH3 ∧ (z.1.re - -1) ^ 2 + (z.1.im - 0) ^ 2 + z.2 ^ 2 = 1} ∪
    {z | z ∈ bkH3 ∧ (z.1.re - 1) ^ 2 + (z.1.im - 2) ^ 2 + z.2 ^ 2 = 1} ∪
    {z | z ∈ bkH3 ∧ (z.1.re - -1) ^ 2 + (z.1.im - 2) ^ 2 + z.2 ^ 2 = 1}
  have hsub : bkH3DoubledClosed \ bkH3DoubledOpen ⊆ S := by
    intro z ⟨hC, hO⟩; have hy : 0 < z.2 := hC.1
    have hcl := (chamberFaces_closed _ (h3Chart_point hy).1).mp hC.2
    have hnot : ¬ doubledChamber (decodeSpin (h3Chart z)) := fun h => hO ⟨hy, (chamberFaces_interior _ (h3Chart_point hy).1).mpr h⟩
    unfold doubledChamber at hnot; push Not at hnot; obtain ⟨i, hi, hle⟩ := hnot
    obtain ⟨_, _, _, _, hf0, hf1, hf2, hf3⟩ := bkH3_realFace_formulas hy
    rcases le_or_gt (realFace (decodeSpin (h3Chart z)) i) 0 with h1 | h1
    · have h0 := le_antisymm h1 (hcl i hi).1
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · left; left; left; left; left; exact ⟨hy, by rw [hf1, div_eq_zero_iff] at h0; linarith [h0.resolve_right hy.ne']⟩
      · left; left; left; right; exact ⟨hy, by rw [hf2, div_eq_zero_iff] at h0; linarith [h0.resolve_right (by positivity)]⟩
      · left; right; exact ⟨hy, by rw [hf3, div_eq_zero_iff] at h0; linarith [h0.resolve_right (by positivity)]⟩
    · have h0 := le_antisymm (hle h1) (hcl i hi).2
      rcases fin4_cases i with rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · left; left; left; left; right; rw [hf1, hf0] at h0; have := congrArg (· * z.2) h0; field_simp [hy.ne'] at this; exact ⟨hy, by linarith⟩
      · left; left; right; rw [hf2, hf0] at h0; have := congrArg (· * (2 * z.2)) h0; field_simp [hy.ne'] at this; exact ⟨hy, by linarith⟩
      · right; rw [hf3, hf0] at h0; have := congrArg (· * (2 * z.2)) h0; field_simp [hy.ne'] at this; exact ⟨hy, by linarith⟩
  exact measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (bkH3_plane_re_null 2) (bkH3_plane_re_null (-2)))
    (bkH3_hemisphere_null 1 0)) (bkH3_hemisphere_null (-1) 0)) (bkH3_hemisphere_null 1 2)) (bkH3_hemisphere_null (-1) 2))

private theorem bkH3DoubledOpen_measurable : MeasurableSet bkH3DoubledOpen := by
  rw [bkH3DoubledOpen, Set.ofPred_and]
  exact bkH3_open.measurableSet.inter (by
    simp only [Set.ofPred_forall]
    exact chamberFaces.measurableSet_biInter fun N _ =>
      measurableSet_lt (by simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h3Chart]; fun_prop) measurable_const)

private theorem bkH3DoubledOpen_ae_count :
    ∀ᵐ z ∂volume.restrict bkH3,
      (∑' γ : bkAppendixH3Subgroup 1, bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act γ.val z)) = 2 := by
  let bad := ⋃ g : bkAppendixH3Subgroup 1, bkH3Act g.val⁻¹ '' (bkH3DoubledClosed \ bkH3DoubledOpen)
  have hbad0 : volume bad = 0 := measure_iUnion_null fun g => bkH3Act_image_null g.val⁻¹ (fun _ h => h.1.1) bkH3Doubled_diff_null
  have hae : ∀ᵐ z ∂volume.restrict bkH3, z ∉ bad := by
    rw [ae_iff]; simp only [not_not]
    exact measure_mono_null (fun _ h => h) (le_antisymm ((Measure.restrict_le_self _).trans_eq hbad0) zero_le)
  have hneg1 : (-1 : BKH3Spin) ∈ bkAppendixH3Subgroup 1 := by
    obtain ⟨u, hu, hu'⟩ := spin_base_center
    exact (show u = -1 from Subtype.ext (hu'.trans (by simp))) ▸ hu
  filter_upwards [ae_restrict_mem bkH3_open.measurableSet, hae] with z hzb hznb
  obtain ⟨g, hg, hcl⟩ := chamber_cover _ (h3Chart_point hzb)
  have hmemC : bkH3Act g z ∈ bkH3DoubledClosed := ⟨bkH3Act_mem g hzb, by
    rw [h3Chart_action g hzb]; exact (chamberFaces_closed _ (bisectorHyperbolicAction_point g (h3Chart_point hzb)).1).mpr hcl⟩
  have hmemO : bkH3Act g z ∈ bkH3DoubledOpen := by
    by_contra hno; exact hznb (mem_iUnion.mpr ⟨⟨g, hg⟩, bkH3Act g z, ⟨hmemC, hno⟩, by rw [← bkH3Act_mul _ _ hzb, inv_mul_cancel, bkH3Act_one hzb]⟩)
  let g₁ : bkAppendixH3Subgroup 1 := ⟨g, hg⟩; let g₂ : bkAppendixH3Subgroup 1 := ⟨-1, hneg1⟩ * g₁
  have hne : g₁ ≠ g₂ := fun h => by
    have hv := congrArg (fun M : BKH3Spin => M 0 0) (congrArg (fun x : bkAppendixH3Subgroup 1 => (x * g₁⁻¹).val) h)
    simp [g₁, g₂] at hv; norm_num at hv
  have hiff (γ : bkAppendixH3Subgroup 1) : bkH3Act γ.val z ∈ bkH3DoubledOpen ↔ γ = g₁ ∨ γ = g₂ := by
    constructor
    · intro hγO
      have hact : bkH3Act (γ.val * g⁻¹) (bkH3Act g z) = bkH3Act γ.val z := by rw [← bkH3Act_mul _ _ hzb, mul_assoc, inv_mul_cancel, mul_one]
      have hγO' : doubledChamber (decodeSpin (bisectorHyperbolicAction (γ.val * g⁻¹) (h3Chart (bkH3Act g z)))) := by
        rw [← h3Chart_action _ hmemO.1, hact]; exact (chamberFaces_interior _ (h3Chart_point hγO.1).1).mp hγO.2
      rcases chamber_center _ (h3Chart_point hmemO.1) ((chamberFaces_interior _ (h3Chart_point hmemO.1).1).mp hmemO.2)
          (γ.val * g⁻¹) ((bkAppendixH3Subgroup 1).mul_mem γ.property ((bkAppendixH3Subgroup 1).inv_mem hg)) hγO' with h1 | h2
      · left; exact Subtype.ext (mul_inv_eq_one.mp (Subtype.ext (h1.trans (by simp))))
      · right; exact Subtype.ext (by
          have he : γ.val * g⁻¹ = -1 := Subtype.ext (h2.trans (by simp))
          calc γ.val = (γ.val * g⁻¹) * g := (inv_mul_cancel_right _ _).symm
            _ = (-1) * g := by rw [he])
    · rintro (rfl | rfl); exact hmemO
      change bkH3Act ((-1 : BKH3Spin) * g) z ∈ bkH3DoubledOpen; rwa [bkH3Act_mul _ _ hzb, bkH3Act_neg_one (bkH3Act_mem g hzb)]
  rw [tsum_eq_sum (s := ({g₁, g₂} : Finset (bkAppendixH3Subgroup 1))) fun γ hγ =>
      indicator_of_notMem (mt (hiff γ).mp (not_or.mpr (by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hγ))) _,
    Finset.sum_pair hne, indicator_of_mem ((hiff g₁).mpr (Or.inl rfl)), indicator_of_mem ((hiff g₂).mpr (Or.inr rfl))]
  simp; norm_num

private theorem bkH3DoubledOpen_split_lintegral (F : BKH3Coordinates → ℝ≥0∞) :
    (∫⁻ z in bkH3DoubledOpen, F z) =
      (∫⁻ z in h3SimpleChamber, F z) + (∫⁻ z in bkH3Act bkH3HalfTranslation⁻¹ '' h3SimpleChamber, F z) := by
  let H := bkH3Act bkH3HalfTranslation⁻¹ '' h3SimpleChamber
  have hHm := (bkH3Act_image_lintegral_hyp bkH3HalfTranslation⁻¹ h3_simple_chamber_measurable (fun _ h => h.1) (fun _ => 1)).1
  have hU : h3SimpleChamber ∪ H = bkH3DoubledClosed := by
    ext z; constructor
    · rintro (hz | ⟨w, hw, rfl⟩)
      · exact ⟨hz.1, (chamberFaces_closed _ (h3Chart_point hz.1).1).mpr fun i _ => ⟨hz.2 i, by linarith [hz.2 i, hz.2 0]⟩⟩
      · have hzb := bkH3Act_mem bkH3HalfTranslation⁻¹ hw.1; have hdec := bkH3HalfTranslation_decode hzb
        rw [← bkH3Act_mul _ _ hw.1, mul_inv_cancel, bkH3Act_one hw.1] at hdec
        have hfaces (j : Fin 4) : 0 ≤ realFace (realReflect 0 (decodeSpin (h3Chart (bkH3Act bkH3HalfTranslation⁻¹ w)))) j := by
          have hs := hw.2 (Equiv.swap (0 : Fin 4) 1 j); rw [hdec] at hs
          let y := realReflect 0 (decodeSpin (h3Chart (bkH3Act bkH3HalfTranslation⁻¹ w)))
          have hrf : realFace (y ∘ Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1 j) = realFace y j := by
            simp only [realFace, realHeight, Function.comp_apply, Equiv.swap_apply_def]; fin_cases j <;> norm_num <;> ring
          rwa [hrf] at hs
        have h0 : realFace (decodeSpin (h3Chart (bkH3Act bkH3HalfTranslation⁻¹ w))) 0 ≤ 0 := by
          have := hfaces 0; rw [realReflect_face_self] at this; linarith
        refine ⟨hzb, (chamberFaces_closed _ (h3Chart_point hzb).1).mpr fun i hi => ?_⟩
        have hi' := hfaces i; rw [realReflect_face_of_ne _ hi] at hi'; exact ⟨by linarith, hi'⟩
    · intro hz; have hcl := (chamberFaces_closed _ (h3Chart_point hz.1).1).mp hz.2
      rcases le_total 0 (realFace (decodeSpin (h3Chart z)) 0) with h0 | h0
      · exact Or.inl ⟨hz.1, fun i => if hi : i = 0 then hi ▸ h0 else (hcl i hi).1⟩
      · exact Or.inr ⟨bkH3Act bkH3HalfTranslation z, ⟨bkH3Act_mem _ hz.1, bkH3HalfTranslation_faces hz.1 hcl h0⟩,
          by rw [← bkH3Act_mul _ _ hz.1, inv_mul_cancel, bkH3Act_one hz.1]⟩
  have hinter : volume (h3SimpleChamber ∩ H) = 0 := by
    refine measure_mono_null (fun z ⟨hzS, w, hwS, hwz⟩ => ?_) (bkH3_plane_re_null 0); subst hwz
    have hact : bkH3Act bkH3HalfTranslation⁻¹ w = (w.1 - 2, w.2) := by
      have := bkH3HalfTranslation_act_eq (bkH3Act bkH3HalfTranslation⁻¹ w)
      rw [← bkH3Act_mul _ _ hwS.1, mul_inv_cancel, bkH3Act_one hwS.1] at this
      exact Prod.ext (by linear_combination -congrArg Prod.fst this) (congrArg Prod.snd this).symm
    have hzy : (0 : ℝ) < (bkH3Act bkH3HalfTranslation⁻¹ w).2 := hzS.1
    have hwy : (0 : ℝ) < w.2 := hwS.1
    have hx1 : 0 ≤ (bkH3Act bkH3HalfTranslation⁻¹ w).1.re :=
      (div_nonneg_iff.mp ((bkH3_realFace_formulas hzS.1).2.2.2.2.1 ▸ hzS.2 0)).elim And.left fun h => by linarith [hzy, h.2]
    have hx2 : 0 ≤ 2 - w.1.re :=
      (div_nonneg_iff.mp ((bkH3_realFace_formulas hwS.1).2.2.2.2.2.1 ▸ hwS.2 1)).elim And.left fun h => by linarith [hwy, h.2]
    exact ⟨hzS.1, by rw [hact] at hx1 ⊢; simp at hx1 ⊢; linarith⟩
  have hDO : bkH3DoubledOpen =ᵐ[volume] bkH3DoubledClosed :=
    ae_eq_set.mpr ⟨measure_mono_null (fun z hz => absurd ⟨hz.1.1, fun N hN => (hz.1.2 N hN).le⟩ hz.2) measure_empty, bkH3Doubled_diff_null⟩
  have hAe : (h3SimpleChamber \ H : Set BKH3Coordinates) =ᵐ[volume] h3SimpleChamber :=
    ae_eq_set.mpr ⟨measure_mono_null (fun z hz => absurd hz.1.1 hz.2) measure_empty,
      measure_mono_null (fun z hz => show z ∈ h3SimpleChamber ∩ H from ⟨hz.1, Classical.byContradiction fun hn => hz.2 ⟨hz.1, hn⟩⟩) hinter⟩
  rw [setLIntegral_congr hDO, ← hU, ← sdiff_union_self, lintegral_union hHm disjoint_sdiff_left,
    setLIntegral_congr hAe]

def bkCosetRep (q : ℕ) (x : BKAppendixQuotient q) : bkAppendixH3Subgroup 1 :=
  let r := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
  ⟨bkAppendixSpinEmbedding r.val, (SetLike.ext_iff.mp spin_level_one _).mpr ⟨r.val, r.property, rfl⟩⟩

private theorem bkAppendixSpinEmbedding_injective : Function.Injective bkAppendixSpinEmbedding := fun a b hab => by
  apply Subtype.ext; apply Matrix.ext; intro i j
  have h := congrArg (fun M : BKH3Spin => M.1 i j) hab
  simp only [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.SpecialLinearGroup.coe_mk, RingHom.mapMatrix_apply, Matrix.map_apply, GaussianInt.toComplex_def₂] at h
  have hre : ((a.1 i j).re : ℝ) = ((b.1 i j).re : ℝ) := congrArg Complex.re h
  have him : ((a.1 i j).im : ℝ) = ((b.1 i j).im : ℝ) := congrArg Complex.im h
  exact Zsqrtd.ext (Int.cast_injective hre) (Int.cast_injective him)

private theorem bkCoset_bijective (q : ℕ) [NeZero q] :
    Function.Bijective (fun p : BKAppendixQuotient q × bkAppendixH3Subgroup q =>
      (bkCosetRep q p.1)⁻¹ * (⟨p.2.val, h3Level_le q p.2.property⟩ : bkAppendixH3Subgroup 1)) := by
  constructor
  · rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ heq
    obtain ⟨b₁, ⟨_, hb₁K⟩, hk₁⟩ := k₁.property; obtain ⟨b₂, ⟨_, hb₂K⟩, hk₂⟩ := k₂.property
    let r₁ := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x₁)
    let r₂ := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x₂)
    have hGeq : r₁.val⁻¹ * b₁ = r₂.val⁻¹ * b₂ := bkAppendixSpinEmbedding_injective (by
      have hv := congrArg Subtype.val heq
      dsimp only [bkCosetRep] at hv
      change (bkAppendixSpinEmbedding r₁.val)⁻¹ * k₁.val = (bkAppendixSpinEmbedding r₂.val)⁻¹ * k₂.val at hv
      rw [← hk₁, ← hk₂, ← map_inv, ← map_inv, ← map_mul, ← map_mul] at hv
      exact hv)
    have hx : x₁ = x₂ := by
      have hred := congrArg (bkAppendixReduction q) hGeq
      rw [map_mul, map_mul, map_inv, map_inv, show bkAppendixReduction q b₁ = 1 from hb₁K,
        show bkAppendixReduction q b₂ = 1 from hb₂K, mul_one, mul_one, inv_inj] at hred
      have hr₁ := congrArg Subtype.val (Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x₁))
      have hr₂ := congrArg Subtype.val (Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x₂))
      exact Subtype.ext (hr₁.symm.trans (hred.trans hr₂))
    subst hx
    exact Prod.ext rfl (Subtype.ext (by simpa [mul_assoc] using congrArg (fun g : bkAppendixH3Subgroup 1 => (bkCosetRep q x₁ * g).val) heq))
  · intro γ
    obtain ⟨a, ha, hae⟩ := (SetLike.ext_iff.mp spin_level_one γ.val).mp γ.property
    let x : BKAppendixQuotient q := ((bkAppendixReduction q).subgroupMap bkAppendixGroup ⟨a, ha⟩)⁻¹
    let r := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
    have hr : bkAppendixReduction q r.val = (bkAppendixReduction q a)⁻¹ := by
      simpa [x] using congrArg Subtype.val (Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x))
    refine ⟨(x, ⟨bkAppendixSpinEmbedding (r.val * a), ⟨r.val * a, ⟨bkAppendixGroup.mul_mem r.property ha, by
      change bkAppendixReduction q (r.val * a) = 1; rw [map_mul, hr, inv_mul_cancel]⟩, rfl⟩⟩), Subtype.ext ?_⟩
    change (bkAppendixSpinEmbedding r.val)⁻¹ * bkAppendixSpinEmbedding (r.val * a) = γ.val
    rw [map_mul, ← mul_assoc, inv_mul_cancel, one_mul, hae]

/-- Exact unfolding identity relating any level-`q` fundamental domain `D_q` to the fibre sum over
`BKAppendixQuotient q` on the open doubled chamber `bkH3DoubledOpen`. -/
theorem bkH3_level_q_unfold_chamber (q : ℕ) [NeZero q]
    {D_q : Set BKH3Coordinates} (hDq : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q)
    {G : BKH3Coordinates → ℝ≥0∞} (hGm : Measurable G)
    (hGinv : ∀ (k : bkAppendixH3Subgroup q) (z : BKH3Coordinates), z ∈ bkH3 → G (bkH3Act k.val z) = G z) :
    (2 : ℝ≥0∞) * (∫⁻ z in D_q, G z * ENNReal.ofReal (1 / z.2 ^ 3)) =
      (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) *
        ∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) *
          ENNReal.ofReal (1 / z.2 ^ 3) := by
  let _ := h3Level_countable q
  let Sx (x : BKAppendixQuotient q) := bkH3Act (bkCosetRep q x).val '' bkH3DoubledOpen
  have hSxm (x : BKAppendixQuotient q) : MeasurableSet (Sx x) :=
    (bkH3Act_image_lintegral_hyp _ bkH3DoubledOpen_measurable (fun _ h => h.1) (fun _ => 1)).1
  let H (w : BKH3Coordinates) : ℝ≥0∞ := (∑ x : BKAppendixQuotient q, (Sx x).indicator 1 w) * G w
  have hHm : Measurable H :=
    (Finset.measurable_sum Finset.univ fun x _ => (measurable_const : Measurable (1 : BKH3Coordinates → ℝ≥0∞)).indicator (hSxm x)).mul hGm
  have hunf := bkH3_unfold_lintegral hDq hHm
  let φ : BKAppendixQuotient q × bkAppendixH3Subgroup q → bkAppendixH3Subgroup 1 :=
    fun p => (bkCosetRep q p.1)⁻¹ * ⟨p.2.val, h3Level_le q p.2.property⟩
  have hLHS : (∫⁻ z in D_q, (∑' k : bkAppendixH3Subgroup q, H (bkH3Act k.val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) =
      (2 : ℝ≥0∞) * ∫⁻ z in D_q, G z * ENNReal.ofReal (1 / z.2 ^ 3) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hDq.1, ae_restrict_of_ae_restrict_of_subset hDq.2.1 bkH3DoubledOpen_ae_count] with z hz hcnt
    have hzb := hDq.2.1 hz
    have hterm (k : bkAppendixH3Subgroup q) : H (bkH3Act k.val z) =
        (∑ x : BKAppendixQuotient q, bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act (φ (x, k)).val z)) * G z := by
      dsimp [H]; rw [hGinv k z hzb]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      have hmem : bkH3Act k.val z ∈ Sx x ↔ bkH3Act (φ (x, k)).val z ∈ bkH3DoubledOpen :=
        ⟨fun ⟨w, hw, hwk⟩ => by
          change bkH3Act ((bkCosetRep q x).val⁻¹ * k.val) z ∈ bkH3DoubledOpen
          rwa [bkH3Act_mul _ _ hzb, ← hwk, ← bkH3Act_mul _ _ hw.1, inv_mul_cancel, bkH3Act_one hw.1],
         fun hO => ⟨bkH3Act (φ (x, k)).val z, hO, by
          change bkH3Act (bkCosetRep q x).val (bkH3Act ((bkCosetRep q x).val⁻¹ * k.val) z) = bkH3Act k.val z
          rw [← bkH3Act_mul _ _ hzb, ← mul_assoc, mul_inv_cancel, one_mul]⟩⟩
      by_cases h1 : bkH3Act k.val z ∈ Sx x
      · rw [indicator_of_mem h1, indicator_of_mem (hmem.mp h1)]; rfl
      · rw [indicator_of_notMem h1, indicator_of_notMem (mt hmem.mpr h1)]
    simp_rw [hterm, ENNReal.tsum_mul_right, mul_assoc]; congr 1
    have hprod : (∑' k : bkAppendixH3Subgroup q, ∑ x : BKAppendixQuotient q,
        bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act (φ (x, k)).val z)) =
        ∑' p : BKAppendixQuotient q × bkAppendixH3Subgroup q,
          bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act (φ p).val z) := by
      rw [← (Equiv.prodComm (bkAppendixH3Subgroup q) (BKAppendixQuotient q)).tsum_eq
        (fun p => bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act (φ p).val z)),
        tsum_prod']
      exact tsum_congr fun k => (tsum_fintype _).symm
    have hbij := (Equiv.ofBijective φ (bkCoset_bijective q)).tsum_eq
      (fun γ => bkH3DoubledOpen.indicator (1 : BKH3Coordinates → ℝ≥0∞) (bkH3Act γ.val z))
    dsimp only [Equiv.ofBijective_apply] at hbij
    rw [hprod, hbij, hcnt]
  have hRHS : (∫⁻ w in bkH3, H w * ENNReal.ofReal (1 / w.2 ^ 3)) =
      ∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) *
        ENNReal.ofReal (1 / z.2 ^ 3) := by
    have hsum1 : (fun w => H w * ENNReal.ofReal (1 / w.2 ^ 3)) =
        fun w => ∑ x : BKAppendixQuotient q, (Sx x).indicator 1 w * (G w * ENNReal.ofReal (1 / w.2 ^ 3)) := by
      funext w; dsimp [H]; rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hm1 (x : BKAppendixQuotient q) :
        Measurable (fun w : BKH3Coordinates => (Sx x).indicator 1 w * (G w * ENNReal.ofReal (1 / w.2 ^ 3))) :=
      ((measurable_const : Measurable (1 : BKH3Coordinates → ℝ≥0∞)).indicator (hSxm x)).mul
        (hGm.mul (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3))))
    rw [hsum1, lintegral_finsetSum _ fun x _ => hm1 x]
    have hterm (x : BKAppendixQuotient q) :
        (∫⁻ w in bkH3, (Sx x).indicator 1 w * (G w * ENNReal.ofReal (1 / w.2 ^ 3))) =
          ∫⁻ z in bkH3DoubledOpen, G (bkH3Act (bkCosetRep q x).val z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
      have hsub : Sx x ⊆ bkH3 := by rintro _ ⟨w, hw, rfl⟩; exact bkH3Act_mem _ hw.1
      rw [← (bkH3Act_image_lintegral_hyp (bkCosetRep q x).val bkH3DoubledOpen_measurable (fun _ h => h.1) G).2,
        ← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator (hSxm x)]
      exact lintegral_congr fun w => by by_cases hw : w ∈ Sx x <;> simp [hw]
    simp_rw [hterm]
    have hm2 (x : BKAppendixQuotient q) :
        Measurable (fun z : BKH3Coordinates => G (bkH3Act (bkCosetRep q x).val z) * ENNReal.ofReal (1 / z.2 ^ 3)) :=
      (hGm.comp (measurable_bkH3Act _)).mul
        (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3)))
    rw [← lintegral_finsetSum _ fun x _ => hm2 x]
    exact lintegral_congr fun z => (Finset.sum_mul _ _ _).symm
  rwa [hLHS, hRHS] at hunf

private theorem bkH3_level_one_integral_eq {D₁ D₂ : Set BKH3Coordinates}
    (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) (hD₂ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₂)
    {H : BKH3Coordinates → ℝ} (hHc : ContinuousOn H bkH3) (hHnn : ∀ z ∈ bkH3, 0 ≤ H z)
    (hHinv : bkH3Invariant (bkAppendixH3Subgroup 1) H) :
    (IntegrableOn (fun z => H z / z.2 ^ 3) D₁ ↔ IntegrableOn (fun z => H z / z.2 ^ 3) D₂) ∧
      (∫ z in D₁, H z / z.2 ^ 3) = ∫ z in D₂, H z / z.2 ^ 3 := by
  let G := bkH3.indicator fun z => ENNReal.ofReal (H z)
  have h1 := bkH3_level_q_unfold_chamber 1 hD₁ (bkH3_measurable_indicator_of_contOn hHc)
    (fun k z hz => by simp [hz, bkH3Act_mem k.val hz, hHinv k z hz])
  have h2 := bkH3_level_q_unfold_chamber 1 hD₂ (bkH3_measurable_indicator_of_contOn hHc)
    (fun k z hz => by simp [hz, bkH3Act_mem k.val hz, hHinv k z hz])
  have hlint : (∫⁻ z in D₁, ENNReal.ofReal (H z / z.2 ^ 3)) = ∫⁻ z in D₂, ENNReal.ofReal (H z / z.2 ^ 3) := by
    have heq := (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp (h1.trans h2.symm)
    have hconv (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
        (∫⁻ z in D, ENNReal.ofReal (H z / z.2 ^ 3)) = ∫⁻ z in D, G z * ENNReal.ofReal (1 / z.2 ^ 3) :=
      setLIntegral_congr_fun hD.1 fun z hz => by
        dsimp only [G]; rw [indicator_of_mem (hD.2.1 hz), ← ENNReal.ofReal_mul (hHnn z (hD.2.1 hz)), mul_one_div]
    rw [hconv D₁ hD₁, hconv D₂ hD₂, heq]
  have hc (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
      ContinuousOn (fun z => H z / z.2 ^ 3) D :=
    (hHc.mono hD.2.1).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt (hD.2.1 hz))
  have hnn (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
      ∀ z ∈ D, 0 ≤ H z / z.2 ^ 3 := fun z hz => div_nonneg (hHnn z (hD.2.1 hz)) (pow_pos (hD.2.1 hz) 3).le
  refine ⟨⟨fun h => bkH3_integrableOn_of_lintegral hD₂.1 (hc D₂ hD₂) (hnn D₂ hD₂) (hlint ▸ bkH3_lintegral_lt_top_of_integrable hD₁.1 (hnn D₁ hD₁) h),
           fun h => bkH3_integrableOn_of_lintegral hD₁.1 (hc D₁ hD₁) (hnn D₁ hD₁) (hlint.symm ▸ bkH3_lintegral_lt_top_of_integrable hD₂.1 (hnn D₂ hD₂) h)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hD₁.1] with z hz; exact hnn D₁ hD₁ z hz) ((hc D₁ hD₁).aestronglyMeasurable hD₁.1),
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hD₂.1] with z hz; exact hnn D₂ hD₂ z hz) ((hc D₂ hD₂).aestronglyMeasurable hD₂.1), hlint]

private theorem bkH3_level_one_energy_eq {D₁ D₂ : Set BKH3Coordinates}
    (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) (hD₂ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₂)
    {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup 1) f) :
    (IntegrableOn (bkH3EnergyDensity f) D₁ ↔ IntegrableOn (bkH3EnergyDensity f) D₂) ∧
      (∫ z in D₁, bkH3EnergyDensity f z) = ∫ z in D₂, bkH3EnergyDensity f z := by
  have hGc : ContinuousOn (bkH3GradSq f) bkH3 :=
    (continuous_snd.pow 2).continuousOn.mul (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hf).continuousOn).pow 2)
  have hGinv : bkH3Invariant (bkAppendixH3Subgroup 1) (bkH3GradSq f) := fun g z hz => by
    rw [← bkH3GradSq_comp_act g.val hz ((hf.differentiableOn (by simp) _ (bkH3Act_mem g.val hz)).differentiableAt (bkH3_open.mem_nhds (bkH3Act_mem g.val hz)))]
    have hev : (fun w => f (bkH3Act g.val w)) =ᶠ[𝓝 z] f := Filter.eventually_of_mem (bkH3_open.mem_nhds hz) fun w hw => hfInv g w hw
    unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq]
  have heq (D : Set BKH3Coordinates) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
      EqOn (bkH3EnergyDensity f) (fun z => bkH3GradSq f z / z.2 ^ 3) D := fun z hz => bkH3EnergyDensity_eq_gradSq f (hD.2.1 hz)
  obtain ⟨hI, hE⟩ := bkH3_level_one_integral_eq hD₁ hD₂ hGc (fun _ _ => bkH3GradSq_nonneg f _) hGinv
  exact ⟨⟨fun h => (hI.mp (h.congr_fun (heq D₁ hD₁) hD₁.1)).congr_fun (heq D₂ hD₂).symm hD₂.1,
          fun h => (hI.mpr (h.congr_fun (heq D₂ hD₂) hD₂.1)).congr_fun (heq D₁ hD₁).symm hD₁.1⟩,
    by rw [setIntegral_congr_fun hD₁.1 (heq D₁ hD₁), setIntegral_congr_fun hD₂.1 (heq D₂ hD₂), hE]⟩

private theorem bkH3_level_one_scalarProduct_eq {D₁ D₂ : Set BKH3Coordinates}
    (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) (hD₂ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₂)
    {f g : BKH3Coordinates → ℝ} (hf : ContinuousOn f bkH3) (hg : ContinuousOn g bkH3)
    (hfInv : bkH3Invariant (bkAppendixH3Subgroup 1) f) (hgInv : bkH3Invariant (bkAppendixH3Subgroup 1) g)
    (hInt₁ : IntegrableOn (fun z => f z * g z / z.2 ^ 3) D₁) :
    IntegrableOn (fun z => f z * g z / z.2 ^ 3) D₂ ∧ bkH3ScalarProduct D₁ f g = bkH3ScalarProduct D₂ f g := by
  let P z := max (f z * g z) 0; let Q z := max (-(f z * g z)) 0
  have hmk (H : BKH3Coordinates → ℝ) (hHc : ContinuousOn H bkH3) (hle : ∀ z, 0 ≤ H z ∧ H z ≤ |f z * g z|) :
      IntegrableOn (fun z => H z / z.2 ^ 3) D₁ :=
    hInt₁.norm.mono' (((hHc.mono hD₁.2.1).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt (hD₁.2.1 hz))).aestronglyMeasurable hD₁.1)
      (by filter_upwards [ae_restrict_mem hD₁.1] with z hz
          have hy : 0 < z.2 ^ 3 := pow_pos (hD₁.2.1 hz) 3
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hle z).1 hy.le), Real.norm_eq_abs, abs_div, abs_of_pos hy]
          exact div_le_div_of_nonneg_right (hle z).2 hy.le)
  have hPc : ContinuousOn P bkH3 := (hf.mul hg).sup continuousOn_const
  have hQc : ContinuousOn Q bkH3 := (hf.mul hg).neg.sup continuousOn_const
  have hP1 := hmk P hPc fun z => ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  have hQ1 := hmk Q hQc fun z => ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  obtain ⟨hPI, hPE⟩ := bkH3_level_one_integral_eq hD₁ hD₂ hPc
    (fun _ _ => le_max_right _ _) (fun k z hz => by dsimp [P]; rw [hfInv k z hz, hgInv k z hz])
  obtain ⟨hQI, hQE⟩ := bkH3_level_one_integral_eq hD₁ hD₂ hQc
    (fun _ _ => le_max_right _ _) (fun k z hz => by dsimp [Q]; rw [hfInv k z hz, hgInv k z hz])
  have hsub z : f z * g z / z.2 ^ 3 = P z / z.2 ^ 3 - Q z / z.2 ^ 3 := by
    rw [← sub_div]; congr 1; dsimp [P, Q]; rcases le_total 0 (f z * g z) with h | h <;> simp [h]
  refine ⟨((hPI.mp hP1).sub (hQI.mp hQ1)).congr_fun (fun z _ => (hsub z).symm) hD₂.1, ?_⟩
  unfold bkH3ScalarProduct
  rw [setIntegral_congr_fun hD₁.1 fun z _ => hsub z, setIntegral_congr_fun hD₂.1 fun z _ => hsub z,
    integral_sub hP1 hQ1, integral_sub (hPI.mp hP1) (hQI.mp hQ1), hPE, hQE]

/-! ### Section 2: Explicit 4-funnel + 6-cusp decomposition of `h3SimpleChamber` -/

def bkCoord (z : BKH3Coordinates) : RealQuad := decodeSpin (h3Chart z)
def bkSimpleConvexCore : Set BKH3Coordinates := {z | z ∈ h3SimpleChamber ∧ ∀ i : Fin 4, 0 ≤ bkCoord z i}
def bkSimpleFunnel (k : Fin 4) : Set BKH3Coordinates := {z | z ∈ h3SimpleChamber ∧ bkCoord z k < 0}
def bkSimpleCusp (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : Set BKH3Coordinates :=
  {z | z ∈ bkSimpleConvexCore ∧ bkCoord z p.1.1 + bkCoord z p.1.2 < 1 / 3}
def bkSimpleBaseCore : Set BKH3Coordinates :=
  {z | z ∈ bkSimpleConvexCore ∧ ∀ i j : Fin 4, i ≠ j → 1 / 3 ≤ bkCoord z i + bkCoord z j}

private theorem bkCoord_quad_eq_one {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    realHeight (bkCoord z) ^ 2 - 2 * (bkCoord z 0 ^ 2 + bkCoord z 1 ^ 2 + bkCoord z 2 ^ 2 + bkCoord z 3 ^ 2) = 1 := by
  have hdet := encodeSpin_det (bkCoord z)
  rw [bkCoord, encodeSpin_decodeSpin _ (h3Chart_point hz).1, (h3Chart_point hz).2.2] at hdet
  have hre := congrArg Complex.re hdet; simp only [Complex.one_re, Complex.ofReal_re] at hre
  unfold bkCoord; linarith

private theorem bkCoord_pair_pos {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber) {i j : Fin 4} (hij : i ≠ j) :
    0 < bkCoord z i + bkCoord z j := by
  have hQ := bkCoord_quad_eq_one hz.1
  have hH : 0 < realHeight (bkCoord z) := h3_simple_chamber_realHeight_pos hz
  have hst : 0 < (bkCoord z i + bkCoord z j) * (realHeight (bkCoord z) - (bkCoord z i + bkCoord z j)) := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact (hij rfl).elim |
        (unfold realHeight at hQ ⊢; nlinarith only [hQ,
          sq_nonneg (bkCoord z 0 - bkCoord z 1), sq_nonneg (bkCoord z 0 - bkCoord z 2),
          sq_nonneg (bkCoord z 0 - bkCoord z 3), sq_nonneg (bkCoord z 1 - bkCoord z 2),
          sq_nonneg (bkCoord z 1 - bkCoord z 3), sq_nonneg (bkCoord z 2 - bkCoord z 3)])
  nlinarith only [hst, hH]

private theorem bkSimpleFunnel_disjoint : Pairwise (Function.onFun Disjoint bkSimpleFunnel) :=
  fun _ _ hij => disjoint_left.mpr fun _ hi hj => by linarith [bkCoord_pair_pos hi.1 hij, hi.2, hj.2]

private theorem bkCoord_perm_act (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    {z : BKH3Coordinates} (hz : z ∈ bkH3) : bkCoord (bkH3Act g z) = bkCoord z ∘ σ := by
  unfold bkCoord; rw [h3Chart_action g hz]
  conv_lhs => rw [← encodeSpin_decodeSpin _ (h3Chart_point hz).1]
  rw [hg, decodeSpin_encodeSpin]

private theorem bkSimpleCusp_north_eq :
    bkSimpleCusp ⟨(2, 3), by decide⟩ = {w : ℂ | w.re ∈ Icc (0 : ℝ) 2 ∧ w.im ∈ Icc (0 : ℝ) 2} ×ˢ Ioi (3 : ℝ) := by
  ext z; constructor
  · rintro ⟨⟨hzS, hnn⟩, hlt⟩
    obtain ⟨hx3, hx2, _, _, hf0, hf1, _, _⟩ := bkH3_realFace_formulas hzS.1
    have hy : 0 < z.2 := hzS.1
    rw [show bkCoord z 2 + bkCoord z 3 = 1 / z.2 from h3_decodeSpin_tail_sum z] at hlt
    have hy3 : 3 < z.2 := by linarith [(div_lt_div_iff₀ hy (by norm_num : (0 : ℝ) < 3)).mp hlt]
    have hdiv (a b : ℝ) (hb : 0 < b) (h : 0 ≤ a / b) : 0 ≤ a := (div_nonneg_iff.mp h).elim And.left fun h => by linarith [h.2]
    unfold bkCoord at hnn
    exact ⟨⟨⟨hdiv _ _ hy (hf0 ▸ hzS.2 0), by linarith [hdiv _ _ hy (hf1 ▸ hzS.2 1)]⟩,
      ⟨hdiv _ _ (by positivity : (0 : ℝ) < 2 * z.2) (hx3 ▸ hnn 3),
       by linarith [hdiv _ _ (by positivity : (0 : ℝ) < 2 * z.2) (hx2 ▸ hnn 2)]⟩⟩, hy3⟩
  · rintro ⟨⟨⟨hre0, hre2⟩, ⟨him0, him2⟩⟩, hy3⟩
    have hy3' : 3 < z.2 := hy3
    have hy : 0 < z.2 := by linarith
    obtain ⟨hx3, hx2, hx1, hx0, hf0, hf1, hf2, hf3⟩ := bkH3_realFace_formulas hy
    have hy1 : 1 ≤ z.2 ^ 2 := by nlinarith only [hy3']
    refine ⟨⟨⟨hy, fun i => ?_⟩, fun i => ?_⟩, ?_⟩
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [hf0]; positivity
      · rw [hf1]; exact div_nonneg (by linarith) hy.le
      · rw [hf2]; exact div_nonneg (by nlinarith only [hy1, sq_nonneg (z.1.re - 1), sq_nonneg z.1.im]) (by positivity)
      · rw [hf3]; exact div_nonneg (by nlinarith only [hy1, sq_nonneg (z.1.re - 1), sq_nonneg (z.1.im - 2)]) (by positivity)
    · rcases fin4_cases i with rfl | rfl | rfl | rfl
      · rw [bkCoord, hx0]; exact div_nonneg (by nlinarith only [hy1, sq_nonneg (z.1.re - 2), sq_nonneg (z.1.im - 1)]) (by positivity)
      · rw [bkCoord, hx1]; exact div_nonneg (by nlinarith only [hy1, sq_nonneg z.1.re, sq_nonneg (z.1.im - 1)]) (by positivity)
      · rw [bkCoord, hx2]; exact div_nonneg (by linarith) (by positivity)
      · rw [bkCoord, hx3]; positivity
    · change decodeSpin (h3Chart z) 2 + decodeSpin (h3Chart z) 3 < 1 / 3
      rw [h3_decodeSpin_tail_sum]; exact (div_lt_div_iff₀ hy (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)

private theorem bkSimpleCusp_north_other_ge {z : BKH3Coordinates}
    (hz : z ∈ bkSimpleCusp ⟨(2, 3), by decide⟩) {i j : Fin 4} (hij : i ≠ j)
    (hne : ¬ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) : 1 / 3 ≤ bkCoord z i + bkCoord z j := by
  have hy3 : 3 < z.2 := (bkSimpleCusp_north_eq ▸ hz).2; have hy : 0 < z.2 := by linarith
  obtain ⟨_, _, hx1, hx0, _, _, _, _⟩ := bkH3_realFace_formulas hy
  have h0 : 1 / 3 ≤ bkCoord z 0 := by
    rw [bkCoord, hx0, le_div_iff₀ (by positivity)]
    nlinarith only [hy3, sq_nonneg (z.1.re - 2), sq_nonneg (z.1.im - 1)]
  have h1 : 1 / 3 ≤ bkCoord z 1 := by
    rw [bkCoord, hx1, le_div_iff₀ (by positivity)]
    nlinarith only [hy3, sq_nonneg z.1.re, sq_nonneg (z.1.im - 1)]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp at hij hne <;> linarith [hz.1.2 0, hz.1.2 1, hz.1.2 2, hz.1.2 3]

private theorem bkSimpleCusp_disjoint : Pairwise (Function.onFun Disjoint bkSimpleCusp) := by
  intro p q hpq; refine disjoint_left.mpr fun z hzp hzq => ?_
  obtain ⟨g, σ, _, hσ, hg⟩ := h3_permute_pair_even p.1.1 p.1.2 (ne_of_lt p.2)
  have hc := bkCoord_perm_act g σ hg hzp.1.1.1
  have hH : realHeight (bkCoord z ∘ σ) = realHeight (bkCoord z) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ (bkCoord z)
  have hgz : bkH3Act g z ∈ bkSimpleCusp ⟨(2, 3), by decide⟩ :=
    ⟨⟨⟨bkH3Act_mem g hzp.1.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hzp.1.1.2 (σ i)⟩,
      fun i => by rw [hc]; exact hzp.1.2 (σ i)⟩, by
      rw [hc]; simp only [Function.comp_apply]; rcases hσ with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [a, b]; rw [a, b, add_comm]] <;> exact hzp.2⟩
  have hge := bkSimpleCusp_north_other_ge hgz (i := σ.symm q.1.1) (j := σ.symm q.1.2)
    (fun h => (ne_of_lt q.2) (σ.symm.injective h)) (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h1' := (Equiv.symm_apply_eq σ).mp h1; have h2' := (Equiv.symm_apply_eq σ).mp h2
        rcases hσ with ⟨a, b⟩ | ⟨a, b⟩
        · exact hpq (Subtype.ext (Prod.ext (h1'.trans a).symm (h2'.trans b).symm))
        · have hp := p.2; have hq := q.2; rw [h1', a, h2', b] at hq; exact absurd (hp.trans hq) (lt_irrefl _)
      · have h1' := (Equiv.symm_apply_eq σ).mp h1; have h2' := (Equiv.symm_apply_eq σ).mp h2
        rcases hσ with ⟨a, b⟩ | ⟨a, b⟩
        · have hp := p.2; have hq := q.2; rw [h1', b, h2', a] at hq; exact absurd (hp.trans hq) (lt_irrefl _)
        · exact hpq (Subtype.ext (Prod.ext (h1'.trans b).symm (h2'.trans a).symm)))
  rw [hc] at hge; simp only [Function.comp_apply, Equiv.apply_symm_apply] at hge; linarith [hzq.2]

private theorem bkSimpleBaseCore_height_le {z : BKH3Coordinates} (hz : z ∈ bkSimpleBaseCore) :
    h3Height z ≤ 60 ∧ h3Height (bkH3Act bkH3HalfTranslation⁻¹ z) ≤ 300 := by
  let x := bkCoord z; let σ := Tuple.sort x; let y : RealQuad := x ∘ σ
  have hmono := Tuple.monotone_sort x
  have h01 : y 0 ≤ y 1 := hmono (by decide); have h12 : y 1 ≤ y 2 := hmono (by decide); have h23 : y 2 ≤ y 3 := hmono (by decide)
  have hyH : realHeight y = realHeight x := by simpa [y, realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ x
  have hyQ : realHeight y ^ 2 - 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = 1 := by
    rw [hyH, show y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 by
      simpa [y, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ (fun i => x i ^ 2)]
    exact bkCoord_quad_eq_one hz.1.1.1
  have hy0 : 0 ≤ y 0 := hz.1.2 (σ 0); have hf3 : 0 ≤ realFace y 3 := by rw [realFace, hyH]; exact hz.1.1.2 (σ 3)
  have ha_ge : 1 / 3 ≤ y 0 + y 1 := hz.2 (σ 0) (σ 1) (fun h => by have := σ.injective h; norm_num at this)
  set a := y 0 + y 1; set v := y 1 - y 0; set w := y 2 - y 1; set t := y 3 - y 2
  have hid : 2 * a ^ 2 + v * (2 * a - v) + 4 * a * w + t * (2 * a - t) = 1 := by unfold realHeight at hyQ; dsimp [a, v, w, t]; linarith
  have ht_le : t ≤ a := by unfold realFace realHeight at hf3; dsimp [a, t]; linarith
  have hv_nn : 0 ≤ v * (2 * a - v) := mul_nonneg (by linarith) (by linarith)
  have hw_nn : 0 ≤ 4 * a * w := mul_nonneg (by linarith) (by linarith)
  have ht_nn : 0 ≤ t * (2 * a - t) := mul_nonneg (by linarith) (by linarith)
  have ha_le : a ≤ 1 := by nlinarith only [hid, hv_nn, hw_nn, ht_nn]
  have hw_le : w ≤ 3 / 4 := by nlinarith only [hid, hv_nn, ht_nn, ha_ge, sq_nonneg a]
  have hh60 : h3Height z ≤ 60 := (h3_simple_chamber_height_le hz.1.1).trans (by
    have hrx : realHeight (decodeSpin (h3Chart z)) ≤ 6 := by
      change realHeight x ≤ 6; rw [← hyH]; unfold realHeight; dsimp [a, v, w, t] at *; linarith
    linarith)
  refine ⟨hh60, ?_⟩
  have hact : bkH3Act bkH3HalfTranslation⁻¹ z = (z.1 - 2, z.2) := by
    have := bkH3HalfTranslation_act_eq (bkH3Act bkH3HalfTranslation⁻¹ z)
    rw [← bkH3Act_mul _ _ hz.1.1.1, mul_inv_cancel, bkH3Act_one hz.1.1.1] at this
    exact Prod.ext (by linear_combination -congrArg Prod.fst this) (congrArg Prod.snd this).symm
  rw [hact]; have hy : 0 < z.2 := hz.1.1.1
  have hre0 : 0 ≤ z.1.re :=
    (div_nonneg_iff.mp ((bkH3_realFace_formulas hy).2.2.2.2.1 ▸ hz.1.1.2 0)).elim And.left fun h => by linarith [hy, h.2]
  have h1y : 1 / z.2 ≤ h3Height z := by unfold h3Height; linarith [show 0 ≤ (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 by positivity]
  have hdiff : h3Height (z.1 - 2, z.2) ≤ h3Height z + 4 / z.2 := by
    unfold h3Height; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero]
    have hle := div_le_div_of_nonneg_right (show (z.1.re - 2) * (z.1.re - 2) + z.1.im * z.1.im + z.2 ^ 2 ≤
      (z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) + 4 by nlinarith only [hre0]) hy.le
    rw [add_div (z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) 4 z.2] at hle; linarith
  linarith [show 4 / z.2 = 4 * (1 / z.2) by ring]

private theorem bkSimpleNorthCross_subset_baseCore {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 2 ∧ w.im ∈ Icc (0 : ℝ) 2) : (w, (3 : ℝ)) ∈ bkSimpleBaseCore := by
  have hy : (0 : ℝ) < 3 := by norm_num
  obtain ⟨hx3, hx2, hx1, hx0, hf0, hf1, hf2, hf3⟩ := bkH3_realFace_formulas (z := (w, 3)) hy
  have hS : (w, (3 : ℝ)) ∈ h3SimpleChamber := ⟨hy, fun i => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [hf0]; exact div_nonneg hw.1.1 hy.le
    · rw [hf1]; exact div_nonneg (by linarith [hw.1.2]) hy.le
    · rw [hf2]; exact div_nonneg (by nlinarith only [sq_nonneg (w.re - 1), sq_nonneg w.im]) (by positivity)
    · rw [hf3]; exact div_nonneg (by nlinarith only [sq_nonneg (w.re - 1), sq_nonneg (w.im - 2)]) (by positivity)⟩
  have hnn : ∀ i : Fin 4, 0 ≤ bkCoord (w, 3) i := fun i => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [bkCoord, hx0]; exact div_nonneg (by nlinarith only [sq_nonneg (w.re - 2), sq_nonneg (w.im - 1)]) (by positivity)
    · rw [bkCoord, hx1]; exact div_nonneg (by nlinarith only [sq_nonneg w.re, sq_nonneg (w.im - 1)]) (by positivity)
    · rw [bkCoord, hx2]; exact div_nonneg (by linarith [hw.2.2]) (by positivity)
    · rw [bkCoord, hx3]; exact div_nonneg hw.2.1 (by positivity)
  have h0ge : 1 / 3 ≤ bkCoord (w, 3) 0 := by rw [bkCoord, hx0]; exact (le_div_iff₀ (by norm_num)).mpr (by nlinarith only [sq_nonneg (w.re - 2), sq_nonneg (w.im - 1)])
  have h1ge : 1 / 3 ≤ bkCoord (w, 3) 1 := by rw [bkCoord, hx1]; exact (le_div_iff₀ (by norm_num)).mpr (by nlinarith only [sq_nonneg w.re, sq_nonneg (w.im - 1)])
  have h23 : bkCoord (w, 3) 2 + bkCoord (w, 3) 3 = 1 / 3 := h3_decodeSpin_tail_sum (w, 3)
  exact ⟨⟨hS, hnn⟩, fun i j hij => by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp at hij <;> linarith [hnn 0, hnn 1, hnn 2, hnn 3]⟩

/-! ### Section 3: Constant-1 Hardy on cusps, funnels, and `h3SimpleChamber` -/

private theorem bkCoord_measurable (i : Fin 4) : Measurable (fun z => bkCoord z i) := by
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp only [bkCoord, decodeSpin, h3Chart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

private theorem bkSimpleCusp_measurable (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : MeasurableSet (bkSimpleCusp p) := by
  unfold bkSimpleCusp bkSimpleConvexCore
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (h3_simple_chamber_measurable.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const (bkCoord_measurable i))).inter
    (measurableSet_lt ((bkCoord_measurable p.1.1).add (bkCoord_measurable p.1.2)) measurable_const)

private theorem bkSimpleFunnel_measurable (k : Fin 4) : MeasurableSet (bkSimpleFunnel k) := by
  rw [bkSimpleFunnel, Set.ofPred_and]
  exact h3_simple_chamber_measurable.inter (measurableSet_lt (bkCoord_measurable k) measurable_const)

private theorem bkH3_north_cusp_hardy {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    (hzero : ∀ z ∈ bkSimpleBaseCore, g z = 0)
    (hEn : IntegrableOn (bkH3EnergyDensity g) (bkSimpleCusp ⟨(2, 3), by decide⟩)) :
    (∫⁻ z in bkSimpleCusp ⟨(2, 3), by decide⟩, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in bkSimpleCusp ⟨(2, 3), by decide⟩, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  let S : Set ℂ := {w : ℂ | w.re ∈ Icc (0 : ℝ) 2 ∧ w.im ∈ Icc (0 : ℝ) 2}
  have hSm : MeasurableSet S := (Complex.continuous_re.measurable measurableSet_Icc).inter (Complex.continuous_im.measurable measurableSet_Icc)
  rw [bkSimpleCusp_north_eq] at hEn ⊢
  obtain ⟨hInt, hle⟩ := bkH3_cusp_hardy (y₀ := 3) (by norm_num) hSm hg
    (fun w hw => hzero (w, 3) (bkSimpleNorthCross_subset_baseCore hw)) hEn
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (by filter_upwards [ae_restrict_mem (hSm.prod measurableSet_Ioi)] with z hz; exact div_nonneg (sq_nonneg _) (pow_pos (by linarith [mem_Ioi.mp hz.2] : (0 : ℝ) < z.2) 3).le),
      ← ofReal_integral_eq_lintegral_ofReal hEn (by filter_upwards [ae_restrict_mem (hSm.prod measurableSet_Ioi)] with z hz; exact bkH3EnergyDensity_nonneg g (by linarith [mem_Ioi.mp hz.2] : (0 : ℝ) < z.2))]
  exact ENNReal.ofReal_le_ofReal hle

private theorem bk_action_mul (a b : BisectorSL2) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    bisectorHyperbolicAction (a * b) X = bisectorHyperbolicAction a (bisectorHyperbolicAction b X) := by
  simp [bisectorHyperbolicAction, Matrix.mul_assoc]

private theorem bk_action_inv_perm (h : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hh : ∀ x : RealQuad, bisectorHyperbolicAction h (encodeSpin x) = encodeSpin (x ∘ σ))
    (x : RealQuad) :
    bisectorHyperbolicAction h⁻¹ (encodeSpin x) = encodeSpin (x ∘ σ.symm) := by
  have h1 : bisectorHyperbolicAction h (encodeSpin (x ∘ σ.symm)) = encodeSpin x := by
    rw [hh]; congr 1; funext i; simp
  rw [← h1, ← bk_action_mul, inv_mul_cancel]; simp [bisectorHyperbolicAction]

private theorem bkH3_cusp_hardy_all (p : {p : Fin 4 × Fin 4 // p.1 < p.2})
    {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3) (hzero : ∀ z ∈ bkSimpleBaseCore, g z = 0)
    (hL2 : IntegrableOn (fun z => g z ^ 2 / z.2 ^ 3) (bkSimpleCusp p))
    (hEn : IntegrableOn (bkH3EnergyDensity g) (bkSimpleCusp p)) :
    (∫⁻ z in bkSimpleCusp p, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in bkSimpleCusp p, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  obtain ⟨h, σ, _, hσ, hh⟩ := h3_permute_pair_even p.1.1 p.1.2 (ne_of_lt p.2)
  have hh' := bk_action_inv_perm h σ hh
  have himg : bkH3Act h '' bkSimpleCusp p = bkSimpleCusp ⟨(2, 3), by decide⟩ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hc := bkCoord_perm_act h σ hh hz.1.1.1
      have hH : realHeight (bkCoord z ∘ σ) = realHeight (bkCoord z) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ (bkCoord z)
      refine ⟨⟨⟨bkH3Act_mem h hz.1.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hz.1.1.2 (σ i)⟩,
        fun i => by rw [hc]; exact hz.1.2 (σ i)⟩, by rw [hc]; simp only [Function.comp_apply]; rcases hσ with ⟨a, b⟩ | ⟨a, b⟩ <;> [rw [a, b]; rw [a, b, add_comm]] <;> exact hz.2⟩
    · intro hw; refine ⟨bkH3Act h⁻¹ w, ?_, by rw [← bkH3Act_mul _ _ hw.1.1.1, mul_inv_cancel, bkH3Act_one hw.1.1.1]⟩
      have hc := bkCoord_perm_act h⁻¹ σ.symm hh' hw.1.1.1
      have hH : realHeight (bkCoord w ∘ σ.symm) = realHeight (bkCoord w) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ.symm (bkCoord w)
      refine ⟨⟨⟨bkH3Act_mem h⁻¹ hw.1.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hw.1.1.2 (σ.symm i)⟩,
        fun i => by rw [hc]; exact hw.1.2 (σ.symm i)⟩, by
        rw [hc]; simp only [Function.comp_apply]
        rcases hσ with ⟨a, b⟩ | ⟨a, b⟩
        · rw [← a, ← b, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hw.2
        · rw [← a, ← b, Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_comm]; exact hw.2⟩
  refine bkH3_hardy_pullback h (bkSimpleCusp_measurable p) (fun _ hz => hz.1.1.1)
    (bkSimpleCusp_measurable ⟨(2, 3), by decide⟩) (fun _ hz => hz.1.1.1) himg hg
    (bkH3_lintegral_lt_top_of_integrable (bkSimpleCusp_measurable p) (fun _ hz => div_nonneg (sq_nonneg _) (pow_pos hz.1.1.1 3).le) hL2)
    (bkH3_lintegral_lt_top_of_integrable (bkSimpleCusp_measurable p) (fun _ hz => bkH3EnergyDensity_nonneg g hz.1.1.1) hEn)
    fun _ hEn' => bkH3_north_cusp_hardy (hg.comp (bkH3Act_contDiffOn h⁻¹) fun _ hz => bkH3Act_mem _ hz) (fun w hw => hzero _ (by
      have hc := bkCoord_perm_act h⁻¹ σ.symm hh' hw.1.1.1
      have hH : realHeight (bkCoord w ∘ σ.symm) = realHeight (bkCoord w) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ.symm (bkCoord w)
      exact ⟨⟨⟨bkH3Act_mem h⁻¹ hw.1.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hw.1.1.2 (σ.symm i)⟩,
        fun i => by rw [hc]; exact hw.1.2 (σ.symm i)⟩, fun i j hij => by rw [hc]; exact hw.2 _ _ (fun he => hij (σ.symm.injective he))⟩)) hEn'

private def bkFermiMap (q : (ℝ × ℝ) × ℝ) : BKH3Coordinates :=
  (⟨q.1.1, -q.1.2 * (Real.sinh q.2 / Real.cosh q.2)⟩, q.1.2 / Real.cosh q.2)

private def bkFunnelBase : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 < p.2 ∧ 1 ≤ (p.1 - 1) ^ 2 + p.2 ^ 2}

private theorem bkFermiMap_contDiff : ContDiff ℝ ∞ bkFermiMap := by
  have heq : bkFermiMap = fun q => ((q.1.1 : ℂ) + ((-q.1.2 * (Real.sinh q.2 / Real.cosh q.2) : ℝ) : ℂ) * Complex.I, q.1.2 / Real.cosh q.2) := by
    funext q; exact Prod.ext (by
      apply Complex.ext <;>
        simp only [bkFermiMap, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, add_zero, zero_add]) rfl
  rw [heq]
  have h1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.1) := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.1.2) := contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.2) := contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp h1).add ((Complex.ofRealCLM.contDiff.comp (h2.neg.mul
    ((Real.contDiff_sinh.comp h3).div (Real.contDiff_cosh.comp h3) fun _ => (Real.cosh_pos _).ne'))).mul contDiff_const)).prodMk
    (h2.div (Real.contDiff_cosh.comp h3) fun _ => (Real.cosh_pos _).ne')

private theorem bkFermiMap_image : bkFermiMap '' (bkFunnelBase ×ˢ Ioi (0 : ℝ)) = bkSimpleFunnel 3 := by
  ext z; constructor
  · rintro ⟨⟨⟨x₁, r⟩, t⟩, ⟨⟨hx0, hx2, hr, hrad⟩, ht⟩, rfl⟩
    have hx0' : 0 ≤ x₁ := hx0; have hx2' : x₁ ≤ 2 := hx2; have hr' : 0 < r := hr
    have hrad' : 1 ≤ (x₁ - 1) ^ 2 + r ^ 2 := hrad; have ht' : 0 < t := ht
    have hch := Real.cosh_pos t; have hsh := Real.sinh_pos_iff.mpr ht'; have hy := div_pos hr' hch
    have hx2_sq : (-r * (Real.sinh t / Real.cosh t)) ^ 2 + (r / Real.cosh t) ^ 2 = r ^ 2 := by
      have hcs : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
      field_simp [hch.ne']; rw [hcs]
    have him_neg : -r * (Real.sinh t / Real.cosh t) < 0 := by
      have hpos : 0 < r * (Real.sinh t / Real.cosh t) := by positivity
      linarith
    obtain ⟨h3, _, _, _, hf0, hf1, hf2, hf3⟩ := bkH3_realFace_formulas hy (z := bkFermiMap ((x₁, r), t))
    refine ⟨⟨hy, fun i => ?_⟩, by rw [bkCoord, h3]; dsimp [bkFermiMap]; exact div_neg_of_neg_of_pos him_neg (by positivity)⟩
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [hf0]; exact div_nonneg hx0' hy.le
    · rw [hf1]; dsimp [bkFermiMap]; exact div_nonneg (by linarith) hy.le
    · rw [hf2]; dsimp [bkFermiMap] at *; exact div_nonneg (by nlinarith only [hx2_sq, hrad']) (by positivity)
    · rw [hf3]; dsimp [bkFermiMap] at *; exact div_nonneg (by nlinarith only [hx2_sq, hrad', him_neg]) (by positivity)
  · rintro ⟨hzS, hneg3⟩
    have hy : 0 < z.2 := hzS.1; obtain ⟨h3, _, _, _, hf0, hf1, hf2, _⟩ := bkH3_realFace_formulas hy
    have him : z.1.im < 0 := by rw [bkCoord, h3, div_lt_iff₀ (by positivity), zero_mul] at hneg3; exact hneg3
    have hdiv (a b : ℝ) (hb : 0 < b) (h : 0 ≤ a / b) : 0 ≤ a := (div_nonneg_iff.mp h).elim And.left fun h => by linarith [h.2]
    have hx0 := hdiv _ _ hy (hf0 ▸ hzS.2 0); have hx2 : z.1.re ≤ 2 := by linarith [hdiv _ _ hy (hf1 ▸ hzS.2 1)]
    have hrad : 1 ≤ (z.1.re - 1) ^ 2 + z.1.im ^ 2 + z.2 ^ 2 := by linarith [hdiv _ _ (by positivity) (hf2 ▸ hzS.2 2)]
    let r := Real.sqrt (z.1.im ^ 2 + z.2 ^ 2); have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    let s := -z.1.im / z.2; have hspos : 0 < s := div_pos (by linarith) hy
    have hsq1 : Real.sqrt (s ^ 2 + 1) = r / z.2 := by
      rw [eq_div_iff hy.ne', ← Real.sqrt_sq hy.le, ← Real.sqrt_mul (by positivity)]; dsimp [r, s]; congr 1; field_simp [hy.ne']
    let t := Real.log (s + Real.sqrt (s ^ 2 + 1))
    have harg : 1 < s + Real.sqrt (s ^ 2 + 1) := by
      have h1le : (1 : ℝ) ≤ Real.sqrt (s ^ 2 + 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg s]))
      linarith
    have hexp : Real.exp t = s + Real.sqrt (s ^ 2 + 1) := Real.exp_log (by linarith)
    have hinv : Real.exp (-t) = Real.sqrt (s ^ 2 + 1) - s := by
      rw [Real.exp_neg, hexp, inv_eq_one_div, div_eq_iff (by linarith)]
      nlinarith only [Real.sq_sqrt (show 0 ≤ s ^ 2 + 1 by positivity)]
    have hsh : Real.sinh t = s := by rw [Real.sinh_eq, hexp, hinv]; ring
    have hch : Real.cosh t = r / z.2 := by rw [Real.cosh_eq, hexp, hinv, hsq1]; ring
    refine ⟨((z.1.re, r), t), ⟨⟨hx0, hx2, hrpos, by linarith [Real.sq_sqrt (show 0 ≤ z.1.im ^ 2 + z.2 ^ 2 by positivity)]⟩, Real.log_pos harg⟩, ?_⟩
    apply Prod.ext
    · apply Complex.ext
      · rfl
      · dsimp [bkFermiMap]; rw [hsh, hch]; dsimp [s]; field_simp [hy.ne', hrpos.ne']
    · dsimp [bkFermiMap]; rw [hch]; field_simp [hy.ne', hrpos.ne']

private theorem bkFermiMap_injOn : InjOn bkFermiMap (bkFunnelBase ×ˢ Ioi (0 : ℝ)) := by
  rintro ⟨⟨x₁, r₁⟩, t₁⟩ h₁ ⟨⟨x₂, r₂⟩, t₂⟩ h₂ he
  have hx : x₁ = x₂ := congrArg (fun z : BKH3Coordinates => z.1.re) he
  have him : -r₁ * (Real.sinh t₁ / Real.cosh t₁) = -r₂ * (Real.sinh t₂ / Real.cosh t₂) := congrArg (fun z : BKH3Coordinates => z.1.im) he
  have hy : r₁ / Real.cosh t₁ = r₂ / Real.cosh t₂ := congrArg Prod.snd he
  have hr1 : 0 < r₁ := h₁.1.2.2.1; have hr2 : 0 < r₂ := h₂.1.2.2.1
  have hc1 := Real.cosh_pos t₁; have hc2 := Real.cosh_pos t₂
  have hsq : r₁ ^ 2 = r₂ ^ 2 := by
    have ha : (-r₁ * (Real.sinh t₁ / Real.cosh t₁)) ^ 2 + (r₁ / Real.cosh t₁) ^ 2 = r₁ ^ 2 := by
      have hcs : Real.cosh t₁ ^ 2 = Real.sinh t₁ ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t₁]
      field_simp [hc1.ne']; rw [hcs]
    have hb : (-r₂ * (Real.sinh t₂ / Real.cosh t₂)) ^ 2 + (r₂ / Real.cosh t₂) ^ 2 = r₂ ^ 2 := by
      have hcs : Real.cosh t₂ ^ 2 = Real.sinh t₂ ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t₂]
      field_simp [hc2.ne']; rw [hcs]
    rw [← ha, him, hy, hb]
  have hr : r₁ = r₂ := by nlinarith only [hsq, hr1, hr2]
  have hch : Real.cosh t₁ = Real.cosh t₂ := by rw [hr] at hy; field_simp [hc1.ne', hc2.ne', hr2.ne'] at hy; linarith
  have hsh : Real.sinh t₁ = Real.sinh t₂ := by rw [hr, hch] at him; field_simp [hc2.ne'] at him; nlinarith only [him, hr2]
  exact Prod.ext (Prod.ext hx hr) (Real.sinh_injective hsh)

private theorem bkFermiCoord_det (p : (ℝ × ℝ) × ℝ) (hr : 0 < p.1.2) :
    let F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => bkH3CoordEquiv (bkFermiMap q)
    DifferentiableAt ℝ F p ∧ |(fderiv ℝ F p).det| = p.1.2 / Real.cosh p.2 := by
  intro F; let r := p.1.2; let t := p.2; have hch := Real.cosh_pos t
  let L0 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let L1 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let L2 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hsh_d : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t := by
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch.ne' using 1
    field_simp [hch.ne']; linarith [Real.cosh_sq_sub_sinh_sq t]
  have hd1 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => -q.1.2 * (Real.sinh q.2 / Real.cosh q.2))
      ((-(Real.sinh t / Real.cosh t)) • L1 + (-r / Real.cosh t ^ 2) • L2) p := by
    have hraw := (L1.hasFDerivAt (x := p)).neg.mul (hsh_d.comp_hasFDerivAt p (L2.hasFDerivAt (x := p)))
    have hL : (-L1) p • (1 / Real.cosh t ^ 2) • L2 + (Real.sinh t / Real.cosh t) • (-L1) =
        (-(Real.sinh t / Real.cosh t)) • L1 + (-r / Real.cosh t ^ 2) • L2 := by
      apply ContinuousLinearMap.ext; intro v; simp [L1, L2, r, t]; ring
    exact hL ▸ hraw
  have hd2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1.2 / Real.cosh q.2)
      ((1 / Real.cosh t) • L1 + (-r * Real.sinh t / Real.cosh t ^ 2) • L2) p := by
    have hraw := (L1.hasFDerivAt (x := p)).mul (((Real.hasDerivAt_cosh t).inv hch.ne').comp_hasFDerivAt p (L2.hasFDerivAt (x := p)))
    have hf : (⇑L1 * Real.cosh⁻¹ ∘ ⇑L2) = fun q => q.1.2 / Real.cosh q.2 := by
      funext q; simp [L1, L2, div_eq_mul_inv]
    have hL : L1 p • (-Real.sinh t / Real.cosh t ^ 2) • L2 + (Real.cosh⁻¹ ∘ ⇑L2) p • L1 =
        (1 / Real.cosh t) • L1 + (-r * Real.sinh t / Real.cosh t ^ 2) • L2 := by
      apply ContinuousLinearMap.ext; intro v; simp [L1, L2, r, t]; ring
    rw [hf, hL] at hraw; exact hraw
  have hdF := (L0.hasFDerivAt (x := p)).prodMk hd1 |>.prodMk hd2
  have hFeq : F = fun x => ((L0 x, -x.1.2 * (Real.sinh x.2 / Real.cosh x.2)), x.1.2 / Real.cosh x.2) := by
    funext ⟨⟨_, _⟩, _⟩; rfl
  rw [hFeq]; refine ⟨hdF.differentiableAt, ?_⟩; rw [hdF.fderiv]
  let e : ((ℝ × ℝ) × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q => ![q.1.1, q.1.2, q.2], invFun := fun v => ((v 0, v 1), v 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun _ => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl, map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl }
  let b := Module.Basis.ofEquivFun e
  change |(ContinuousLinearMap.toLinearMap _).det| = r / Real.cosh t
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, b, e, L0, L1, L2]
  rw [show -(Real.sinh t / Real.cosh t * (-(r * Real.sinh t) / Real.cosh t ^ 2)) -
      -r / Real.cosh t ^ 2 * (Real.cosh t)⁻¹ = r / Real.cosh t by
    have hcs : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    field_simp [hch.ne']; nlinarith [hcs],
    abs_of_pos (div_pos hr hch)]

private theorem bkFermi_slice_deriv_sq_le {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    {p : ℝ × ℝ} (hr : 0 < p.2) (t : ℝ) :
    deriv (fun s => g (bkFermiMap (p, s))) t ^ 2 ≤ bkH3GradSq g (bkFermiMap (p, t)) := by
  have hch := Real.cosh_pos t; have hy : 0 < (bkFermiMap (p, t)).2 := div_pos hr hch
  have hsh_d : HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t := by
    convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch.ne' using 1
    field_simp [hch.ne']; linarith [Real.cosh_sq_sub_sinh_sq t]
  have hch_d : HasDerivAt (fun s => p.2 / Real.cosh s) (-p.2 * Real.sinh t / Real.cosh t ^ 2) t := by
    convert (hasDerivAt_const t p.2).div (Real.hasDerivAt_cosh t) hch.ne' using 1; ring
  let a := -p.2 / Real.cosh t ^ 2; let b := -p.2 * Real.sinh t / Real.cosh t ^ 2
  have hγ : HasDerivAt (fun s => bkFermiMap (p, s)) (a • bkH3Basis 1 + b • bkH3Basis 2) t := by
    have heq : (fun s => bkFermiMap (p, s)) = fun s => ((p.1 : ℂ) + ((-p.2 * (Real.sinh s / Real.cosh s) : ℝ) : ℂ) * Complex.I, p.2 / Real.cosh s) := by
      funext s; exact Prod.ext (by
        apply Complex.ext <;>
          simp only [bkFermiMap, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_add]) rfl
    have hraw := ((((hsh_d.const_mul (-p.2)).ofReal_comp).mul_const Complex.I).const_add (p.1 : ℂ)).prodMk hch_d
    have hveq : (((-p.2 * (1 / Real.cosh t ^ 2) : ℝ) : ℂ) * Complex.I, -p.2 * Real.sinh t / Real.cosh t ^ 2) =
        a • bkH3Basis 1 + b • bkH3Basis 2 := by
      apply Prod.ext
      · apply Complex.ext <;> simp [bkH3Basis, a, b, div_eq_mul_inv]
      · simp [bkH3Basis, a, b]
    rw [heq]; exact hveq ▸ hraw
  have hdiff := ((hg.differentiableOn (by simp) _ hy).differentiableAt (bkH3_open.mem_nhds hy)).hasFDerivAt.comp_hasDerivAt t hγ
  change deriv (g ∘ fun s => bkFermiMap (p, s)) t ^ 2 ≤ _
  rw [hdiff.deriv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change (a * bkH3Partial 1 g (bkFermiMap (p, t)) + b * bkH3Partial 2 g (bkFermiMap (p, t))) ^ 2 ≤ _
  have hab : a ^ 2 + b ^ 2 = (bkFermiMap (p, t)).2 ^ 2 := by
    have hcs : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    dsimp [a, b, bkFermiMap]; field_simp [hch.ne']; rw [hcs]; ring
  unfold bkH3GradSq; rw [Fin.sum_univ_three, ← hab]
  nlinarith only [sq_nonneg (a * bkH3Partial 2 g (bkFermiMap (p, t)) - b * bkH3Partial 1 g (bkFermiMap (p, t))),
    sq_nonneg (bkH3Partial 0 g (bkFermiMap (p, t)))]

private theorem bkFermi_lintegral_eq (H : BKH3Coordinates → ℝ) :
    MeasurableSet bkFunnelBase ∧
      (∫⁻ z in bkSimpleFunnel 3, ENNReal.ofReal (H z)) =
        ∫⁻ q in bkFunnelBase ×ˢ Ioi (0 : ℝ), ENNReal.ofReal ((q.1.2 / Real.cosh q.2) * H (bkFermiMap q)) := by
  have hBm : MeasurableSet bkFunnelBase := by
    unfold bkFunnelBase; simp only [Set.ofPred_and]
    exact (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_const (by fun_prop))))
  refine ⟨hBm, ?_⟩
  let F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => bkH3CoordEquiv (bkFermiMap q)
  have hPm : MeasurableSet (bkFunnelBase ×ˢ Ioi (0 : ℝ)) := hBm.prod measurableSet_Ioi
  have hmp : MeasurePreserving bkH3CoordEquiv volume volume := Complex.volume_preserving_equiv_real_prod.prod (MeasurePreserving.id volume)
  have h1 := hmp.setLIntegral_comp_preimage_emb bkH3CoordEquiv.measurableEmbedding
    (fun p => ENNReal.ofReal (H (bkH3CoordEquiv.symm p))) (bkH3CoordEquiv '' bkSimpleFunnel 3)
  let _ : (volume : Measure ((ℝ × ℝ) × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  simp only [preimage_image_eq _ bkH3CoordEquiv.injective, MeasurableEquiv.symm_apply_apply] at h1
  rw [h1, show bkH3CoordEquiv '' bkSimpleFunnel 3 = F '' (bkFunnelBase ×ˢ Ioi 0) by rw [← bkFermiMap_image, ← image_comp]; rfl,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hPm (fun q hq => (bkFermiCoord_det q hq.1.2.2.1).1.hasFDerivAt.hasFDerivWithinAt)
      (bkH3CoordEquiv.injective.injOn.comp bkFermiMap_injOn (mapsTo_image _ _))]
  exact setLIntegral_congr_fun hPm fun q hq => by
    rw [(bkFermiCoord_det q hq.1.2.2.1).2, show bkH3CoordEquiv.symm (F q) = bkFermiMap q from bkH3CoordEquiv.symm_apply_apply _,
      ← ENNReal.ofReal_mul (div_nonneg hq.1.2.2.1.le (Real.cosh_pos _).le)]

private theorem bkH3_funnel3_hardy {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    (hL2 : IntegrableOn (fun z => g z ^ 2 / z.2 ^ 3) (bkSimpleFunnel 3))
    (hEn : IntegrableOn (bkH3EnergyDensity g) (bkSimpleFunnel 3)) :
    (∫⁻ z in bkSimpleFunnel 3, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in bkSimpleFunnel 3, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  have hBm := (bkFermi_lintegral_eq (fun _ => 0)).1
  have hPm : MeasurableSet (bkFunnelBase ×ˢ Ioi (0 : ℝ)) := hBm.prod measurableSet_Ioi
  let f' : (ℝ × ℝ) × ℝ → ℝ := fun q => q.1.2⁻¹ * g (bkFermiMap q)
  have hf'_cd : ContDiffOn ℝ ∞ f' {q : (ℝ × ℝ) × ℝ | 0 < q.1.2} :=
    ((contDiff_snd.comp contDiff_fst).contDiffOn.inv fun _ hq => ne_of_gt hq).mul
      (hg.comp bkFermiMap_contDiff.contDiffOn fun _ hq => div_pos hq (Real.cosh_pos _))
  have hL2_eq : ∀ q ∈ bkFunnelBase ×ˢ Ioi (0 : ℝ),
      (q.1.2 / Real.cosh q.2) * (g (bkFermiMap q) ^ 2 / (bkFermiMap q).2 ^ 3) = f' q ^ 2 * Real.cosh q.2 ^ 2 := fun q hq => by
    dsimp [f', bkFermiMap]; field_simp [hq.1.2.2.1.ne', (Real.cosh_pos q.2).ne']
  have hEn_le : ∀ q ∈ bkFunnelBase ×ˢ Ioi (0 : ℝ),
      deriv (fun t => f' (q.1, t)) q.2 ^ 2 * Real.cosh q.2 ^ 2 ≤ (q.1.2 / Real.cosh q.2) * bkH3EnergyDensity g (bkFermiMap q) := fun q hq => by
    have hr := hq.1.2.2.1; have hc := Real.cosh_pos q.2; have hy : 0 < (bkFermiMap q).2 := div_pos hr hc
    have hd : deriv (fun t => f' (q.1, t)) q.2 = q.1.2⁻¹ * deriv (fun t => g (bkFermiMap (q.1, t))) q.2 := by
      have hg_d : DifferentiableAt ℝ (fun t => g (bkFermiMap (q.1, t))) q.2 :=
        ((hg.differentiableOn (by simp) _ hy).differentiableAt (bkH3_open.mem_nhds hy)).comp q.2
          ((bkFermiMap_contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q.2)
      exact (hg_d.hasDerivAt.const_mul q.1.2⁻¹).deriv
    rw [hd, mul_pow, bkH3EnergyDensity_eq_gradSq g hy]
    have hcoeff : q.1.2⁻¹ ^ 2 * Real.cosh q.2 ^ 2 = (q.1.2 / Real.cosh q.2) / (bkFermiMap q).2 ^ 3 := by dsimp [bkFermiMap]; field_simp [hr.ne', hc.ne']
    calc _ = (q.1.2⁻¹ ^ 2 * Real.cosh q.2 ^ 2) * deriv (fun t => g (bkFermiMap (q.1, t))) q.2 ^ 2 := by ring
      _ ≤ ((q.1.2 / Real.cosh q.2) / (bkFermiMap q).2 ^ 3) * bkH3GradSq g (bkFermiMap q) := by
          rw [hcoeff]; exact mul_le_mul_of_nonneg_left (bkFermi_slice_deriv_sq_le hg hr q.2) (by positivity)
      _ = _ := by ring
  have hL2_prod : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => f' q ^ 2 * Real.cosh q.2 ^ 2) (bkFunnelBase ×ˢ Ioi 0) :=
    bkH3_integrableOn_of_lintegral hPm
      (((hf'_cd.continuousOn.mono fun _ (hq : _ ∈ bkFunnelBase ×ˢ Ioi (0 : ℝ)) => hq.1.2.2.1).pow 2).mul
        ((Real.continuous_cosh.comp continuous_snd).continuousOn.pow 2))
      (fun _ _ => by positivity) (by
        rw [setLIntegral_congr_fun hPm fun q hq => by rw [← hL2_eq q hq],
          ← (bkFermi_lintegral_eq (fun z => g z ^ 2 / z.2 ^ 3)).2]
        exact bkH3_lintegral_lt_top_of_integrable (bkSimpleFunnel_measurable 3) (fun _ hz => div_nonneg (sq_nonneg _) (pow_pos hz.1.1 3).le) hL2)
  have hEn_RHS : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => (q.1.2 / Real.cosh q.2) * bkH3EnergyDensity g (bkFermiMap q)) (bkFunnelBase ×ˢ Ioi 0) :=
    bkH3_integrableOn_of_lintegral hPm
      (((continuous_snd.comp continuous_fst).continuousOn.div (Real.continuous_cosh.comp continuous_snd).continuousOn fun _ _ => (Real.cosh_pos _).ne').mul
        ((bkH3_energy_contOn hg).comp bkFermiMap_contDiff.continuous.continuousOn fun _ hq => div_pos hq.1.2.2.1 (Real.cosh_pos _)))
      (fun _ hq => mul_nonneg (div_nonneg hq.1.2.2.1.le (Real.cosh_pos _).le) (bkH3EnergyDensity_nonneg g (div_pos hq.1.2.2.1 (Real.cosh_pos _))))
      (by rw [← (bkFermi_lintegral_eq (bkH3EnergyDensity g)).2]; exact bkH3_lintegral_lt_top_of_integrable (bkSimpleFunnel_measurable 3) (fun _ hz => bkH3EnergyDensity_nonneg g hz.1.1) hEn)
  have hEn_prod : IntegrableOn (fun q : (ℝ × ℝ) × ℝ => deriv (fun t => f' (q.1, t)) q.2 ^ 2 * Real.cosh q.2 ^ 2) (bkFunnelBase ×ˢ Ioi 0) := by
    have hUo : IsOpen {q : (ℝ × ℝ) × ℝ | 0 < q.1.2} := isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
    have hslice (q : (ℝ × ℝ) × ℝ) : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ × ℝ), (1 : ℝ)) q.2 := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have h := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
      convert h using 1
      · rfl
      · apply ContinuousLinearMap.ext; intro v; simp
    have hfd : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => deriv (fun t => f' (q.1, t)) q.2) (bkFunnelBase ×ˢ Ioi 0) :=
      (((hf'_cd.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply
        (continuousOn_const (c := ((0 : ℝ × ℝ), (1 : ℝ))))).mono fun _ (hq : _ ∈ bkFunnelBase ×ˢ Ioi (0 : ℝ)) => hq.1.2.2.1).congr fun q hq => by
          have hd := ((hf'_cd.differentiableOn (by simp) q hq.1.2.2.1).differentiableAt (hUo.mem_nhds hq.1.2.2.1)).hasFDerivAt.comp_hasDerivAt q.2 (hslice q)
          exact hd.deriv
    exact hEn_RHS.mono' (((hfd.pow 2).mul ((Real.continuous_cosh.comp continuous_snd).continuousOn.pow 2)).aestronglyMeasurable hPm)
      (by filter_upwards [ae_restrict_mem hPm] with q hq; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hEn_le q hq)
  have hhardy := bkH3_funnel_hardy_prod (volume : Measure (ℝ × ℝ)) hBm (t₀ := 0) (f := f')
    (fun p hp => (hf'_cd.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _ => hp.2.2.1)
    (fun _ _ => Or.inr le_rfl) ((Measure.volume_eq_prod (ℝ × ℝ) ℝ) ▸ hL2_prod) ((Measure.volume_eq_prod (ℝ × ℝ) ℝ) ▸ hEn_prod)
  rw [← Measure.volume_eq_prod] at hhardy
  rw [(bkFermi_lintegral_eq _).2, (bkFermi_lintegral_eq _).2, setLIntegral_congr_fun hPm fun q hq => by rw [hL2_eq q hq],
    ← ofReal_integral_eq_lintegral_ofReal hL2_prod (Eventually.of_forall fun _ => by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hEn_RHS (by filter_upwards [ae_restrict_mem hPm] with q hq; exact mul_nonneg (div_nonneg hq.1.2.2.1.le (Real.cosh_pos _).le) (bkH3EnergyDensity_nonneg g (div_pos hq.1.2.2.1 (Real.cosh_pos _))))]
  exact ENNReal.ofReal_le_ofReal (hhardy.trans (setIntegral_mono_on hEn_prod hEn_RHS hPm hEn_le))

private theorem bkPerm_to_three (k : Fin 4) :
    ∃ (h : BisectorSL2) (σ : Equiv.Perm (Fin 4)), σ 3 = k ∧
      ∀ x : RealQuad, bisectorHyperbolicAction h (encodeSpin x) = encodeSpin (x ∘ σ) := by
  let gC : BisectorSL2 := .mk !![(1 : ℂ), -2; 1 / 2, 0] (by norm_num [Matrix.det_fin_two])
  let gD : BisectorSL2 := .mk !![Complex.I, 0; (1 + Complex.I) / 2, -Complex.I] (by simp [Matrix.det_fin_two, mul_neg])
  let σC : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let σD : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hC x : bisectorHyperbolicAction gC (encodeSpin x) = encodeSpin (x ∘ σC) := by
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      norm_num [bisectorHyperbolicAction, gC, encodeSpin, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, σC, Function.comp_apply, Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring
  have hD x : bisectorHyperbolicAction gD (encodeSpin x) = encodeSpin (x ∘ σD) := by
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      norm_num [bisectorHyperbolicAction, gD, encodeSpin, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, σD, Function.comp_apply, Equiv.swap_apply_def, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;> ring
  have hmul {a b : BisectorSL2} {τ₁ τ₂ : Equiv.Perm (Fin 4)}
      (ha : ∀ x, bisectorHyperbolicAction a (encodeSpin x) = encodeSpin (x ∘ τ₁))
      (hb : ∀ x, bisectorHyperbolicAction b (encodeSpin x) = encodeSpin (x ∘ τ₂)) x :
      bisectorHyperbolicAction (a * b) (encodeSpin x) = encodeSpin (x ∘ (τ₁.trans τ₂)) := by rw [bk_action_mul, hb, ha]; rfl
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · exact ⟨gD * gC, σD.trans σC, by decide, hmul hD hC⟩
  · exact ⟨gD, σD, by decide, hD⟩
  · exact ⟨gD * (gC * gC), σD.trans (σC.trans σC), by decide, hmul hD (hmul hC hC)⟩
  · exact ⟨1, 1, by decide, fun x => by simp [bisectorHyperbolicAction]⟩

private theorem bkH3_funnel_hardy_all (k : Fin 4) {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    (hL2 : IntegrableOn (fun z => g z ^ 2 / z.2 ^ 3) (bkSimpleFunnel k))
    (hEn : IntegrableOn (bkH3EnergyDensity g) (bkSimpleFunnel k)) :
    (∫⁻ z in bkSimpleFunnel k, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in bkSimpleFunnel k, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  obtain ⟨h, σ, hσ3, hh⟩ := bkPerm_to_three k; have hh' := bk_action_inv_perm h σ hh
  have himg : bkH3Act h '' bkSimpleFunnel k = bkSimpleFunnel 3 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hc := bkCoord_perm_act h σ hh hz.1.1
      have hH : realHeight (bkCoord z ∘ σ) = realHeight (bkCoord z) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ (bkCoord z)
      exact ⟨⟨bkH3Act_mem h hz.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hz.1.2 (σ i)⟩, by rw [hc, Function.comp_apply, hσ3]; exact hz.2⟩
    · intro hw; refine ⟨bkH3Act h⁻¹ w, ?_, by rw [← bkH3Act_mul _ _ hw.1.1, mul_inv_cancel, bkH3Act_one hw.1.1]⟩
      have hc := bkCoord_perm_act h⁻¹ σ.symm hh' hw.1.1
      have hH : realHeight (bkCoord w ∘ σ.symm) = realHeight (bkCoord w) := by simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ.symm (bkCoord w)
      exact ⟨⟨bkH3Act_mem h⁻¹ hw.1.1, fun i => by rw [← bkCoord, hc, realFace, hH]; exact hw.1.2 (σ.symm i)⟩, by rw [hc, Function.comp_apply, ← hσ3, Equiv.symm_apply_apply]; exact hw.2⟩
  exact bkH3_hardy_pullback h (bkSimpleFunnel_measurable k) (fun _ hz => hz.1.1)
    (bkSimpleFunnel_measurable 3) (fun _ hz => hz.1.1) himg hg
    (bkH3_lintegral_lt_top_of_integrable (bkSimpleFunnel_measurable k) (fun _ hz => div_nonneg (sq_nonneg _) (pow_pos hz.1.1 3).le) hL2)
    (bkH3_lintegral_lt_top_of_integrable (bkSimpleFunnel_measurable k) (fun _ hz => bkH3EnergyDensity_nonneg g hz.1.1) hEn)
    fun hL2' hEn' => bkH3_funnel3_hardy (hg.comp (bkH3Act_contDiffOn h⁻¹) fun _ hz => bkH3Act_mem _ hz) hL2' hEn'

/-- Constant-one Hardy inequality on `h3SimpleChamber` for any smooth function vanishing on `bkSimpleBaseCore`. -/
theorem bkH3_simpleChamber_hardy_lintegral {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3)
    (hzero : ∀ z ∈ bkSimpleBaseCore, g z = 0)
    (hL2 : IntegrableOn (fun z => g z ^ 2 / z.2 ^ 3) h3SimpleChamber)
    (hEn : IntegrableOn (bkH3EnergyDensity g) h3SimpleChamber) :
    (∫⁻ z in h3SimpleChamber, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in h3SimpleChamber, ENNReal.ofReal (bkH3EnergyDensity g z) := by
  let P := {p : Fin 4 × Fin 4 // p.1 < p.2}
  let F_u := ⋃ k : Fin 4, bkSimpleFunnel k; let C_u := ⋃ p : P, bkSimpleCusp p
  have hdisj : Disjoint F_u C_u := disjoint_left.mpr fun _ hF hC => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hF; obtain ⟨p, hp⟩ := mem_iUnion.mp hC; linarith [hk.2, hp.1.2 k]
  have hL_cov : (∫⁻ z in h3SimpleChamber, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) ≤ ∫⁻ z in F_u ∪ C_u, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3) := by
    rw [← lintegral_indicator h3_simple_chamber_measurable,
      ← lintegral_indicator ((MeasurableSet.iUnion bkSimpleFunnel_measurable).union (MeasurableSet.iUnion bkSimpleCusp_measurable))]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ h3SimpleChamber
    · rw [indicator_of_mem hz]
      by_cases hneg : ∃ k : Fin 4, bkCoord z k < 0
      · obtain ⟨k, hk⟩ := hneg
        have hmem : z ∈ F_u ∪ C_u := Or.inl (mem_iUnion.mpr ⟨k, hz, hk⟩)
        rw [indicator_of_mem hmem]
      · push Not at hneg
        by_cases hlt : ∃ i j : Fin 4, i ≠ j ∧ bkCoord z i + bkCoord z j < 1 / 3
        · obtain ⟨i, j, hij, hlt'⟩ := hlt
          rcases lt_or_gt_of_ne hij with h1 | h2
          · have hmem : z ∈ F_u ∪ C_u := Or.inr (mem_iUnion.mpr ⟨⟨(i, j), h1⟩, ⟨hz, hneg⟩, hlt'⟩)
            rw [indicator_of_mem hmem]
          · have hmem : z ∈ F_u ∪ C_u := Or.inr (mem_iUnion.mpr ⟨⟨(j, i), h2⟩, ⟨hz, hneg⟩, by linarith⟩)
            rw [indicator_of_mem hmem]
        · push Not at hlt; rw [hzero z ⟨⟨hz, hneg⟩, hlt⟩]; simp
    · rw [indicator_of_notMem hz]; exact zero_le
  calc (∫⁻ z in h3SimpleChamber, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3))
      ≤ ∫⁻ z in F_u ∪ C_u, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3) := hL_cov
    _ = (∑' k : Fin 4, ∫⁻ z in bkSimpleFunnel k, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) +
          (∑' p : P, ∫⁻ z in bkSimpleCusp p, ENNReal.ofReal (g z ^ 2 / z.2 ^ 3)) := by
        rw [lintegral_union (MeasurableSet.iUnion bkSimpleCusp_measurable) hdisj,
          lintegral_iUnion bkSimpleFunnel_measurable bkSimpleFunnel_disjoint,
          lintegral_iUnion bkSimpleCusp_measurable bkSimpleCusp_disjoint]
    _ ≤ (∑' k : Fin 4, ∫⁻ z in bkSimpleFunnel k, ENNReal.ofReal (bkH3EnergyDensity g z)) +
          (∑' p : P, ∫⁻ z in bkSimpleCusp p, ENNReal.ofReal (bkH3EnergyDensity g z)) :=
        add_le_add (tsum_le_tsum fun k => bkH3_funnel_hardy_all k hg (hL2.mono_set fun _ h => h.1) (hEn.mono_set fun _ h => h.1))
          (tsum_le_tsum fun p => bkH3_cusp_hardy_all p hg hzero (hL2.mono_set fun _ h => h.1.1) (hEn.mono_set fun _ h => h.1.1))
    _ = ∫⁻ z in F_u ∪ C_u, ENNReal.ofReal (bkH3EnergyDensity g z) := by
        rw [lintegral_union (MeasurableSet.iUnion bkSimpleCusp_measurable) hdisj,
          lintegral_iUnion bkSimpleFunnel_measurable bkSimpleFunnel_disjoint,
          lintegral_iUnion bkSimpleCusp_measurable bkSimpleCusp_disjoint]
    _ ≤ ∫⁻ z in h3SimpleChamber, ENNReal.ofReal (bkH3EnergyDensity g z) :=
        lintegral_mono' (Measure.restrict_mono_set _ (show F_u ∪ C_u ⊆ h3SimpleChamber from
          union_subset (iUnion_subset fun _ _ h => h.1) (iUnion_subset fun _ _ h => h.1.1))) le_rfl

/-! ### Section 4: Smooth `Γ₁`-invariant IMS cutoff pair and uniform level-`q` IMS end bound -/

def bkIMSChi0 (R : ℝ) (z : BKH3Coordinates) : ℝ := Real.sin ((Real.pi / 2) * bkH3Exhaustion R z)
def bkIMSChi1 (R : ℝ) (z : BKH3Coordinates) : ℝ := Real.cos ((Real.pi / 2) * bkH3Exhaustion R z)

theorem bkIMSChi0_contDiffOn {R : ℝ} (hR : 1 ≤ R) : ContDiffOn ℝ ∞ (bkIMSChi0 R) bkH3 :=
  Real.contDiff_sin.comp_contDiffOn (contDiffOn_const.mul (bkH3Exhaustion_contDiffOn hR))

theorem bkIMSChi1_contDiffOn {R : ℝ} (hR : 1 ≤ R) : ContDiffOn ℝ ∞ (bkIMSChi1 R) bkH3 :=
  Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul (bkH3Exhaustion_contDiffOn hR))

theorem bkIMSChi0_invariant (R : ℝ) : bkH3Invariant (bkAppendixH3Subgroup 1) (bkIMSChi0 R) :=
  fun g z hz => by unfold bkIMSChi0; rw [bkH3Exhaustion_invariant R g z hz]

theorem bkIMSChi1_invariant (R : ℝ) : bkH3Invariant (bkAppendixH3Subgroup 1) (bkIMSChi1 R) :=
  fun g z hz => by unfold bkIMSChi1; rw [bkH3Exhaustion_invariant R g z hz]

theorem bkIMSChi_sq_sum (R : ℝ) (z : BKH3Coordinates) : bkIMSChi0 R z ^ 2 + bkIMSChi1 R z ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

theorem bkIMSChi_gradSq_le_explicit :
    ∀ R : ℝ, 1 ≤ R → ∀ z ∈ bkH3,
      bkH3HypGradSq (bkIMSChi0 R) z + bkH3HypGradSq (bkIMSChi1 R) z ≤ 1024 / R ^ 2 := by
  intro R hR z hz
  have hdiff := ((bkH3Exhaustion_contDiffOn hR).differentiableOn (by simp) z hz).differentiableAt (bkH3_open.mem_nhds hz)
  have h0 (j : Fin 3) : bkH3Partial j (bkIMSChi0 R) z =
      (Real.pi / 2) * Real.cos ((Real.pi / 2) * bkH3Exhaustion R z) * bkH3Partial j (bkH3Exhaustion R) z := by
    unfold bkH3Partial bkIMSChi0
    change (fderiv ℝ (Real.sin ∘ fun y => Real.pi / 2 * bkH3Exhaustion R y) z) (bkH3Basis j) = _
    rw [((Real.hasDerivAt_sin _).comp_hasFDerivAt z (hdiff.hasFDerivAt.const_mul (Real.pi / 2))).fderiv]; simp [smul_eq_mul]; ring
  have h1 (j : Fin 3) : bkH3Partial j (bkIMSChi1 R) z =
      -((Real.pi / 2) * Real.sin ((Real.pi / 2) * bkH3Exhaustion R z) * bkH3Partial j (bkH3Exhaustion R) z) := by
    unfold bkH3Partial bkIMSChi1
    change (fderiv ℝ (Real.cos ∘ fun y => Real.pi / 2 * bkH3Exhaustion R y) z) (bkH3Basis j) = _
    rw [((Real.hasDerivAt_cos _).comp_hasFDerivAt z (hdiff.hasFDerivAt.const_mul (Real.pi / 2))).fderiv]; simp [smul_eq_mul]; ring
  have hsum : bkH3HypGradSq (bkIMSChi0 R) z + bkH3HypGradSq (bkIMSChi1 R) z = (Real.pi / 2) ^ 2 * bkH3GradSq (bkH3Exhaustion R) z := by
    unfold bkH3HypGradSq bkH3GradSq; rw [← mul_add, ← Finset.sum_add_distrib]
    have ht (j : Fin 3) : bkH3Partial j (bkIMSChi0 R) z ^ 2 + bkH3Partial j (bkIMSChi1 R) z ^ 2 =
        (Real.pi / 2) ^ 2 * bkH3Partial j (bkH3Exhaustion R) z ^ 2 := by
      rw [h0 j, h1 j]; linear_combination ((Real.pi / 2) ^ 2 * bkH3Partial j (bkH3Exhaustion R) z ^ 2) * Real.sin_sq_add_cos_sq _
    simp_rw [ht, ← Finset.mul_sum]; ring
  have hE := bkH3Exhaustion_energy_le_explicit R hR z hz
  rw [bkH3EnergyDensity_eq_gradSq _ hz, mul_one_div, div_le_div_iff_of_pos_right (pow_pos hz 3)] at hE
  have hpi : (Real.pi / 2) ^ 2 ≤ 4 := by
    have h1 := Real.pi_pos; have h2 := Real.pi_le_four; nlinarith
  rw [hsum]
  calc (Real.pi / 2) ^ 2 * bkH3GradSq (bkH3Exhaustion R) z
      ≤ 4 * (256 / R ^ 2) := mul_le_mul hpi hE (bkH3GradSq_nonneg _ _) (by norm_num)
    _ = 1024 / R ^ 2 := by ring

theorem bkIMSChi_gradSq_le :
    ∃ C_ims : ℝ, 0 < C_ims ∧ ∀ R : ℝ, 1 ≤ R → ∀ z ∈ bkH3,
      bkH3HypGradSq (bkIMSChi0 R) z + bkH3HypGradSq (bkIMSChi1 R) z ≤ C_ims / R ^ 2 :=
  ⟨1024, by norm_num, bkIMSChi_gradSq_le_explicit⟩

private theorem bkIMSChi1_eq_zero_of_height {R : ℝ} (hR : 1 ≤ R) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hh : h3Height z ≤ Real.exp R) : bkIMSChi1 R z = 0 := by
  unfold bkIMSChi1; rw [bkH3Exhaustion_eq_one_of_height hR hz hh, mul_one, Real.cos_pi_div_two]

private theorem bkIMSChi1_eq_one_of_orbit_gt {R : ℝ} (hR : 1 ≤ R) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hgt : ∀ g : bkAppendixH3Subgroup 1, Real.exp (18 * R + bkShiftConst + 1) < h3Height (bkH3Act g.val z)) :
    bkIMSChi1 R z = 1 := by
  have h0 : bkH3Exhaustion R z = 0 := by by_contra hne; obtain ⟨g, hg⟩ := bkH3Exhaustion_support_orbit hR hz hne; linarith [hgt g]
  unfold bkIMSChi1; rw [h0, mul_zero, Real.cos_zero]

private theorem bkH3_mul_L2_integrable {D : Set BKH3Coordinates} (hDm : MeasurableSet D) (hDsub : D ⊆ bkH3)
    {χ f : BKH3Coordinates → ℝ} (hχ : ContDiffOn ℝ ∞ χ bkH3) (hf : ContDiffOn ℝ ∞ f bkH3)
    (hχb : ∀ z ∈ bkH3, χ z ^ 2 ≤ 1) (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D) :
    IntegrableOn (fun z => (χ z * f z) * (χ z * f z) / z.2 ^ 3) D :=
  hfL2.mono' (((((hχ.mul hf).continuousOn.mul (hχ.mul hf).continuousOn).div (continuous_snd.pow 3).continuousOn
    fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hDsub).aestronglyMeasurable hDm)
    (by filter_upwards [ae_restrict_mem hDm] with z hz
        have hnn : 0 ≤ f z * f z / z.2 ^ 3 := div_nonneg (mul_self_nonneg _) (pow_pos (hDsub hz) 3).le
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_self_nonneg _) (pow_pos (hDsub hz) 3).le),
          show (χ z * f z) * (χ z * f z) / z.2 ^ 3 = χ z ^ 2 * (f z * f z / z.2 ^ 3) by ring]
        exact mul_le_of_le_one_left hnn (hχb z (hDsub hz)))

private theorem bkH3_energy_mul_integrable {D : Set BKH3Coordinates} (hDm : MeasurableSet D) (hDsub : D ⊆ bkH3)
    {χ f : BKH3Coordinates → ℝ} (hχ : ContDiffOn ℝ ∞ χ bkH3) (hf : ContDiffOn ℝ ∞ f bkH3)
    {M : ℝ} (_hM : 0 ≤ M) (hχb : ∀ z ∈ bkH3, χ z ^ 2 ≤ 1) (hχg : ∀ z ∈ bkH3, bkH3HypGradSq χ z ≤ M)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D) (hfEn : IntegrableOn (bkH3EnergyDensity f) D) :
    IntegrableOn (bkH3EnergyDensity (fun z => χ z * f z)) D := by
  refine ((hfEn.const_mul 2).add (hfL2.const_mul (2 * M))).mono' (((bkH3_energy_contOn (hχ.mul hf)).mono hDsub).aestronglyMeasurable hDm) ?_
  filter_upwards [ae_restrict_mem hDm] with z hz
  have hzb := hDsub hz; rw [Real.norm_eq_abs, abs_of_nonneg (bkH3EnergyDensity_nonneg _ hzb)]
  have hχd := (hχ.differentiableOn (by simp) z hzb).differentiableAt (bkH3_open.mem_nhds hzb)
  have hfd := (hf.differentiableOn (by simp) z hzb).differentiableAt (bkH3_open.mem_nhds hzb)
  have hc (j : Fin 3) : bkH3Partial j (fun w => χ w * f w) z ^ 2 ≤ 2 * bkH3Partial j f z ^ 2 + 2 * f z ^ 2 * bkH3Partial j χ z ^ 2 := by
    have hm : bkH3Partial j (fun w => χ w * f w) z = bkH3Partial j χ z * f z + χ z * bkH3Partial j f z := by
      simp only [bkH3Partial, fderiv_fun_mul hχd hfd, add_apply, smul_apply, smul_eq_mul]; ring
    rw [hm]; nlinarith only [sq_nonneg (bkH3Partial j χ z * f z - χ z * bkH3Partial j f z), hχb z hzb, sq_nonneg (bkH3Partial j f z)]
  have hy : (0 : ℝ) < z.2 := hzb
  unfold bkH3EnergyDensity
  calc (∑ j, bkH3Partial j (fun w => χ w * f w) z ^ 2) / z.2
      ≤ (∑ j, (2 * bkH3Partial j f z ^ 2 + 2 * f z ^ 2 * bkH3Partial j χ z ^ 2)) / z.2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hc j) hy.le
    _ = 2 * ((∑ j, bkH3Partial j f z ^ 2) / z.2) + 2 * f z ^ 2 * (bkH3HypGradSq χ z / z.2 ^ 3) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div]; unfold bkH3HypGradSq; field_simp [hy.ne']
    _ ≤ 2 * ((∑ j, bkH3Partial j f z ^ 2) / z.2) + 2 * M * (f z * f z / z.2 ^ 3) := by
        have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hχg z hzb) (pow_pos hy 3).le) (show 0 ≤ 2 * f z ^ 2 by positivity)
        linarith [show 2 * f z ^ 2 * (M / z.2 ^ 3) = 2 * M * (f z * f z / z.2 ^ 3) by ring]

private theorem bkH3_doubledOpen_hardy_lintegral {g₁ : BKH3Coordinates → ℝ} (hg₁ : ContDiffOn ℝ ∞ g₁ bkH3)
    (hzero1 : ∀ z ∈ bkSimpleBaseCore, g₁ z = 0)
    (hzero2 : ∀ z ∈ bkSimpleBaseCore, g₁ (bkH3Act bkH3HalfTranslation⁻¹ z) = 0)
    (hLfin : (∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (g₁ z ^ 2 / z.2 ^ 3)) < ⊤)
    (hEfin : (∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (bkH3EnergyDensity g₁ z)) < ⊤) :
    (∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (g₁ z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (bkH3EnergyDensity g₁ z) := by
  rw [bkH3DoubledOpen_split_lintegral] at hLfin hEfin
  rw [bkH3DoubledOpen_split_lintegral, bkH3DoubledOpen_split_lintegral]
  refine add_le_add ?_ ?_
  · exact bkH3_simpleChamber_hardy_lintegral hg₁ hzero1
      (bkH3_integrableOn_of_lintegral h3_simple_chamber_measurable (((hg₁.continuousOn.pow 2).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono fun _ h => h.1)
        (fun _ h => div_nonneg (sq_nonneg _) (pow_pos h.1 3).le) (lt_of_le_of_lt le_self_add hLfin))
      (bkH3_integrableOn_of_lintegral h3_simple_chamber_measurable ((bkH3_energy_contOn hg₁).mono fun _ h => h.1)
        (fun _ h => bkH3EnergyDensity_nonneg _ h.1) (lt_of_le_of_lt le_self_add hEfin))
  · have hHm := (bkH3Act_image_lintegral_hyp bkH3HalfTranslation⁻¹ h3_simple_chamber_measurable (fun _ h => h.1) (fun _ => 1)).1
    refine bkH3_hardy_pullback bkH3HalfTranslation hHm (by rintro _ ⟨w, hw, rfl⟩; exact bkH3Act_mem _ hw.1)
      h3_simple_chamber_measurable (fun _ h => h.1)
      (by ext w; exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => by rw [← h, ← bkH3Act_mul _ _ hu.1, mul_inv_cancel, bkH3Act_one hu.1]; exact hu,
        fun hw => ⟨bkH3Act bkH3HalfTranslation⁻¹ w, ⟨w, hw, rfl⟩, by rw [← bkH3Act_mul _ _ hw.1, mul_inv_cancel, bkH3Act_one hw.1]⟩⟩)
      hg₁ (lt_of_le_of_lt le_add_self hLfin) (lt_of_le_of_lt le_add_self hEfin) fun hL2'' hE2'' =>
      bkH3_simpleChamber_hardy_lintegral (hg₁.comp (bkH3Act_contDiffOn _) fun _ hz => bkH3Act_mem _ hz) hzero2 hL2'' hE2''

/-- Level-`q` end Hardy inequality for `bkIMSChi1 R * f` (`R ≥ 6`) on any fundamental domain `D_q`. -/
theorem bkH3_level_q_end_hardy (q : ℕ) [NeZero q] {R : ℝ} (hR : 6 ≤ R)
    {D_q : Set BKH3Coordinates} (hDq : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q)
    {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D_q) (hfEn : IntegrableOn (bkH3EnergyDensity f) D_q) :
    (∫ z in D_q, (bkIMSChi1 R z * f z) * (bkIMSChi1 R z * f z) / z.2 ^ 3) ≤
      ∫ z in D_q, bkH3EnergyDensity (fun w => bkIMSChi1 R w * f w) z := by
  have hR1 : 1 ≤ R := by linarith
  have hexp300 : (300 : ℝ) ≤ Real.exp R := by
    have h26 : (2.6 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    calc (300 : ℝ) ≤ (2.6 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h26 6
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp R := Real.exp_le_exp.mpr hR
  let g z := bkIMSChi1 R z * f z
  have hg : ContDiffOn ℝ ∞ g bkH3 := (bkIMSChi1_contDiffOn hR1).mul hf
  have hgInv : bkH3Invariant (bkAppendixH3Subgroup q) g := fun γ z hz => by
    dsimp [g]; rw [bkIMSChi1_invariant R ⟨γ.val, h3Level_le q γ.property⟩ z hz, hfInv γ z hz]
  obtain ⟨C_ims, _, hCims⟩ := bkIMSChi_gradSq_le
  have hχb : ∀ z ∈ bkH3, bkIMSChi1 R z ^ 2 ≤ 1 := fun z _ => by nlinarith only [bkIMSChi_sq_sum R z, sq_nonneg (bkIMSChi0 R z)]
  have hgL2 := bkH3_mul_L2_integrable hDq.1 hDq.2.1 (bkIMSChi1_contDiffOn hR1) hf hχb hfL2
  have hgEn := bkH3_energy_mul_integrable hDq.1 hDq.2.1 (bkIMSChi1_contDiffOn hR1) hf (M := C_ims / R ^ 2) (by positivity) hχb
    (fun z hz => by linarith [hCims R hR1 z hz, show 0 ≤ bkH3HypGradSq (bkIMSChi0 R) z from bkH3GradSq_nonneg _ _]) hfL2 hfEn
  let G_L := bkH3.indicator fun z => ENNReal.ofReal (g z ^ 2)
  let G_E := bkH3.indicator fun z => ENNReal.ofReal (bkH3GradSq g z)
  have hG_Lc : ContinuousOn (fun z => g z ^ 2) bkH3 := hg.continuousOn.pow 2
  have hG_Ec : ContinuousOn (bkH3GradSq g) bkH3 :=
    (continuous_snd.pow 2).continuousOn.mul (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hg).continuousOn).pow 2)
  have hG_Einv : bkH3Invariant (bkAppendixH3Subgroup q) (bkH3GradSq g) := fun k z hz => by
    rw [← bkH3GradSq_comp_act k.val hz ((hg.differentiableOn (by simp) _ (bkH3Act_mem k.val hz)).differentiableAt (bkH3_open.mem_nhds (bkH3Act_mem k.val hz)))]
    have hev : (fun w => g (bkH3Act k.val w)) =ᶠ[𝓝 z] g := Filter.eventually_of_mem (bkH3_open.mem_nhds hz) fun w hw => hgInv k w hw
    unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq]
  have hunfL := bkH3_level_q_unfold_chamber q hDq (bkH3_measurable_indicator_of_contOn hG_Lc)
    (fun k z hz => by simp [hz, bkH3Act_mem k.val hz, hgInv k z hz])
  have hunfE := bkH3_level_q_unfold_chamber q hDq (bkH3_measurable_indicator_of_contOn hG_Ec)
    (fun k z hz => by simp [hz, bkH3Act_mem k.val hz, hG_Einv k z hz])
  have hL_eq : (∫⁻ z in D_q, ENNReal.ofReal (g z * g z / z.2 ^ 3)) = ∫⁻ z in D_q, G_L z * ENNReal.ofReal (1 / z.2 ^ 3) :=
    setLIntegral_congr_fun hDq.1 fun z hz => by
      dsimp only [G_L]; rw [indicator_of_mem (hDq.2.1 hz), ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div, sq]
  have hE_eq : (∫⁻ z in D_q, ENNReal.ofReal (bkH3EnergyDensity g z)) = ∫⁻ z in D_q, G_E z * ENNReal.ofReal (1 / z.2 ^ 3) :=
    setLIntegral_congr_fun hDq.1 fun z hz => by
      dsimp only [G_E]; rw [indicator_of_mem (hDq.2.1 hz), ← ENNReal.ofReal_mul (bkH3GradSq_nonneg g z), mul_one_div,
        ← bkH3EnergyDensity_eq_gradSq g (hDq.2.1 hz)]
  have hL_lt : (∫⁻ z in D_q, G_L z * ENNReal.ofReal (1 / z.2 ^ 3)) < ⊤ :=
    hL_eq ▸ bkH3_lintegral_lt_top_of_integrable hDq.1 (fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le) hgL2
  have hE_lt : (∫⁻ z in D_q, G_E z * ENNReal.ofReal (1 / z.2 ^ 3)) < ⊤ :=
    hE_eq ▸ bkH3_lintegral_lt_top_of_integrable hDq.1 (fun _ hz => bkH3EnergyDensity_nonneg g (hDq.2.1 hz)) hgEn
  have hsplit (G : BKH3Coordinates → ℝ≥0∞) (hGm : Measurable G) :
      (∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) =
        ∑ x : BKAppendixQuotient q, ∫⁻ z in bkH3DoubledOpen, G (bkH3Act (bkCosetRep q x).val z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
    have hm (x : BKAppendixQuotient q) :
        Measurable (fun z : BKH3Coordinates => G (bkH3Act (bkCosetRep q x).val z) * ENNReal.ofReal (1 / z.2 ^ 3)) :=
      (hGm.comp (measurable_bkH3Act _)).mul (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3)))
    rw [← lintegral_finsetSum _ fun x _ => hm x]
    exact lintegral_congr fun z => Finset.sum_mul _ _ _
  have hsum_le : (∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient q, G_L (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) ≤
      ∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient q, G_E (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3) := by
    rw [hsplit G_L (bkH3_measurable_indicator_of_contOn hG_Lc), hsplit G_E (bkH3_measurable_indicator_of_contOn hG_Ec)]
    refine Finset.sum_le_sum fun x _ => ?_
    let γ := bkCosetRep q x; let g₁ w := g (bkH3Act γ.val w)
    have hLeq : (∫⁻ z in bkH3DoubledOpen, G_L (bkH3Act γ.val z) * ENNReal.ofReal (1 / z.2 ^ 3)) = ∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (g₁ z ^ 2 / z.2 ^ 3) :=
      setLIntegral_congr_fun bkH3DoubledOpen_measurable fun z hz => by
        dsimp only [G_L, g₁]; rw [indicator_of_mem (bkH3Act_mem γ.val hz.1), ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
    have hEeq : (∫⁻ z in bkH3DoubledOpen, G_E (bkH3Act γ.val z) * ENNReal.ofReal (1 / z.2 ^ 3)) = ∫⁻ z in bkH3DoubledOpen, ENNReal.ofReal (bkH3EnergyDensity g₁ z) :=
      setLIntegral_congr_fun bkH3DoubledOpen_measurable fun z hz => by
        have hd := (hg.differentiableOn (by simp) _ (bkH3Act_mem γ.val hz.1)).differentiableAt (bkH3_open.mem_nhds (bkH3Act_mem γ.val hz.1))
        dsimp only [G_E]
        rw [indicator_of_mem (bkH3Act_mem γ.val hz.1), ← bkH3GradSq_comp_act γ.val hz.1 hd,
          ← ENNReal.ofReal_mul (bkH3GradSq_nonneg _ _), mul_one_div, ← bkH3EnergyDensity_eq_gradSq g₁ hz.1]
    have hfin {G : BKH3Coordinates → ℝ≥0∞}
        (hunf : (2 : ℝ≥0∞) * (∫⁻ z in D_q, G z * ENNReal.ofReal (1 / z.2 ^ 3)) =
          (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) *
            ∫⁻ z in bkH3DoubledOpen, (∑ y : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q y).val z)) *
              ENNReal.ofReal (1 / z.2 ^ 3))
        (hlt : (∫⁻ z in D_q, G z * ENNReal.ofReal (1 / z.2 ^ 3)) < ⊤) :
        (∫⁻ z in bkH3DoubledOpen, G (bkH3Act γ.val z) * ENNReal.ofReal (1 / z.2 ^ 3)) < ⊤ := by
      have hm := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) hlt; rw [hunf] at hm
      exact lt_of_le_of_lt (setLIntegral_mono_ae' bkH3DoubledOpen_measurable (Eventually.of_forall fun z _ => by
        gcongr; exact Finset.single_le_sum (f := fun y : BKAppendixQuotient q => G (bkH3Act (bkCosetRep q y).val z))
          (fun _ _ => zero_le) (Finset.mem_univ x)))
        (lt_of_le_of_lt (le_mul_of_one_le_left' (Nat.one_le_cast.mpr (bkH3StabMult_pos _))) hm)
    rw [hLeq, hEeq]
    exact bkH3_doubledOpen_hardy_lintegral (hg.comp (bkH3Act_contDiffOn γ.val) fun _ hz => bkH3Act_mem _ hz)
      (fun z hz => by dsimp [g₁, g]; rw [bkIMSChi1_invariant R γ z hz.1.1.1, bkIMSChi1_eq_zero_of_height hR1 hz.1.1.1 ((bkSimpleBaseCore_height_le hz).1.trans (by linarith)), zero_mul])
      (fun z hz => by dsimp [g₁, g]; rw [bkIMSChi1_invariant R γ _ (bkH3Act_mem _ hz.1.1.1), bkIMSChi1_eq_zero_of_height hR1 (bkH3Act_mem _ hz.1.1.1) ((bkSimpleBaseCore_height_le hz).2.trans hexp300), zero_mul])
      (hLeq ▸ hfin hunfL hL_lt) (hEeq ▸ hfin hunfE hE_lt)
  have hDq_le : (∫⁻ z in D_q, G_L z * ENNReal.ofReal (1 / z.2 ^ 3)) ≤
      ∫⁻ z in D_q, G_E z * ENNReal.ofReal (1 / z.2 ^ 3) := by
    have h2 : (2 : ℝ≥0∞) * (∫⁻ z in D_q, G_L z * ENNReal.ofReal (1 / z.2 ^ 3)) ≤
        (2 : ℝ≥0∞) * (∫⁻ z in D_q, G_E z * ENNReal.ofReal (1 / z.2 ^ 3)) := by
      rw [hunfL, hunfE]; gcongr
    have hmul : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (∫⁻ z in D_q, G_L z * ENNReal.ofReal (1 / z.2 ^ 3))) ≤
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * (∫⁻ z in D_q, G_E z * ENNReal.ofReal (1 / z.2 ^ 3))) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, one_mul] at hmul
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hDq.1] with z hz; exact div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le) hgL2.1,
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hDq.1] with z hz; exact bkH3EnergyDensity_nonneg g (hDq.2.1 hz)) hgEn.1,
      hL_eq, hE_eq]
  exact (ENNReal.toReal_le_toReal hL_lt.ne hE_lt.ne).mpr hDq_le

/-- Uniform-in-level IMS end bound with explicit constant `1024`. -/
theorem bkH3_level_q_ims_end_bound_explicit (δ : ℝ)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) :
    ∀ (q : ℕ) [NeZero q] (R : ℝ), 6 ≤ R →
      ∀ (D_q : Set BKH3Coordinates), bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q →
      let T_R := Real.exp (18 * R + bkShiftConst + 1)
      let K_q : Set BKH3Coordinates :=
        {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T_R}
      MeasurableSet K_q ∧ K_q ⊆ D_q ∧
      ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
        bkH3Invariant (bkAppendixH3Subgroup q) f →
        IntegrableOn (fun z => f z * f z / z.2 ^ 3) D_q → IntegrableOn (bkH3EnergyDensity f) D_q →
        (1 - δ * (2 - δ)) * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤
          ((∫ z in D_q, bkH3EnergyDensity f z) - δ * (2 - δ) * bkH3ScalarProduct D_q f f) +
            (1024 / R ^ 2) * bkH3ScalarProduct D_q f f := by
  let C_ims : ℝ := 1024
  have hCpos : 0 < C_ims := by norm_num
  have hCims := bkIMSChi_gradSq_le_explicit
  intro q _ R hR D_q hDq
  have hR1 : 1 ≤ R := by linarith
  let T_R := Real.exp (18 * R + bkShiftConst + 1)
  let K_q : Set BKH3Coordinates := {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T_R}
  have hKqm : MeasurableSet K_q := by
    have hh : Measurable h3Height := by unfold h3Height; fun_prop
    rw [show K_q = D_q ∩ ⋃ g : bkAppendixH3Subgroup 1, {z | h3Height (bkH3Act g.val z) ≤ T_R} by ext z; simp [K_q]]
    exact hDq.1.inter (MeasurableSet.iUnion fun g => measurableSet_le (hh.comp (measurable_bkH3Act g.val)) measurable_const)
  refine ⟨hKqm, fun _ h => h.1, fun f hf hfInv hfL2 hfEn => ?_⟩
  let χ₀ := bkIMSChi0 R; let χ₁ := bkIMSChi1 R
  have hχ₀b : ∀ z ∈ bkH3, χ₀ z ^ 2 ≤ 1 := fun z _ => by nlinarith only [bkIMSChi_sq_sum R z, sq_nonneg (χ₁ z)]
  have hχ₁b : ∀ z ∈ bkH3, χ₁ z ^ 2 ≤ 1 := fun z _ => by nlinarith only [bkIMSChi_sq_sum R z, sq_nonneg (χ₀ z)]
  have hE0 := bkH3_energy_mul_integrable hDq.1 hDq.2.1 (bkIMSChi0_contDiffOn hR1) hf (M := C_ims / R ^ 2) (by positivity) hχ₀b
    (fun z hz => by linarith [hCims R hR1 z hz, show 0 ≤ bkH3HypGradSq χ₁ z from bkH3GradSq_nonneg _ _]) hfL2 hfEn
  have hE1 := bkH3_energy_mul_integrable hDq.1 hDq.2.1 (bkIMSChi1_contDiffOn hR1) hf (M := C_ims / R ^ 2) (by positivity) hχ₁b
    (fun z hz => by linarith [hCims R hR1 z hz, show 0 ≤ bkH3HypGradSq χ₀ z from bkH3GradSq_nonneg _ _]) hfL2 hfEn
  have hL0 := bkH3_mul_L2_integrable hDq.1 hDq.2.1 (bkIMSChi0_contDiffOn hR1) hf hχ₀b hfL2
  have hL1 := bkH3_mul_L2_integrable hDq.1 hDq.2.1 (bkIMSChi1_contDiffOn hR1) hf hχ₁b hfL2
  have hErrInt : IntegrableOn (fun z => (bkH3HypGradSq χ₀ z + bkH3HypGradSq χ₁ z) * (f z ^ 2 / z.2 ^ 3)) D_q := by
    have hgc (χ : BKH3Coordinates → ℝ) (hχ : ContDiffOn ℝ ∞ χ bkH3) : ContinuousOn (bkH3HypGradSq χ) bkH3 :=
      (continuous_snd.pow 2).continuousOn.mul (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hχ).continuousOn).pow 2)
    refine (hfL2.const_mul (C_ims / R ^ 2)).mono'
      (((((hgc χ₀ (bkIMSChi0_contDiffOn hR1)).add (hgc χ₁ (bkIMSChi1_contDiffOn hR1))).mul
        ((hf.continuousOn.pow 2).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz))).mono hDq.2.1).aestronglyMeasurable hDq.1) ?_
    filter_upwards [ae_restrict_mem hDq.1] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (show 0 ≤ bkH3HypGradSq χ₀ z from bkH3GradSq_nonneg _ _)
      (show 0 ≤ bkH3HypGradSq χ₁ z from bkH3GradSq_nonneg _ _))
      (div_nonneg (sq_nonneg _) (pow_pos (hDq.2.1 hz) 3).le)), show f z ^ 2 / z.2 ^ 3 = f z * f z / z.2 ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right (hCims R hR1 z (hDq.2.1 hz)) (div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le)
  have hims_eq : (∫ z in D_q, bkH3EnergyDensity (fun w => χ₀ w * f w) z) + (∫ z in D_q, bkH3EnergyDensity (fun w => χ₁ w * f w) z) =
      (∫ z in D_q, bkH3EnergyDensity f z) + (∫ z in D_q, (bkH3HypGradSq χ₀ z + bkH3HypGradSq χ₁ z) * (f z ^ 2 / z.2 ^ 3)) := by
    rw [← integral_add hE0 hE1, ← integral_add hfEn hErrInt]
    exact setIntegral_congr_fun hDq.1 fun z hz => bkH3_ims_identity (hDq.2.1 hz)
      (((bkIMSChi0_contDiffOn hR1).differentiableOn (by simp) z (hDq.2.1 hz)).differentiableAt (bkH3_open.mem_nhds (hDq.2.1 hz)))
      (((bkIMSChi1_contDiffOn hR1).differentiableOn (by simp) z (hDq.2.1 hz)).differentiableAt (bkH3_open.mem_nhds (hDq.2.1 hz)))
      ((hf.differentiableOn (by simp) z (hDq.2.1 hz)).differentiableAt (bkH3_open.mem_nhds (hDq.2.1 hz)))
      (Filter.eventually_of_mem (bkH3_open.mem_nhds (hDq.2.1 hz)) fun w _ => bkIMSChi_sq_sum R w)
  have hErr_le : (∫ z in D_q, (bkH3HypGradSq χ₀ z + bkH3HypGradSq χ₁ z) * (f z ^ 2 / z.2 ^ 3)) ≤ (C_ims / R ^ 2) * bkH3ScalarProduct D_q f f := by
    unfold bkH3ScalarProduct; rw [← integral_const_mul]
    exact setIntegral_mono_on hErrInt (hfL2.const_mul _) hDq.1 fun z hz => by
      rw [show f z ^ 2 / z.2 ^ 3 = f z * f z / z.2 ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (hCims R hR1 z (hDq.2.1 hz)) (div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le)
  have hgs0 : δ * (2 - δ) * bkH3ScalarProduct D_q (fun w => χ₀ w * f w) (fun w => χ₀ w * f w) ≤
      ∫ z in D_q, bkH3EnergyDensity (fun w => χ₀ w * f w) z := by
    have hq := (bkH3_ground_energy_quotient_eigen q δ hDq hφ hφInv hφPos hφEigen ((bkIMSChi0_contDiffOn hR1).mul hf)
      (fun γ z hz => by rw [bkIMSChi0_invariant R ⟨γ.val, h3Level_le q γ.property⟩ z hz, hfInv γ z hz]) hL0 hE0).2
    have hnn := setIntegral_nonneg (μ := volume) hDq.1 fun z hz =>
      mul_nonneg (sq_nonneg (φ z)) (bkH3EnergyDensity_nonneg (fun w => χ₀ w * f w / φ w) (hDq.2.1 hz))
    linarith
  have hhardy1 := bkH3_level_q_end_hardy q hR hDq hf hfInv hfL2 hfEn
  have hMsum : bkH3ScalarProduct D_q (fun w => χ₀ w * f w) (fun w => χ₀ w * f w) +
      bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) = bkH3ScalarProduct D_q f f := by
    unfold bkH3ScalarProduct; rw [← integral_add hL0 hL1]
    exact setIntegral_congr_fun hDq.1 fun z _ => by linear_combination (f z * f z / z.2 ^ 3) * bkIMSChi_sq_sum R z
  have htail_le : (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤ bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) := by
    calc (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3)
        = ∫ z in D_q \ K_q, (χ₁ z * f z) * (χ₁ z * f z) / z.2 ^ 3 :=
          setIntegral_congr_fun (hDq.1.diff hKqm) fun z hz => by
            have hgt : ∀ g : bkAppendixH3Subgroup 1, T_R < h3Height (bkH3Act g.val z) :=
              fun g => by by_contra hle; exact hz.2 ⟨hz.1, g, le_of_not_gt hle⟩
            rw [show χ₁ z = 1 from bkIMSChi1_eq_one_of_orbit_gt hR1 (hDq.2.1 hz.1) hgt]; ring
      _ ≤ bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) :=
          setIntegral_mono_set hL1 ((ae_restrict_iff' hDq.1).mpr (Eventually.of_forall fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le))
            (Eventually.of_forall sdiff_subset)
  have hmul := mul_le_mul_of_nonneg_left htail_le (show 0 ≤ 1 - δ * (2 - δ) by nlinarith only [sq_nonneg (δ - 1)])
  change bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) ≤
    ∫ z in D_q, bkH3EnergyDensity (fun w => χ₁ w * f w) z at hhardy1
  change (1 - δ * (2 - δ)) * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤ _
  have hlin : δ * (2 - δ) * bkH3ScalarProduct D_q (fun w => χ₀ w * f w) (fun w => χ₀ w * f w) +
      δ * (2 - δ) * bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) =
      δ * (2 - δ) * bkH3ScalarProduct D_q f f := by rw [← mul_add, hMsum]
  have hlin2 : (1 - δ * (2 - δ)) * bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) =
      bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) -
      δ * (2 - δ) * bkH3ScalarProduct D_q (fun w => χ₁ w * f w) (fun w => χ₁ w * f w) := by ring
  linarith

/-- Uniform-in-level IMS end bound: a single constant `C_ims > 0` independent of `q`. -/
theorem bkH3_level_q_ims_end_bound (δ : ℝ)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) :
    ∃ C_ims : ℝ, 0 < C_ims ∧ ∀ (q : ℕ) [NeZero q] (R : ℝ), 6 ≤ R →
      ∀ (D_q : Set BKH3Coordinates), bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q →
      let T_R := Real.exp (18 * R + bkShiftConst + 1)
      let K_q : Set BKH3Coordinates :=
        {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T_R}
      MeasurableSet K_q ∧ K_q ⊆ D_q ∧
      ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
        bkH3Invariant (bkAppendixH3Subgroup q) f →
        IntegrableOn (fun z => f z * f z / z.2 ^ 3) D_q → IntegrableOn (bkH3EnergyDensity f) D_q →
        (1 - δ * (2 - δ)) * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤
          ((∫ z in D_q, bkH3EnergyDensity f z) - δ * (2 - δ) * bkH3ScalarProduct D_q f f) +
            (C_ims / R ^ 2) * bkH3ScalarProduct D_q f f :=
  ⟨1024, by norm_num, bkH3_level_q_ims_end_bound_explicit δ hφ hφInv hφPos hφEigen⟩

/-! ### Section 5: Explicit `BKH3Box` cover, overlap bound, base gap, and cover core concentration -/

def bkH3HeightBox (T : ℝ) (hT : 2 ≤ T) : BKH3Box where
  a₁ := -T
  b₁ := T
  a₂ := -T
  b₂ := T
  a₃ := 1 / T
  b₃ := T
  h₁ := by linarith
  h₂ := by linarith
  h₃ := by rw [div_lt_iff₀ (by linarith : 0 < T)]; nlinarith only [hT]
  hpos := by positivity

theorem h3Height_sublevel_subset_box {T : ℝ} (hT : 2 ≤ T) :
    {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z ≤ T} ⊆ (bkH3HeightBox T hT).toSet := by
  intro z ⟨hz, hle⟩; have hy : 0 < z.2 := hz; have hTp : 0 < T := by linarith
  have h1 : 1 / z.2 ≤ T := by unfold h3Height at hle; linarith [show 0 ≤ (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 by positivity]
  have h2 : z.2 ≤ T := by
    have : z.2 ≤ h3Height z := by
      unfold h3Height
      have : (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 + 1 / z.2 - z.2 = ‖z.1‖ ^ 2 / z.2 + 1 / z.2 := by field_simp [hy.ne']; ring
      linarith [show 0 ≤ ‖z.1‖ ^ 2 / z.2 + 1 / z.2 by positivity]
    linarith
  have hxy : z.1.re ^ 2 + z.1.im ^ 2 ≤ T ^ 2 := by
    have : (z.1.re ^ 2 + z.1.im ^ 2) / z.2 ≤ h3Height z := by
      unfold h3Height; rw [Complex.sq_norm, Complex.normSq_apply]
      have : (z.1.re * z.1.re + z.1.im * z.1.im + z.2 ^ 2) / z.2 + 1 / z.2 - (z.1.re ^ 2 + z.1.im ^ 2) / z.2 = (z.2 ^ 2 + 1) / z.2 := by field_simp [hy.ne']; ring
      linarith [show 0 ≤ (z.2 ^ 2 + 1) / z.2 by positivity]
    have hmul := (div_le_iff₀ hy).mp (this.trans hle)
    nlinarith only [hmul, h2, hTp]
  dsimp only [BKH3Box.toSet, bkH3HeightBox]
  refine ⟨⟨by nlinarith only [hxy, hTp, sq_nonneg z.1.im], by nlinarith only [hxy, hTp, sq_nonneg z.1.im]⟩,
    ⟨by nlinarith only [hxy, hTp, sq_nonneg z.1.re], by nlinarith only [hxy, hTp, sq_nonneg z.1.re]⟩, ?_, h2⟩
  rw [div_le_iff₀ hTp]; linarith [(div_le_iff₀ hy).mp h1]

/-- Overlap multiplicity integral bound for any compact set `S ⊆ bkH3` with explicit orbit bound `M`. -/
theorem bkH3_compact_integral_le_overlap_of_bound {S : Set BKH3Coordinates} (hS : IsCompact S) (hSH : S ⊆ bkH3)
    (M : ℕ) (hM : ∀ {z : BKH3Coordinates}, z ∈ bkH3 → ∀ F : Finset (bkAppendixH3Subgroup 1),
      (∀ g ∈ F, bkH3Act g.val z ∈ S) → F.card ≤ M) :
    ∀ {D₁ : Set BKH3Coordinates}, bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁ →
      ∀ {H : BKH3Coordinates → ℝ}, ContinuousOn H bkH3 → (∀ z ∈ bkH3, 0 ≤ H z) →
        bkH3Invariant (bkAppendixH3Subgroup 1) H → IntegrableOn (fun z => H z / z.2 ^ 3) D₁ →
        (∫ z in S, H z / z.2 ^ 3) ≤ ((M + 1 : ℕ) : ℝ) * ∫ z in D₁, H z / z.2 ^ 3 := by
  intro D₁ hD₁ H hHc hHnn hHinv hIntD
  let G : BKH3Coordinates → ℝ≥0∞ := S.indicator fun z => ENNReal.ofReal (H z)
  have hGm : Measurable G := by
    have heq : G = S.indicator (bkH3.indicator fun z => ENNReal.ofReal (H z)) := by
      funext z; by_cases hz : z ∈ S
      · simp [G, indicator_of_mem hz, indicator_of_mem (hSH hz)]
      · simp [G, indicator_of_notMem hz]
    rw [heq]; exact (bkH3_measurable_indicator_of_contOn hHc).indicator hS.measurableSet
  have hRHS : (∫⁻ w in S, ENNReal.ofReal (H w / w.2 ^ 3)) ≤
      (bkH3StabMult (bkAppendixH3Subgroup 1) : ℝ≥0∞) * ∫⁻ w in bkH3, G w * ENNReal.ofReal (1 / w.2 ^ 3) := by
    calc (∫⁻ w in S, ENNReal.ofReal (H w / w.2 ^ 3))
        = ∫⁻ w in bkH3, G w * ENNReal.ofReal (1 / w.2 ^ 3) := by
          rw [← Measure.restrict_restrict_of_subset hSH, ← lintegral_indicator hS.measurableSet]
          refine setLIntegral_congr_fun bkH3_open.measurableSet fun w hw => ?_
          by_cases hws : w ∈ S
          · dsimp only [G]; rw [indicator_of_mem hws, indicator_of_mem hws, ← ENNReal.ofReal_mul (hHnn w hw), mul_one_div]
          · dsimp only [G]; rw [indicator_of_notMem hws, indicator_of_notMem hws, zero_mul]
      _ ≤ _ := le_mul_of_one_le_left' (Nat.one_le_cast.mpr (bkH3StabMult_pos _))
  have hLHS : (∫⁻ z in D₁, (∑' g : bkAppendixH3Subgroup 1, G (bkH3Act g.val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) ≤
      ((M + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z in D₁, ENNReal.ofReal (H z / z.2 ^ 3) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono_ae' hD₁.1 (Eventually.of_forall fun z hz => ?_)
    have hzb := hD₁.2.1 hz
    have hfin : {g : bkAppendixH3Subgroup 1 | bkH3Act g.val z ∈ S}.Finite :=
      ((bkH3_compact_translates_finite (isCompact_singleton.union hS) (union_subset (singleton_subset_iff.mpr hzb) hSH)).preimage
        Subtype.val_injective.injOn).subset fun g hg => ⟨g.property, z, Or.inl rfl, Or.inr hg⟩
    have hsum : (∑' g : bkAppendixH3Subgroup 1, G (bkH3Act g.val z)) ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H z) := by
      rw [tsum_eq_sum (s := hfin.toFinset) fun g hg => by simp [G, show bkH3Act g.val z ∉ S from fun h => hg ((Set.Finite.mem_toFinset hfin).mpr h)]]
      calc ∑ g ∈ hfin.toFinset, G (bkH3Act g.val z)
          = ∑ _ ∈ hfin.toFinset, ENNReal.ofReal (H z) := Finset.sum_congr rfl fun g hg => by
              have hmem : bkH3Act g.val z ∈ S := (Set.Finite.mem_toFinset hfin).mp hg
              dsimp only [G]; rw [indicator_of_mem hmem, hHinv g z hzb]
        _ = (hfin.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (H z) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H z) := by
              gcongr; exact (hM hzb hfin.toFinset fun g hg => (Set.Finite.mem_toFinset hfin).mp hg).trans (Nat.le_succ M)
    calc _ ≤ (((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H z)) * ENNReal.ofReal (1 / z.2 ^ 3) := by gcongr
      _ = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (H z / z.2 ^ 3) := by rw [mul_assoc, ← ENNReal.ofReal_mul (hHnn z hzb), mul_one_div]
  have hle_lint := hRHS.trans ((bkH3_unfold_lintegral hD₁ hGm) ▸ hLHS)
  have hIntS : IntegrableOn (fun z => H z / z.2 ^ 3) S :=
    ((hHc.mono hSH).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt (hSH hz))).integrableOn_compact hS
  have hD_lt := bkH3_lintegral_lt_top_of_integrable hD₁.1 (fun _ hz => div_nonneg (hHnn _ (hD₁.2.1 hz)) (pow_pos (hD₁.2.1 hz) 3).le) hIntD
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hS.measurableSet] with z hz; exact div_nonneg (hHnn z (hSH hz)) (pow_pos (hSH hz) 3).le) hIntS.1,
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hD₁.1] with z hz; exact div_nonneg (hHnn z (hD₁.2.1 hz)) (pow_pos (hD₁.2.1 hz) 3).le) hIntD.1,
      ← ENNReal.toReal_natCast (M + 1), ← ENNReal.toReal_mul]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hle_lint (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hD_lt)).ne
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hD_lt).ne).mpr hle_lint

/-- Overlap multiplicity integral bound for any compact set `S ⊆ bkH3`. -/
theorem bkH3_compact_integral_le_overlap {S : Set BKH3Coordinates} (hS : IsCompact S) (hSH : S ⊆ bkH3) :
    ∃ M_ov : ℕ, 0 < M_ov ∧ ∀ {D₁ : Set BKH3Coordinates}, bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁ →
      ∀ {H : BKH3Coordinates → ℝ}, ContinuousOn H bkH3 → (∀ z ∈ bkH3, 0 ≤ H z) →
        bkH3Invariant (bkAppendixH3Subgroup 1) H → IntegrableOn (fun z => H z / z.2 ^ 3) D₁ →
        (∫ z in S, H z / z.2 ^ 3) ≤ (M_ov : ℝ) * ∫ z in D₁, H z / z.2 ^ 3 := by
  obtain ⟨M, hM⟩ := bkH3_compact_overlap_bound hS hSH
  exact ⟨M + 1, Nat.succ_pos M, bkH3_compact_integral_le_overlap_of_bound hS hSH M hM⟩

private theorem bkH3_cs_tail {E : Set BKH3Coordinates} (hEm : MeasurableSet E) (hEsub : E ⊆ bkH3)
    {f φ : BKH3Coordinates → ℝ} (hf : IntegrableOn (fun z => f z * f z / z.2 ^ 3) E)
    (hφ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) E) (hfφ : IntegrableOn (fun z => f z * φ z / z.2 ^ 3) E) :
    (∫ z in E, f z * φ z / z.2 ^ 3) ^ 2 ≤ (∫ z in E, f z * f z / z.2 ^ 3) * (∫ z in E, φ z * φ z / z.2 ^ 3) := by
  set A := ∫ z in E, f z * f z / z.2 ^ 3; set B := ∫ z in E, φ z * φ z / z.2 ^ 3; set C := ∫ z in E, f z * φ z / z.2 ^ 3
  have hq (t : ℝ) : 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    have hnn := setIntegral_nonneg (μ := volume) hEm fun z hz => div_nonneg (sq_nonneg (f z - t * φ z)) (pow_pos (hEsub hz) 3).le
    have hfun : (fun z => (f z - t * φ z) ^ 2 / z.2 ^ 3) =
        fun z => (f z * f z / z.2 ^ 3 - 2 * t * (f z * φ z / z.2 ^ 3)) + t ^ 2 * (φ z * φ z / z.2 ^ 3) := by funext z; ring
    have hsub : IntegrableOn (fun z => f z * f z / z.2 ^ 3 - 2 * t * (f z * φ z / z.2 ^ 3)) E :=
      hf.sub (hfφ.const_mul (2 * t))
    rwa [hfun, integral_add hsub (hφ.const_mul (t ^ 2)),
      integral_sub hf (hfφ.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hnn
  have hBnn : 0 ≤ B := setIntegral_nonneg hEm fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hEsub hz) 3).le
  rcases eq_or_lt_of_le hBnn with hB0 | hBpos
  · by_cases hC : C = 0
    · simp [hC, ← hB0]
    · have h := hq ((A + 1) / (2 * C)); rw [← hB0, mul_zero, add_zero] at h
      have : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hC]
      linarith
  · have h := hq (C / B); have : -2 * (C / B) * C + (C / B) ^ 2 * B = -(C ^ 2 / B) := by field_simp [hBpos.ne']; ring
    exact (div_le_iff₀ hBpos).mp (by linarith)

theorem bkH3_gap_of_ims_and_var {D₁ K : Set BKH3Coordinates}
    (hD₁m : MeasurableSet D₁) (hD₁sub : D₁ ⊆ bkH3) (hKm : MeasurableSet K) (hKsub : K ⊆ D₁)
    {φ : BKH3Coordinates → ℝ} (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφInt : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁) (hφNorm : bkH3ScalarProduct D₁ φ φ = 1)
    {lam₀ μ_end ε_IMS c_K : ℝ} (hgap_end : lam₀ < μ_end) (hε_nn : 0 ≤ ε_IMS) (hcK : 0 ≤ c_K)
    (htail : (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) < 1 / 4) (hε_small : ε_IMS < (3 / 4) * (μ_end - lam₀)) :
    let W_K := ∫ z in K, φ z ^ 2 / z.2 ^ 3
    let γ := (μ_end - lam₀) - ε_IMS / W_K
    let η₁ := W_K * γ / (c_K * W_K * γ + 1 + ε_IMS * c_K)
    0 < η₁ ∧ ∀ f : BKH3Coordinates → ℝ,
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₁ → IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₁ →
      bkH3ScalarProduct D₁ f φ = 0 →
      ((μ_end - lam₀) * (∫ z in D₁ \ K, f z * f z / z.2 ^ 3) ≤
        ((∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * bkH3ScalarProduct D₁ f f) + ε_IMS * bkH3ScalarProduct D₁ f f) →
      (let u := fun z => f z / φ z; let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
       (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤ c_K * ((∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * bkH3ScalarProduct D₁ f f)) →
      (lam₀ + η₁) * bkH3ScalarProduct D₁ f f ≤ ∫ z in D₁, bkH3EnergyDensity f z := by
  intro W_K γ η₁
  have hφsq : (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) = fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
  have hWsum : W_K + (∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3) = 1 := by
    rw [show W_K = ∫ z in K, φ z * φ z / z.2 ^ 3 by dsimp [W_K]; rw [hφsq],
      ← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm) (hφInt.mono_set hKsub) (hφInt.mono_set sdiff_subset),
      union_sdiff_cancel hKsub]; exact hφNorm
  have hWK_gt : (3 / 4 : ℝ) < W_K := by linarith
  have hWK_pos : 0 < W_K := by linarith
  have hγ_pos : 0 < γ := by
    dsimp [γ]; have : ε_IMS / W_K < μ_end - lam₀ := (div_lt_iff₀ hWK_pos).mpr (by nlinarith only [hε_small, hWK_gt, hgap_end]); linarith
  have hden_pos : 0 < c_K * W_K * γ + 1 + ε_IMS * c_K := by
    have h1 : 0 ≤ c_K * W_K * γ := by positivity
    have h2 : 0 ≤ ε_IMS * c_K := by positivity
    linarith
  refine ⟨div_pos (mul_pos hWK_pos hγ_pos) hden_pos, fun f hfInt hfφInt horth hims hvar => ?_⟩
  set M := bkH3ScalarProduct D₁ f f; set M_K := ∫ z in K, f z * f z / z.2 ^ 3
  set M_E := ∫ z in D₁ \ K, f z * f z / z.2 ^ 3; set Δ := (∫ z in D₁, bkH3EnergyDensity f z) - lam₀ * M
  let u := fun z => f z / φ z; let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / W_K
  have hKbk := hKsub.trans hD₁sub
  have hMsum : M_K + M_E = M := by
    dsimp [M, M_K, M_E, bkH3ScalarProduct]
    rw [← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm) (hfInt.mono_set hKsub) (hfInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
  have hshift := weighted_variance_shift (u := u) hKm (hφsq ▸ hφInt.mono_set hKsub)
    ((hfφInt.mono_set hKsub).congr_fun (fun z hz => by dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']) hKm)
    ((hfInt.mono_set hKsub).congr_fun (fun z hz => by dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']) hKm) hWK_pos 0
  have hMK_eq : M_K = (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) + W_K * avg_K ^ 2 := by
    have hL : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * (u z - 0) ^ 2) = M_K := setIntegral_congr_fun hKm fun z hz => by dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']; ring
    have ha : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * u z) / W_K = avg_K := by dsimp [avg_K, W_K]; congr 1; exact setIntegral_congr_fun hKm fun _ _ => by ring
    have hR : (∫ z in K, (φ z ^ 2 / z.2 ^ 3) * (u z - avg_K) ^ 2) = ∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3 := setIntegral_congr_fun hKm fun _ _ => by ring
    dsimp only at hshift; rw [hL, ha, hR] at hshift; linarith [show (0 - avg_K) ^ 2 = avg_K ^ 2 by ring]
  have hWK_avg : W_K * avg_K = -(∫ z in D₁ \ K, f z * φ z / z.2 ^ 3) := by
    have h1 : W_K * avg_K = ∫ z in K, f z * φ z / z.2 ^ 3 := by
      dsimp [avg_K]; rw [mul_div_cancel₀ _ hWK_pos.ne']; exact setIntegral_congr_fun hKm fun z hz => by dsimp [u]; field_simp [(hφPos z (hKbk hz)).ne']
    have hsp : bkH3ScalarProduct D₁ f φ = (∫ z in K, f z * φ z / z.2 ^ 3) + ∫ z in D₁ \ K, f z * φ z / z.2 ^ 3 := by
      unfold bkH3ScalarProduct; rw [← setIntegral_union disjoint_sdiff_self_right (hD₁m.diff hKm) (hfφInt.mono_set hKsub) (hfφInt.mono_set sdiff_subset), union_sdiff_cancel hKsub]
    linarith
  have hcs : (W_K * avg_K) ^ 2 ≤ M_E * (1 - W_K) := by
    rw [hWK_avg, neg_sq, show 1 - W_K = ∫ z in D₁ \ K, φ z * φ z / z.2 ^ 3 by linarith]
    exact bkH3_cs_tail (hD₁m.diff hKm) (fun _ h => hD₁sub h.1) (hfInt.mono_set sdiff_subset) (hφInt.mono_set sdiff_subset) (hfφInt.mono_set sdiff_subset)
  have hM_le : M ≤ c_K * Δ + (1 / W_K) * M_E := by
    have havg : W_K * avg_K ^ 2 ≤ ((1 - W_K) / W_K) * M_E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hWK_pos]; linarith [show (W_K * avg_K) ^ 2 = W_K * avg_K ^ 2 * W_K by ring, hcs]
    have h1 : (1 - W_K) / W_K + 1 = 1 / W_K := by field_simp [hWK_pos.ne']; ring
    linarith [hMsum, hMK_eq, hvar, havg, show ((1 - W_K) / W_K) * M_E + M_E = (1 / W_K) * M_E by rw [← add_one_mul, h1]]
  have hME_bound : γ * M_E ≤ (1 + ε_IMS * c_K) * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hM_le hε_nn
    have h2 : ε_IMS * ((1 / W_K) * M_E) = (ε_IMS / W_K) * M_E := by ring
    have h3 : (μ_end - lam₀) * M_E ≤ Δ + ε_IMS * M := hims
    dsimp [γ]; linarith [show (μ_end - lam₀ - ε_IMS / W_K) * M_E = (μ_end - lam₀) * M_E - (ε_IMS / W_K) * M_E by ring,
      show ε_IMS * (c_K * Δ + (1 / W_K) * M_E) = ε_IMS * c_K * Δ + (ε_IMS / W_K) * M_E by ring]
  have hM_final : (W_K * γ) * M ≤ (c_K * W_K * γ + 1 + ε_IMS * c_K) * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hM_le (mul_pos hWK_pos hγ_pos).le
    have h2 : (W_K * γ) * ((1 / W_K) * M_E) = γ * M_E := by field_simp [hWK_pos.ne']
    linarith [show (W_K * γ) * (c_K * Δ + (1 / W_K) * M_E) = c_K * W_K * γ * Δ + γ * M_E by rw [mul_add, h2]; ring]
  have hΔ_ge : η₁ * M ≤ Δ := by dsimp [η₁]; rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]; linarith
  dsimp [Δ] at hΔ_ge; linarith

theorem bkH3_level_one_box_var_bound {δ T c_B : ℝ} {M_ov : ℕ} (hT2 : 2 ≤ T) (hcB_pos : 0 < c_B)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z)
    (hφInt₀ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) (h3BaseDomain 1))
    {K : Set BKH3Coordinates} (hKm : MeasurableSet K) (hKsub : K ⊆ h3BaseDomain 1)
    (hKbox : K ⊆ (bkH3HeightBox T hT2).toSet) (hWK_pos : 0 < ∫ z in K, φ z ^ 2 / z.2 ^ 3)
    (hpoinc_B : ∀ u : BKH3Coordinates → ℝ, ContDiffOn ℝ 1 u bkH3 →
      let B := bkH3HeightBox T hT2
      let avg := (∫ z in B.toSet, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3)
      (∫ z in B.toSet, φ z ^ 2 * (u z - avg) ^ 2 / z.2 ^ 3) ≤ c_B * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z)
    (hMov : ∀ {H : BKH3Coordinates → ℝ}, ContinuousOn H bkH3 → (∀ z ∈ bkH3, 0 ≤ H z) →
      bkH3Invariant (bkAppendixH3Subgroup 1) H → IntegrableOn (fun z => H z / z.2 ^ 3) (h3BaseDomain 1) →
      (∫ z in (bkH3HeightBox T hT2).toSet, H z / z.2 ^ 3) ≤ (M_ov : ℝ) * ∫ z in h3BaseDomain 1, H z / z.2 ^ 3)
    {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup 1) f)
    (hfL2₀ : IntegrableOn (fun z => f z * f z / z.2 ^ 3) (h3BaseDomain 1))
    (hfEn₀ : IntegrableOn (bkH3EnergyDensity f) (h3BaseDomain 1))
    (hfφInt₀ : IntegrableOn (fun z => f z * φ z / z.2 ^ 3) (h3BaseDomain 1)) :
    let u z := f z / φ z
    let avg_K := (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in K, φ z ^ 2 / z.2 ^ 3)
    (∫ z in K, φ z ^ 2 * (u z - avg_K) ^ 2 / z.2 ^ 3) ≤
      (c_B * (M_ov : ℝ)) * ((∫ z in h3BaseDomain 1, bkH3EnergyDensity f z) - δ * (2 - δ) * bkH3ScalarProduct (h3BaseDomain 1) f f) := by
  let D₀ := h3BaseDomain 1; have hD₀ := h3BaseDomain_fundamental 1
  let B := bkH3HeightBox T hT2; let u z := f z / φ z
  have hu_cd : ContDiffOn ℝ ∞ u bkH3 := hf.div hφ fun z hz => (hφPos z hz).ne'
  have hφsq : (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) = fun z => φ z * φ z / z.2 ^ 3 := by funext z; ring
  let avg_B := (∫ z in B.toSet, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in B.toSet, φ z ^ 2 / z.2 ^ 3)
  have hvar_K : (∫ z in K, φ z ^ 2 * (u z - (∫ z in K, φ z ^ 2 * u z / z.2 ^ 3) / (∫ z in K, φ z ^ 2 / z.2 ^ 3)) ^ 2 / z.2 ^ 3) ≤
      ∫ z in K, φ z ^ 2 * (u z - avg_B) ^ 2 / z.2 ^ 3 := by
    have h1 := weighted_variance_le_const (u := u) hKm (hφsq ▸ hφInt₀.mono_set hKsub)
      ((hfφInt₀.mono_set hKsub).congr_fun (fun z hz => by dsimp [u]; field_simp [(hφPos z (hD₀.2.1 (hKsub hz))).ne']) hKm)
      ((hfL2₀.mono_set hKsub).congr_fun (fun z hz => by dsimp [u]; field_simp [(hφPos z (hD₀.2.1 (hKsub hz))).ne']) hKm) hWK_pos avg_B
    simpa only [show (fun z => (φ z ^ 2 / z.2 ^ 3) * u z) = fun z => φ z ^ 2 * u z / z.2 ^ 3 by funext z; ring,
      show ∀ c, (fun z => (φ z ^ 2 / z.2 ^ 3) * (u z - c) ^ 2) = fun z => φ z ^ 2 * (u z - c) ^ 2 / z.2 ^ 3 by intro c; funext z; ring] using h1
  have hvar_B : (∫ z in K, φ z ^ 2 * (u z - avg_B) ^ 2 / z.2 ^ 3) ≤ ∫ z in B.toSet, φ z ^ 2 * (u z - avg_B) ^ 2 / z.2 ^ 3 :=
    setIntegral_mono_set (((((hφ.continuousOn.pow 2).mul ((hu_cd.continuousOn.sub continuousOn_const).pow 2)).div
        (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono B.subset_bkH3).integrableOn_compact B.isCompact)
      ((ae_restrict_iff' B.measurableSet).mpr (Eventually.of_forall fun _ hz => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_pos (B.subset_bkH3 hz) 3).le))
      (Eventually.of_forall hKbox)
  have hgs := bkH3_ground_energy_quotient_eigen 1 δ hD₀ hφ hφInv hφPos hφEigen hf hfInv hfL2₀ hfEn₀
  have hH_eq (S : Set BKH3Coordinates) (hSsub : S ⊆ bkH3) : EqOn (fun z => φ z ^ 2 * bkH3EnergyDensity u z) (fun z => φ z ^ 2 * bkH3GradSq u z / z.2 ^ 3) S :=
    fun z hz => by dsimp only; rw [bkH3EnergyDensity_eq_gradSq u (hSsub hz), mul_div_assoc]
  have hHc : ContinuousOn (fun z => φ z ^ 2 * bkH3GradSq u z) bkH3 :=
    (hφ.continuousOn.pow 2).mul ((continuous_snd.pow 2).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hu_cd).continuousOn).pow 2))
  have hov := hMov hHc
    (fun _ _ => mul_nonneg (sq_nonneg _) (bkH3GradSq_nonneg u _))
    (fun g z hz => by
      rw [hφInv g z hz]; congr 1
      rw [← bkH3GradSq_comp_act g.val hz ((hu_cd.differentiableOn (by simp) _ (bkH3Act_mem g.val hz)).differentiableAt (bkH3_open.mem_nhds (bkH3Act_mem g.val hz)))]
      have hev : (fun w => u (bkH3Act g.val w)) =ᶠ[𝓝 z] u := Filter.eventually_of_mem (bkH3_open.mem_nhds hz) fun w hw => by dsimp [u]; rw [hfInv g w hw, hφInv g w hw]
      unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq])
    (hgs.1.congr_fun (hH_eq D₀ hD₀.2.1) hD₀.1)
  rw [← setIntegral_congr_fun B.measurableSet (hH_eq B.toSet B.subset_bkH3), ← setIntegral_congr_fun hD₀.1 (hH_eq D₀ hD₀.2.1)] at hov
  calc _ ≤ ∫ z in B.toSet, φ z ^ 2 * (u z - avg_B) ^ 2 / z.2 ^ 3 := hvar_K.trans hvar_B
    _ ≤ c_B * ∫ z in B.toSet, φ z ^ 2 * bkH3EnergyDensity u z := hpoinc_B u (hu_cd.of_le (by simp))
    _ ≤ c_B * ((M_ov : ℝ) * ∫ z in D₀, φ z ^ 2 * bkH3EnergyDensity u z) := mul_le_mul_of_nonneg_left hov hcB_pos.le
    _ ≤ c_B * ((M_ov : ℝ) * ((∫ z in D₀, bkH3EnergyDensity f z) - δ * (2 - δ) * bkH3ScalarProduct D₀ f f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgs.2 (Nat.cast_nonneg _)) hcB_pos.le
    _ = _ := by ring

/-- **Level-1 base spectral gap** for `bkAppendixH3Subgroup 1`. -/
theorem bkH3_level_one_base_gap
    (δ : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφNorm : bkH3ScalarProduct D₁ φ φ = 1) (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
      bkH3Invariant (bkAppendixH3Subgroup 1) f →
      IntegrableOn (fun z => f z * f z / z.2 ^ 3) D₁ → IntegrableOn (bkH3EnergyDensity f) D₁ →
      bkH3ScalarProduct D₁ f φ = 0 →
      (δ * (2 - δ) + η₁) * bkH3ScalarProduct D₁ f f ≤ ∫ z in D₁, bkH3EnergyDensity f z := by
  have hφInt₁ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁ := by
    by_contra hni; unfold bkH3ScalarProduct at hφNorm; rw [integral_undef hni] at hφNorm; norm_num at hφNorm
  let D₀ := h3BaseDomain 1; have hD₀ := h3BaseDomain_fundamental 1
  obtain ⟨hφIff, hφEq⟩ := bkH3_level_one_integral_eq hD₁ hD₀ (H := fun z => φ z * φ z)
    (hφ.continuousOn.mul hφ.continuousOn) (fun _ _ => mul_self_nonneg _) (fun γ z hz => by dsimp only; rw [hφInv γ z hz])
  have hφInt₀ := hφIff.mp hφInt₁; have hφNorm₀ : bkH3ScalarProduct D₀ φ φ = 1 := hφEq.symm.trans hφNorm
  have hgap_end : δ * (2 - δ) < 1 := by nlinarith only [hδ, hδ₂]
  obtain ⟨C_ims, hCpos, hIms⟩ := bkH3_level_q_ims_end_bound δ hφ hφInv hφPos hφEigen
  obtain ⟨N₀, hN₀⟩ := bkH3_tail_mass_capture (K := fun n : ℕ => {z ∈ D₀ | h3Height z ≤ (n : ℝ) + 1}) hD₀.1 hφInt₀
    (fun n => by rw [Set.ofPred_and]; exact hD₀.1.inter (measurableSet_le (by unfold h3Height; fun_prop) measurable_const))
    (fun m n hmn z hz => ⟨hz.1, hz.2.trans (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith)⟩)
    (by ext z; simp only [mem_iUnion]; exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨Nat.ceil (h3Height z), h, by linarith [Nat.le_ceil (h3Height z)]⟩⟩)
    (by norm_num : (0 : ℝ) < 1 / 4)
  let R := max 6 (max (Real.sqrt (2 * C_ims / (1 - δ * (2 - δ))) + 1) (max ((N₀ : ℝ) + 1) (|bkShiftConst| + 1)))
  have hR6 : 6 ≤ R := le_max_left _ _; have hR_pos : 0 < R := by linarith
  have hR_shift : |bkShiftConst| + 1 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR_N : (N₀ : ℝ) + 1 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hε_small : C_ims / R ^ 2 < (3 / 4) * (1 - δ * (2 - δ)) := by
    have hRgt : Real.sqrt (2 * C_ims / (1 - δ * (2 - δ))) < R := lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    have hsq : 2 * C_ims / (1 - δ * (2 - δ)) < R ^ 2 := by
      have := pow_lt_pow_left₀ hRgt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0); rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]; linarith [(div_lt_iff₀ (by linarith : 0 < 1 - δ * (2 - δ))).mp hsq]
  let T := Real.exp (18 * R + bkShiftConst + 1)
  have hT_ge_N : (N₀ : ℝ) + 1 ≤ T := by
    linarith [Real.add_one_le_exp (18 * R + bkShiftConst + 1), neg_abs_le bkShiftConst, hR_shift, hR_N, hR6]
  have hT2 : 2 ≤ T := by linarith [Real.add_one_le_exp (18 * R + bkShiftConst + 1), neg_abs_le bkShiftConst, hR_shift, hR6]
  obtain ⟨hKqm, hKqsub, hIms_D0⟩ := hIms 1 R hR6 D₀ hD₀
  let K : Set BKH3Coordinates := {z ∈ D₀ | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T}
  have hK_eq : K = {z ∈ D₀ | h3Height z ≤ T} := by
    ext z; refine ⟨fun ⟨hzD, g, hg⟩ => ⟨hzD, le_trans ?_ hg⟩, fun ⟨hzD, hh⟩ => ⟨hzD, 1, by change h3Height (bkH3Act 1 z) ≤ T; rwa [bkH3Act_one hzD.1]⟩⟩
    rcases Prod.Lex.toLex_le_toLex.mp (hzD.2 g) with hlt | ⟨heq, _⟩; exact hlt.le; exact heq.le
  have htail : (∫ z in D₀ \ K, φ z * φ z / z.2 ^ 3) < 1 / 4 := lt_of_le_of_lt
    (setIntegral_mono_set (hφInt₀.mono_set (sdiff_subset (t := {z ∈ D₀ | h3Height z ≤ (N₀ : ℝ) + 1})))
      ((ae_restrict_iff' (hD₀.1.diff (by rw [Set.ofPred_and]; exact hD₀.1.inter (measurableSet_le (by unfold h3Height; fun_prop) measurable_const)))).mpr
        (Eventually.of_forall fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₀.2.1 hz.1) 3).le))
      (Eventually.of_forall fun z hz => ⟨hz.1, fun (h : z ∈ D₀ ∧ h3Height z ≤ (N₀ : ℝ) + 1) =>
        hz.2 (hK_eq.symm ▸ ⟨hz.1, h.2.trans hT_ge_N⟩)⟩)) hN₀
  let B : BKH3Box := bkH3HeightBox T hT2
  obtain ⟨c_B, hcB_pos, hpoinc_B⟩ := poincare_box_cover_weighted (N := 1) Nat.one_pos (fun _ => B)
    hφ.continuousOn hφPos (fun i j => by fin_cases i; fin_cases j; exact Relation.ReflTransGen.refl)
  obtain ⟨M_ov, _, hMov⟩ := bkH3_compact_integral_le_overlap B.isCompact B.subset_bkH3
  obtain ⟨hη₁_pos, hgap_D0⟩ := bkH3_gap_of_ims_and_var (c_K := c_B * (M_ov : ℝ)) hD₀.1 hD₀.2.1 hKqm hKqsub hφPos hφInt₀ hφNorm₀
    hgap_end (by positivity : 0 ≤ C_ims / R ^ 2) (mul_nonneg hcB_pos.le (Nat.cast_nonneg _)) htail hε_small
  have hWK_pos : 0 < ∫ z in K, φ z ^ 2 / z.2 ^ 3 := by
    have hWsum : (∫ z in K, φ z * φ z / z.2 ^ 3) + (∫ z in D₀ \ K, φ z * φ z / z.2 ^ 3) = 1 := by
      rw [← setIntegral_union disjoint_sdiff_self_right (hD₀.1.diff hKqm) (hφInt₀.mono_set hKqsub) (hφInt₀.mono_set sdiff_subset), union_sdiff_cancel hKqsub]; exact hφNorm₀
    rw [show (fun z : BKH3Coordinates => φ z ^ 2 / z.2 ^ 3) = fun z => φ z * φ z / z.2 ^ 3 by funext z; ring]; linarith
  refine ⟨_, hη₁_pos, fun f hf hfInv hfL2₁ hfEn₁ horth₁ => ?_⟩
  obtain ⟨hL2_iff, hL2_eq⟩ := bkH3_level_one_integral_eq hD₁ hD₀ (H := fun z => f z * f z)
    (hf.continuousOn.mul hf.continuousOn) (fun _ _ => mul_self_nonneg _) (fun γ z hz => by dsimp only; rw [hfInv γ z hz])
  obtain ⟨hEn_iff, hEn_eq⟩ := bkH3_level_one_energy_eq hD₁ hD₀ hf hfInv
  have hfφInt₁ : IntegrableOn (fun z => f z * φ z / z.2 ^ 3) D₁ :=
    ((hfL2₁.add hφInt₁).const_mul (1 / 2)).mono'
      ((((hf.continuousOn.mul hφ.continuousOn).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hD₁.2.1).aestronglyMeasurable hD₁.1)
      (by filter_upwards [ae_restrict_mem hD₁.1] with z hz
          have hy3 : 0 < z.2 ^ 3 := pow_pos (hD₁.2.1 hz) 3
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hy3]; dsimp only [Pi.add_apply]
          have := div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith only [sq_nonneg (f z + φ z)], by nlinarith only [sq_nonneg (f z - φ z)]⟩ : |f z * φ z| ≤ (1 / 2) * (f z * f z + φ z * φ z)) hy3.le
          linarith [show (1 / 2) * (f z * f z + φ z * φ z) / z.2 ^ 3 = (1 / 2) * (f z * f z / z.2 ^ 3 + φ z * φ z / z.2 ^ 3) by ring])
  obtain ⟨hfφInt₀, horth_eq⟩ := bkH3_level_one_scalarProduct_eq hD₁ hD₀ hf.continuousOn hφ.continuousOn hfInv hφInv hfφInt₁
  rw [show bkH3ScalarProduct D₁ f f = bkH3ScalarProduct D₀ f f from hL2_eq, hEn_eq]
  exact hgap_D0 f (hL2_iff.mp hfL2₁) hfφInt₀ (horth_eq.symm.trans horth₁) (hIms_D0 f hf hfInv (hL2_iff.mp hfL2₁) (hEn_iff.mp hfEn₁))
    (bkH3_level_one_box_var_bound hT2 hcB_pos hφ hφInv hφPos hφEigen hφInt₀ hKqm hKqsub
      (fun z hz => by have hzK : z ∈ K := hz; rw [hK_eq] at hzK; exact h3Height_sublevel_subset_box hT2 ⟨hD₀.2.1 hzK.1, hzK.2⟩) hWK_pos
      (fun u hu => by have := hpoinc_B u hu; rwa [iUnion_const] at this) (fun h1 h2 h3 h4 => hMov hD₀ h1 h2 h3 h4)
      hf hfInv (hL2_iff.mp hfL2₁) (hEn_iff.mp hfEn₁) hfφInt₀)

/-- **Cover-uniform compact-core concentration**: constants `T₀ ≥ 2`, `η₀ > 0`, `θ₀ = 1/2`
independent of `q ≥ 1`. -/
theorem bkH3_level_q_core_concentration
    (δ : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ) (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z) :
    ∃ (T₀ η₀ θ₀ : ℝ), 2 ≤ T₀ ∧ 0 < η₀ ∧ 0 < θ₀ ∧
      let K_core : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ h3Height z ≤ T₀}
      IsCompact K_core ∧ K_core.Nonempty ∧ K_core ⊆ bkH3 ∧
      ∀ (q : ℕ) [NeZero q] (D_q : Set BKH3Coordinates),
        bkH3FundamentalDomain (bkAppendixH3Subgroup q) D_q →
        let K_q : Set BKH3Coordinates :=
          {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, bkH3Act g.val z ∈ K_core}
        MeasurableSet K_q ∧ K_q ⊆ D_q ∧
        ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
          bkH3Invariant (bkAppendixH3Subgroup q) f →
          IntegrableOn (fun z => f z * f z / z.2 ^ 3) D_q → IntegrableOn (bkH3EnergyDensity f) D_q →
          ((∫ z in D_q, bkH3EnergyDensity f z) ≤ (δ * (2 - δ) + η₀) * bkH3ScalarProduct D_q f f) →
          θ₀ * bkH3ScalarProduct D_q f f ≤ ∫ z in K_q, f z * f z / z.2 ^ 3 := by
  have hgap : 0 < 1 - δ * (2 - δ) := by nlinarith only [hδ, hδ₂]
  obtain ⟨C_ims, hCpos, hIms⟩ := bkH3_level_q_ims_end_bound δ hφ hφInv hφPos hφEigen
  let R := max 6 (max (Real.sqrt (4 * C_ims / (1 - δ * (2 - δ))) + 1) (|bkShiftConst| + 1))
  have hR6 : 6 ≤ R := le_max_left _ _; have hRpos : 0 < R := by linarith
  have hR_shift : |bkShiftConst| + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hC_le : C_ims / R ^ 2 ≤ (1 - δ * (2 - δ)) / 4 := by
    have hRgt : Real.sqrt (4 * C_ims / (1 - δ * (2 - δ))) < R := lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans (le_max_right _ _))
    have hsq : 4 * C_ims / (1 - δ * (2 - δ)) < R ^ 2 := by
      have := pow_lt_pow_left₀ hRgt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0); rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos hRpos) (by norm_num : (0 : ℝ) < 4)]; linarith [(div_lt_iff₀ hgap).mp hsq]
  let T₀ := Real.exp (18 * R + bkShiftConst + 1)
  have hT2 : 2 ≤ T₀ := by linarith [Real.add_one_le_exp (18 * R + bkShiftConst + 1), neg_abs_le bkShiftConst, hR_shift, hR6]
  let η₀ := (1 - δ * (2 - δ)) / 4
  refine ⟨T₀, η₀, 1 / 2, hT2, by positivity, by norm_num, h3Height_sublevel_compact T₀,
    ⟨(0, 1), show (0 : ℝ) < 1 by norm_num, by unfold h3Height; norm_num; linarith⟩,
    fun _ h => h.1, fun q _ D_q hDq => ?_⟩
  obtain ⟨hKqm, hKqsub, hIms_q⟩ := hIms q R hR6 D_q hDq
  have hKeq : {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, bkH3Act g.val z ∈ {z | z ∈ bkH3 ∧ h3Height z ≤ T₀}} =
      {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T₀} := by
    ext z; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hD, g, _, hg⟩ => ⟨hD, g, hg⟩, fun ⟨hD, g, hg⟩ => ⟨hD, g, bkH3Act_mem g.val (hDq.2.1 hD), hg⟩⟩
  rw [hKeq]; refine ⟨hKqm, hKqsub, fun f hf hfInv hfL2 hfEn hray => ?_⟩
  let K_q := {z ∈ D_q | ∃ g : bkAppendixH3Subgroup 1, h3Height (bkH3Act g.val z) ≤ T₀}
  have hMnn : 0 ≤ bkH3ScalarProduct D_q f f := setIntegral_nonneg hDq.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hDq.2.1 hz) 3).le
  have hMsum : (∫ z in K_q, f z * f z / z.2 ^ 3) + (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) = bkH3ScalarProduct D_q f f := by
    unfold bkH3ScalarProduct
    rw [← setIntegral_union disjoint_sdiff_self_right (hDq.1.diff hKqm) (hfL2.mono_set hKqsub) (hfL2.mono_set sdiff_subset), union_sdiff_cancel hKqsub]
  have h1 := hIms_q f hf hfInv hfL2 hfEn
  have h2 : (C_ims / R ^ 2) * bkH3ScalarProduct D_q f f ≤ ((1 - δ * (2 - δ)) / 4) * bkH3ScalarProduct D_q f f := mul_le_mul_of_nonneg_right hC_le hMnn
  have h3 : (1 - δ * (2 - δ)) * (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤ ((1 - δ * (2 - δ)) / 2) * bkH3ScalarProduct D_q f f := by
    dsimp [η₀] at hray; linarith
  have htail : (∫ z in D_q \ K_q, f z * f z / z.2 ^ 3) ≤ (1 / 2) * bkH3ScalarProduct D_q f f := by nlinarith only [h3, hgap]
  linarith

end Kontorovich.ApollonianLocalGlobal
