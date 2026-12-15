module
public import Kontorovich.ApollonianLocalGlobal.H3EndChart
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod

/-! Hyperbolic volume in the normal coordinates of a cusp at infinity. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped ENNReal

theorem h3_chart_volume {S : Set ℂ} (hs : MeasurableSet S)
    {c : BKH3Coordinates → BKH3Coordinates} (hc : Measurable c)
    (hi : InjOn c (S ×ˢ Ioi (0 : ℝ)))
    (J : BKH3Coordinates → NNReal)
    (hj : ∀ z ∈ S ×ˢ Ioi (0 : ℝ), (J z : ℝ) = |(fderiv ℝ c z).det| * (1 / (c z).2 ^ 3))
    (hf : ∀ z ∈ S ×ˢ Ioi (0 : ℝ), DifferentiableAt ℝ c z) :
    Measure.map c (((volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
      fun z => J z) = (volume.restrict (c '' (S ×ˢ Ioi (0 : ℝ)))).withDensity
        (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let U := S ×ˢ Ioi (0 : ℝ)
  have hu : MeasurableSet U := hs.prod measurableSet_Ioi
  rw [Measure.prod_restrict]
  change Measure.map c ((volume.restrict U).withDensity fun z => J z) = _
  ext B hb
  rw [Measure.map_apply hc hb, withDensity_apply _ (hc hb), withDensity_apply _ hb,
    Measure.restrict_restrict (hc hb), Measure.restrict_restrict hb, ← image_preimage_inter]
  have hsub : c ⁻¹' B ∩ U ⊆ U := inter_subset_right
  have hfd : ∀ z ∈ c ⁻¹' B ∩ U, HasFDerivWithinAt c (fderiv ℝ c z) (c ⁻¹' B ∩ U) z :=
    fun z hz => (hf z (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  have hm := (hc hb).inter hu
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hfd (hi.mono hsub)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← hj z (hsub hz), ENNReal.ofReal_coe_nnreal]

end Kontorovich.ApollonianLocalGlobal
