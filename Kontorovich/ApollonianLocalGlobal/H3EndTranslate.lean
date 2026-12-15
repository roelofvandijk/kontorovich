module
public import Kontorovich.ApollonianLocalGlobal.H3EndChart
public import Kontorovich.ApollonianLocalGlobal.H3Jacobian
public import Kontorovich.ApollonianLocalGlobal.H3Order
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp

/-! Move an end chart from infinity to a parabolic fixed point.
Isometries preserve the hyperbolic density, so the cross-section measure
and the entire normal Jacobian remain unchanged. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal

theorem h3_action_injOn (g : BKH3Spin) : InjOn (bkH3Act g) bkH3 := by
  intro x hx y hy he
  have e := congrArg (bkH3Act g⁻¹) he
  rwa [← bkH3Act_mul _ _ hx, ← bkH3Act_mul _ _ hy,
    inv_mul_cancel, bkH3Act_one hx, bkH3Act_one hy] at e

theorem h3_volume_translate (g : BKH3Spin) {S : Set BKH3Coordinates} (hs : MeasurableSet S)
    (hH : S ⊆ bkH3) :
    Measure.map (bkH3Act g) ((volume.restrict S).withDensity
      (fun z => ENNReal.ofReal (1 / z.2 ^ 3))) =
    (volume.restrict (bkH3Act g '' S)).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  ext B hb
  have hm := measurable_bkH3Act g
  rw [Measure.map_apply hm hb, withDensity_apply _ (hm hb), withDensity_apply _ hb,
    Measure.restrict_restrict (hm hb), Measure.restrict_restrict hb, ← image_preimage_inter]
  have hsub : bkH3Act g ⁻¹' B ∩ S ⊆ bkH3 := inter_subset_right.trans hH
  have hf : ∀ z ∈ bkH3Act g ⁻¹' B ∩ S, HasFDerivWithinAt (bkH3Act g)
      (fderiv ℝ (bkH3Act g) z) (bkH3Act g ⁻¹' B ∩ S) z :=
    fun z hz => (bkH3Act_differentiable g (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  have ht := (hm hb).inter hs
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hf ((h3_action_injOn g).mono hsub)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ht] with z hz
  have a : 0 < z.2 := hsub hz
  have b : 0 < (bkH3Act g z).2 := bkH3Act_mem _ (hsub hz)
  rw [← ENNReal.ofReal_mul (abs_nonneg _), bkH3Act_abs_det g (hsub hz)]
  congr 1
  field_simp

@[expose] def H3EndChart.translate (E : H3EndChart) (g : BKH3Spin) : H3EndChart where
  X := E.X
  μ := E.μ
  region := bkH3Act g '' E.region
  measurable := E.measurable.image_of_continuousOn_injOn
    (fun z hz => (bkH3Act_differentiable g (E.inside hz)).continuousAt.continuousWithinAt)
    ((h3_action_injOn g).mono E.inside)
  inside := by
    rintro _ ⟨z,hz,rfl⟩
    exact bkH3Act_mem _ (E.inside hz)
  point := bkH3Act g ∘ E.point
  jac := E.jac
  point_measurable := (measurable_bkH3Act g).comp E.point_measurable
  jac_measurable := E.jac_measurable
  volume_eq := by
    rw [← Measure.map_map (measurable_bkH3Act g) E.point_measurable, E.volume_eq,
      h3_volume_translate g E.measurable E.inside]

end Kontorovich.ApollonianLocalGlobal
