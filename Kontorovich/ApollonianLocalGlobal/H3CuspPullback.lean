module

public import Kontorovich.ApollonianLocalGlobal.H3Jacobian
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp

/-! Weighted square integrability under the upper half-space action. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

theorem bkH3Act_continuousOn (g : BKH3Spin) : ContinuousOn (bkH3Act g) bkH3 := by
  intro z hz
  exact (bkH3Act_differentiable g hz).continuousAt.continuousWithinAt

/-- A function bounded by a scalar multiple of a pullback inherits square
integrability against hyperbolic volume on the original set. -/
theorem bkH3_integrableOn_sq_div_height_pullback (g : BKH3Spin)
    {S : Set BKH3Coordinates} (hS : MeasurableSet S) (hSH : S ⊆ bkH3)
    {f h : BKH3Coordinates → ℝ} (hf : ContinuousOn f bkH3) {B : ℝ}
    (hbound : ∀ z ∈ S, |f z| ≤ B * |h (bkH3Act g z)|)
    (hh_int : IntegrableOn (fun z => h z * h z / z.2 ^ 3) (bkH3Act g '' S)) :
    IntegrableOn (fun z => f z * f z / z.2 ^ 3) S := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have inv_act (z : BKH3Coordinates) (hz : z ∈ bkH3) :
      bkH3Act g⁻¹ (bkH3Act g z) = z := by
    rw [← bkH3Act_mul _ _ hz, inv_mul_cancel, bkH3Act_one hz]
  have hinj : Set.InjOn (bkH3Act g) S := by
    intro x hx y hy he
    simpa only [inv_act x (hSH hx), inv_act y (hSH hy)] using congrArg (bkH3Act g⁻¹) he
  have hderiv (z : BKH3Coordinates) (hz : z ∈ S) :
      HasFDerivWithinAt (bkH3Act g) (fderiv ℝ (bkH3Act g) z) S z :=
    (bkH3Act_differentiable g (hSH hz)).hasFDerivAt.hasFDerivWithinAt
  have hchange := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure BKH3Coordinates) hS hderiv hinj (fun z => h z * h z / z.2 ^ 3)).mp hh_int
  have hpull : IntegrableOn (fun z => h (bkH3Act g z) * h (bkH3Act g z) / z.2 ^ 3) S := by
    refine hchange.congr_fun ?_ hS
    intro z hz
    have ht : 0 < z.2 := hSH hz
    have ht' : 0 < (bkH3Act g z).2 := bkH3Act_mem g (hSH hz)
    simp only [bkH3Act_abs_det g (hSH hz), smul_eq_mul, div_pow]
    field_simp [ht.ne', ht'.ne']
  have hcont : ContinuousOn (fun z => f z * f z / z.2 ^ 3) bkH3 :=
    (hf.mul hf).div (continuous_snd.continuousOn.pow 3)
      (fun z hz => pow_ne_zero _ (show 0 < z.2 from hz).ne')
  refine (hpull.const_mul (B ^ 2)).mono_nonneg ((hcont.mono hSH).aestronglyMeasurable hS) ?_ ?_
  · filter_upwards [ae_restrict_mem hS] with z hz
    have ht : 0 < z.2 := hSH hz
    exact div_nonneg (mul_self_nonneg _) (pow_nonneg ht.le _)
  · filter_upwards [ae_restrict_mem hS] with z hz
    have ht : 0 < z.2 := hSH hz
    have hsq := pow_le_pow_left₀ (abs_nonneg (f z)) (hbound z hz) 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
    simpa only [pow_two] using hsq

end Kontorovich.ApollonianLocalGlobal
