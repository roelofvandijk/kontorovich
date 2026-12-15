module
public import Kontorovich.ApollonianLocalGlobal.H3CoverIntegral
import Kontorovich.ApollonianLocalGlobal.H3Proper
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal

/-- Sullivan §5. The Jacobian of each change of representative cancels
the hyperbolic density. The covering regions may overlap. -/
theorem h3_integrable_of_cover {Γ : Subgroup BKH3Spin} [Countable Γ]
    {D R : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    (hR : MeasurableSet R) (hcover : ∀ z ∈ bkH3, ∃ g : Γ, bkH3Act g.val z ∈ R)
    {f : BKH3Coordinates → ℝ} (hf : ContinuousOn f bkH3) (hi : bkH3Invariant Γ f)
    (hfd : ∀ (g : BKH3Spin) {z : BKH3Coordinates}, z ∈ bkH3 → DifferentiableAt ℝ (bkH3Act g) z)
    (hdet : ∀ (g : BKH3Spin) {z : BKH3Coordinates}, z ∈ bkH3 →
      |(fderiv ℝ (bkH3Act g) z).det| = ((bkH3Act g z).2 / z.2)^3)
    (hL : IntegrableOn (fun z => f z * f z / z.2 ^ 3) R) :
    IntegrableOn (fun z => f z * f z / z.2 ^ 3) D := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let F (z : BKH3Coordinates) := f z * f z / z.2 ^ 3
  have hc : ContinuousOn F D :=
    ((hf.mono hD.2.1).mul (hf.mono hD.2.1)).div (continuous_snd.pow 3).continuousOn
      fun z hz => (pow_pos (hD.2.1 hz) 3).ne'
  refine ⟨hc.aestronglyMeasurable hD.1, (hasFiniteIntegral_iff_norm F).mpr ?_⟩
  refine lt_of_le_of_lt (h3_fundamental_lintegral_le hD hR hcover
    (fun z => ENNReal.ofReal ‖F z‖) ?_) ((hasFiniteIntegral_iff_norm F).mp hL.2)
  intro g S hs hsub
  have hinj : Set.InjOn (bkH3Act g.val) S := by
    intro x hx y hy he
    have e := congrArg (bkH3Act g.val⁻¹) he
    rwa [← bkH3Act_mul _ _ (hsub hx), ← bkH3Act_mul _ _ (hsub hy),
      inv_mul_cancel, bkH3Act_one (hsub hx), bkH3Act_one (hsub hy)] at e
  have hd : ∀ z ∈ S, HasFDerivWithinAt (bkH3Act g.val)
      (fderiv ℝ (bkH3Act g.val) z) S z :=
    fun z hz => (hfd _ (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hs hd hinj, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  have h := hsub hz
  have a : 0 < z.2 := h
  have b : 0 < (bkH3Act g.val z).2 := bkH3Act_mem _ h
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hdet _ h]
  congr 1
  unfold F
  rw [hi g z h, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_self_nonneg _) (pow_pos b 3).le),
    abs_of_nonneg (div_nonneg (mul_self_nonneg _) (pow_pos a 3).le)]
  field_simp

end Kontorovich.ApollonianLocalGlobal
