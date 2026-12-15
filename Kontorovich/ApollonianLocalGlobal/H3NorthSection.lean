module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Set MeasureTheory

private theorem h3_north_section_majorant (B t : ℝ) :
    (B / max 1 (|t| / 4)) ^ 2 ≤ (17 * B ^ 2) * (1 + t ^ 2)⁻¹ := by
  let m := max (1 : ℝ) (|t| / 4)
  have hm : 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have ht : |t| / 4 ≤ m := le_max_right _ _
  have ht_nonneg : 0 ≤ |t| / 4 := by positivity
  have hm_sq : 1 ≤ m ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ m + 1)]
  have ht_sq : t ^ 2 ≤ 16 * m ^ 2 := by
    nlinarith [sq_abs t, mul_nonneg (sub_nonneg.mpr ht)
      (add_nonneg hm_pos.le ht_nonneg)]
  have hbound : 1 + t ^ 2 ≤ 17 * m ^ 2 := by linarith
  change (B / m) ^ 2 ≤ (17 * B ^ 2) * (1 + t ^ 2)⁻¹
  rw [div_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < m ^ 2) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg B)]

/-- The square of the rank-one north cusp majorant is integrable on a period strip. -/
theorem h3_north_section_integrable (B : ℝ) :
    IntegrableOn (fun x : ℂ => (B / max 1 (|x.im| / 4)) ^ 2)
      {x : ℂ | |x.re| ≤ 2} := by
  let T : Set (ℝ × ℝ) := Icc (-2) 2 ×ˢ univ
  have hT : MeasurableSet T := measurableSet_Icc.prod MeasurableSet.univ
  have hreal : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc (-2) 2) :=
    continuous_const.integrableOn_Icc
  have hprod : IntegrableOn (fun p : ℝ × ℝ => (1 + p.2 ^ 2)⁻¹) T := by
    rw [IntegrableOn, show T = Icc (-2) 2 ×ˢ univ from rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict, Measure.restrict_univ]
    simpa only [one_mul] using Integrable.mul_prod hreal integrable_inv_one_add_sq
  have hpre : Complex.measurableEquivRealProd ⁻¹' T = {x : ℂ | |x.re| ≤ 2} := by
    ext x
    simp [T, abs_le]
  have hp := Complex.volume_preserving_equiv_real_prod
  have hmap : Measure.map Complex.measurableEquivRealProd
        ((volume : Measure ℂ).restrict {x : ℂ | |x.re| ≤ 2}) =
        (volume : Measure (ℝ × ℝ)).restrict T := by
    rw [← hp.map_eq, Measure.restrict_map hp.measurable hT, hpre]
  have him : IntegrableOn (fun x : ℂ => (1 + x.im ^ 2)⁻¹)
      {x : ℂ | |x.re| ≤ 2} := by
    have h := hprod
    rw [IntegrableOn, ← hmap] at h
    exact h.comp_measurable hp.measurable
  have hm : Measurable (fun x : ℂ => (B / max 1 (|x.im| / 4)) ^ 2) := by
    fun_prop
  exact (him.const_mul (17 * B ^ 2)).mono' hm.aestronglyMeasurable <|
    ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h3_north_section_majorant B x.im

end Kontorovich.ApollonianLocalGlobal
