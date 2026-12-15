module

public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Ring

/-! Sullivan (1984), §5. Integrability on a compact piece and in a cusp or
exterior normal chart. Chart Jacobians are relative to hyperbolic volume. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set
open scoped ENNReal

theorem ps_l2_compact {f : BKH3Coordinates → ℝ} (hf : ContinuousOn f bkH3)
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hH : K ⊆ bkH3) :
    IntegrableOn (fun z => f z * f z / z.2 ^ 3) K := by
  have hs : ContinuousOn (fun z : BKH3Coordinates => z.2 ^ 3) K :=
    (continuous_snd.pow 3).continuousOn
  exact (((hf.mono hH).mul (hf.mono hH)).div hs
    (fun z hz => (pow_pos (hH hz) 3).ne')).integrableOn_compact hK

/-- Sullivan's exponential integration. For a cusp of rank `r`, the
growth and volume exponents are `r - δ` and `-r`. In the exterior
normal chart they are `-δ` and `2`, with the boundary's squared amplitude
integrable. -/
theorem ps_l2_sullivan_chart {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {D : Set BKH3Coordinates} (hD : MeasurableSet D) (hH : D ⊆ bkH3)
    {f : BKH3Coordinates → ℝ} (hf : Measurable f)
    {c : α × ℝ → BKH3Coordinates} (hc : Measurable c)
    {J : α × ℝ → NNReal} (hJ : Measurable J)
    (hmap : Measure.map c ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun z => J z) =
      (volume.restrict D).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)))
    {A : α → ℝ} (hA : Integrable (fun x => A x ^ 2) μ)
    {a b C : ℝ} (hC : 0 ≤ C) (hab : 2 * a + b < 0)
    (hu : ∀ᵐ z ∂μ.prod (volume.restrict (Ioi (0 : ℝ))),
      |f (c z)| ≤ |A z.1| * Real.exp (a * z.2))
    (hjac : ∀ᵐ z ∂μ.prod (volume.restrict (Ioi (0 : ℝ))),
      (J z : ℝ) ≤ C * Real.exp (b * z.2)) :
    IntegrableOn (fun z => f z * f z / z.2 ^ 3) D := by
  let ρ := μ.prod (volume.restrict (Ioi (0 : ℝ)))
  have hR : Integrable (fun t : ℝ => Real.exp ((2 * a + b) * t)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_mul_Ioi hab 0
  have hprod : Integrable (fun z : α × ℝ => C * (A z.1 ^ 2 * Real.exp ((2 * a + b) * z.2))) ρ := by
    simpa only [smul_eq_mul] using (hA.smul_prod hR).const_mul C
  have hweighted : Integrable (fun z : α × ℝ => (J z : ℝ) * (f (c z) * f (c z))) ρ := by
    refine hprod.mono' ?_ ?_
    · exact ((NNReal.continuous_coe.measurable.comp hJ).mul ((hf.comp hc).mul
        (hf.comp hc))).aestronglyMeasurable
    · filter_upwards [hu, hjac] with z h₁ h₂
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (mul_self_nonneg _))]
      calc
        _ = (J z : ℝ) * |f (c z)| ^ 2 := by rw [sq_abs, pow_two]
        _ ≤ (C * Real.exp (b * z.2)) * (|A z.1| * Real.exp (a * z.2)) ^ 2 :=
          mul_le_mul h₂ (pow_le_pow_left₀ (abs_nonneg _) h₁ 2) (sq_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_pow, sq_abs, pow_two,
            show (2 * a + b) * z.2 = b * z.2 + (a * z.2 + a * z.2) by ring,
            Real.exp_add, Real.exp_add]
          ring
  have hsource : Integrable (fun z => f (c z) * f (c z)) (ρ.withDensity fun z => J z) :=
    (integrable_withDensity_iff_integrable_smul hJ).2
      (by simpa only [NNReal.smul_def, smul_eq_mul] using hweighted)
  have htarget : Integrable (fun z => f z * f z)
      ((volume.restrict D).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))) := by
    rw [← hmap]
    exact (integrable_map_measure (hf.mul hf).aestronglyMeasurable hc.aemeasurable).2 hsource
  have hρ : Measurable (fun z : BKH3Coordinates => ENNReal.ofReal (1 / z.2 ^ 3)) := by fun_prop
  have hw := (integrable_withDensity_iff_integrable_smul' hρ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).1 htarget
  apply hw.congr
  filter_upwards [ae_restrict_mem hD] with z hz
  have hp : (0 : ℝ) < z.2 := hH hz
  change (ENNReal.ofReal (1 / z.2 ^ 3)).toReal * (f z * f z) = f z * f z / z.2 ^ 3
  rw [ENNReal.toReal_ofReal (show 0 ≤ 1 / z.2 ^ 3 by positivity)]
  ring

end Kontorovich.ApollonianLocalGlobal
