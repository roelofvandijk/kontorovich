module
public import Kontorovich.ApollonianLocalGlobal.H3CuspChart
public import Kontorovich.ApollonianLocalGlobal.PSPole
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal

/-- Sullivan §5. Uniform growth in height suffices on any finite horizontal
cross section. In rank one the transverse width expands with height. -/
theorem h3_cusp_of_height_growth {δ r : ℝ} (hd : 1 < δ) (hr : r ≤ 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {S : Set ℂ} (hs : MeasurableSet S) (hS : volume S ≠ ∞)
    {B : ℝ} (hg : ∀ z : BKH3Coordinates, 1 ≤ z.2 →
      psPoissonIntegral δ ν z ≤ B * z.2 ^ (r - δ)) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint r '' (S ×ˢ Ioi (0 : ℝ))) := by
  refine h3_cusp_integrable hd hr ν hs (fun _ => B) (integrableOn_const hS) ?_
  have ht : ∀ᵐ z ∂(volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ht] with z hz
  have he : 1 ≤ (h3CuspPoint r z).2 := Real.one_le_exp_iff.mpr hz.le
  have hp := ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _)
    (show h3CuspPoint r z ∈ bkH3 from Real.exp_pos _)
  rw [abs_of_pos hp]
  refine (hg _ he).trans ?_
  change B * Real.exp z.2 ^ (r - δ) ≤ _
  rw [← Real.exp_mul, mul_comm z.2]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le

end Kontorovich.ApollonianLocalGlobal
