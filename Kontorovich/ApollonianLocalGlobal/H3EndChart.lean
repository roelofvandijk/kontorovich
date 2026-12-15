module
public import Kontorovich.ApollonianLocalGlobal.PSIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith

/-! Sullivan §5. An end chart pushes the cross-section measure times its
normal Jacobian to hyperbolic volume. This formula permits overlap between
different charts but counts each chart's image with multiplicity one. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped ENNReal

structure H3EndChart where
  X : Type
  [space : MeasurableSpace X]
  μ : Measure X
  [sigma : SigmaFinite μ]
  region : Set BKH3Coordinates
  measurable : MeasurableSet region
  inside : region ⊆ bkH3
  point : X × ℝ → BKH3Coordinates
  jac : X × ℝ → NNReal
  point_measurable : Measurable point
  jac_measurable : Measurable jac
  volume_eq : Measure.map point
      ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity fun z => jac z) =
    (volume.restrict region).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))

attribute [instance] H3EndChart.space H3EndChart.sigma

theorem ps_poisson_measurable (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν] :
    Measurable (psPoissonIntegral δ ν) := by
  have hc : Continuous (fun p : BKH3Coordinates × BisectorSphere => psQ p.1 p.2.val) := by
    unfold psQ
    fun_prop
  have hm : Measurable (fun p : BKH3Coordinates × BisectorSphere => psKernel δ p.1 p.2.val) :=
    (measurable_const.mul ((measurable_snd.comp measurable_fst).log.sub hc.measurable.log)).exp
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

end Kontorovich.ApollonianLocalGlobal
