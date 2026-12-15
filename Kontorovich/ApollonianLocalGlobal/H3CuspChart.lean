module
public import Kontorovich.ApollonianLocalGlobal.H3CuspPoint
public import Kontorovich.ApollonianLocalGlobal.H3ChartVolume
import Kontorovich.ApollonianLocalGlobal.H3Sullivan
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Ring

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_cusp_point_injective (r : ℝ) : Function.Injective (h3CuspPoint r) := by
  rintro ⟨x,t⟩ ⟨y,u⟩ h
  have he : Real.exp t = Real.exp u := congrArg Prod.snd h
  obtain rfl := Real.exp_injective he
  have hh := congrArg Prod.fst h
  simp only [h3CuspPoint] at hh
  have hr := congrArg Complex.re hh
  have hi := congrArg Complex.im hh
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add] at hr hi
  exact Prod.ext (Complex.ext hr (mul_left_cancel₀ (Real.exp_pos _).ne' hi)) rfl

theorem h3_cusp_density (r : ℝ) (z : BKH3Coordinates) :
    Real.exp (-r * z.2) = |(fderiv ℝ (h3CuspPoint r) z).det| *
      (1 / (h3CuspPoint r z).2 ^ 3) := by
  rw [h3_cusp_det]
  change _ = _ * (1 / (Real.exp z.2)^3)
  rw [← Real.exp_add, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The vertical cusp parametrization in Sullivan §5, in coordinates with
the parabolic point at infinity. Its hyperbolic density is exactly exp(-rt). -/
def h3CuspChart (r : ℝ) (S : Set ℂ) (hs : MeasurableSet S) : H3EndChart where
  X := ℂ
  μ := volume.restrict S
  region := h3CuspPoint r '' (S ×ˢ Ioi (0 : ℝ))
  measurable := (hs.prod measurableSet_Ioi).image_of_continuousOn_injOn
    (by unfold h3CuspPoint; fun_prop) (h3_cusp_point_injective r).injOn
  inside := by
    rintro _ ⟨z,_,rfl⟩
    exact Real.exp_pos _
  point := h3CuspPoint r
  jac := fun z => (Real.exp (-r * z.2)).toNNReal
  point_measurable := by unfold h3CuspPoint; fun_prop
  jac_measurable := by fun_prop
  volume_eq := by
    apply h3_chart_volume hs (by unfold h3CuspPoint; fun_prop) (h3_cusp_point_injective r).injOn
    · intro z _
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact h3_cusp_density r z
    · intro z _
      unfold h3CuspPoint
      fun_prop

/-- Sullivan's cusp integral on an arbitrary measurable horizontal section.
Only the growth bound for the Poisson integral remains a premise. -/
theorem h3_cusp_integrable {r δ : ℝ} (hd : 1 < δ) (hr : r ≤ 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {S : Set ℂ} (hs : MeasurableSet S) (A : ℂ → ℝ)
    (ha : IntegrableOn (fun x => A x ^ 2) S)
    (hu : ∀ᵐ z ∂(volume.restrict S).prod (volume.restrict (Ioi (0 : ℝ))),
      |psPoissonIntegral δ ν (h3CuspPoint r z)| ≤ |A z.1| * Real.exp ((r - δ) * z.2)) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint r '' (S ×ˢ Ioi (0 : ℝ))) := by
  refine ps_l2_cusp_chart (h3CuspChart r S hs) hd hr ν A ha zero_le_one hu ?_
  filter_upwards with z
  change ((Real.exp (-r * z.2)).toNNReal : ℝ) ≤ 1 * Real.exp (-r * z.2)
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le, one_mul]

end Kontorovich.ApollonianLocalGlobal
