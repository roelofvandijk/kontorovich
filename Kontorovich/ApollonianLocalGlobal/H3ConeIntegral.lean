module

public import Kontorovich.ApollonianLocalGlobal.H3Vertical
public import Kontorovich.ApollonianLocalGlobal.H3Proper
public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Set MeasureTheory

private theorem h3_cone_poisson_bound {δ : ℝ} (hd : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {z : BKH3Coordinates} (hz : z ∈ bkH3) {c : ℝ} (hc : 0 < c)
    (hsep : ∀ᵐ v : BisectorSphere ∂ν, c * h3Height z ≤ orbitalPair z (spinLine v)) :
    psPoissonIntegral δ ν z ≤ (c⁻¹) ^ δ * z.2 ^ δ := by
  have hy : 0 < z.2 := hz
  have hcy : 0 < c / z.2 := div_pos hc hy
  have hheight : c / z.2 ≤ c * h3Height z := by
    simp only [h3Height, mul_add, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_left (by positivity)
  have hkernel : (fun v : BisectorSphere => psKernel δ z v.val) ≤ᵐ[ν]
      fun _ => (c / z.2) ^ (-δ) := by
    filter_upwards [hsep] with v hv
    have hv' := hheight.trans hv
    rw [← orbitalPair_ratio z hz v δ, abs_of_pos (hcy.trans_le hv')]
    exact Real.rpow_le_rpow_of_nonpos hcy hv' (neg_nonpos.mpr hd)
  have hnonneg : 0 ≤ᵐ[ν] fun v : BisectorSphere => psKernel δ z v.val :=
    ae_of_all _ fun v => by
      change 0 ≤ psKernel δ z v.val
      rw [ps_kernel_rpow δ v hz]
      exact Real.rpow_nonneg (div_nonneg hy.le (ps_q_pos v hz).le) _
  calc
    psPoissonIntegral δ ν z ≤ ∫ _ : BisectorSphere, (c / z.2) ^ (-δ) ∂ν :=
      integral_mono_of_nonneg hnonneg (integrable_const _) hkernel
    _ = (c / z.2) ^ (-δ) := by simp [integral_const, Measure.real]
    _ = (c⁻¹) ^ δ * z.2 ^ δ := by
      rw [Real.rpow_neg hcy.le, ← Real.inv_rpow hcy.le, inv_div, div_eq_mul_inv,
        mul_comm z.2 c⁻¹, Real.mul_rpow (by positivity) hy.le]

/-- Uniform separation from the Patterson–Sullivan boundary measure gives the
vertical decay needed for square integrability in the bounded chamber box. -/
theorem h3_cone_box_l2 {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] {S : Set BKH3Coordinates} (hm : MeasurableSet S)
    (hs : ∀ z ∈ S, |z.1.re| ≤ 2 ∧ |z.1.im| ≤ 3 ∧ z.2 ∈ Ioc (0 : ℝ) 1)
    {c : ℝ} (hc : 0 < c)
    (hsep : ∀ z ∈ S, ∀ᵐ v : BisectorSphere ∂ν,
      c * h3Height z ≤ orbitalPair z (spinLine v)) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) S := by
  have hA : IntegrableOn (fun _ : ℂ => ((c⁻¹) ^ δ) ^ 2) (Metric.closedBall 0 5) :=
    integrableOn_const (isCompact_closedBall (0 : ℂ) 5).measure_lt_top.ne
  refine h3_vertical_l2 hd ν hA hm ?_ ?_
  · intro z hz
    obtain ⟨hr, hi, hy⟩ := hs z hz
    refine ⟨?_, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  · intro z hz
    exact h3_cone_poisson_bound (zero_lt_one.trans hd).le ν (hs z hz).2.2.1 hc (hsep z hz)

end Kontorovich.ApollonianLocalGlobal
