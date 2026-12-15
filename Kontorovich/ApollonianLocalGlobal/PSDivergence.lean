module
public import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! BK (4.3). If the orbital series converged at the exponent, its identity
term would retain positive mass in every cap about its angular coordinate.
The positive cap exponent rules this out for the same limiting measure. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Filter MeasureTheory
open scoped Topology ContDiff

theorem ps_divergence_of_cap (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    {δ C κ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan Γ A δ ν) (hk : 0 < κ)
    (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val)) := by
  intro hs
  let w (s : ℝ) (g : Γ) := Real.exp (-s * A.radial g.val)
  let W (s : ℝ) := ∑' g : Γ, w s g
  let x := A.left (1 : Γ).val
  have pos (s : ℝ) (g : Γ) : 0 < w s g := Real.exp_pos _
  have total (s : ℝ) (h : Summable (w s)) : 0 < W s :=
    (pos s 1).trans_le (h.le_tsum 1 fun i _ => (pos s i).le)
  have hc : Continuous (fun r : ℝ => C * r ^ κ * W δ) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hk.le))).mul continuous_const
  have hz : C * (0 : ℝ) ^ κ * W δ < w δ 1 := by
    simpa [Real.zero_rpow hk.ne'] using pos δ 1
  obtain ⟨r,hr,hr4,hrw⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioi (0:ℝ) from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (show (0:ℝ) < 4 by norm_num)).filter_mono nhdsWithin_le_nhds |>.and
      (hc.continuousWithinAt.tendsto.eventually (eventually_lt_nhds hz))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Set.Ioi (0:ℝ) ∧ r < 4 ∧ C * r ^ κ * W δ < w δ 1).exists
  change 0 < r at hr
  let f : C(BisectorSphere, ℝ) := ⟨fun y => max 0 (1 - dist y x / r), by fun_prop⟩
  have hf (y) : 0 ≤ f y := le_max_left _ _
  have hf1 (y) : f y ≤ 1 := max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg hr.le))
  have hI : (∫ y, f y ∂ν) ≤ C * r ^ κ := by
    have hm : MeasurableSet (bisectorCap x r) := Metric.isOpen_ball.measurableSet
    refine le_trans ?_ (hcap x r hr hr4.le)
    change _ ≤ ν.real (bisectorCap x r)
    rw [← integral_indicator_one hm]
    apply integral_mono ((integrable_const (1:ℝ)).mono' f.continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hf y)]; exact hf1 y))
      ((integrable_const (1:ℝ)).indicator hm)
    intro y
    by_cases hy : y ∈ bisectorCap x r
    · rw [Set.indicator_of_mem hy]; exact hf1 y
    rw [Set.indicator_of_notMem hy]
    exact max_le le_rfl (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by
      rw [one_mul]; exact le_of_not_gt hy)))
  have ht : Tendsto (fun s => w s 1) (𝓝[>] δ) (𝓝 (w δ 1)) :=
    (show Continuous (fun s => w s 1) by unfold w; fun_prop).continuousWithinAt.tendsto
  refine (not_le_of_gt hrw) (le_trans ?_ (mul_le_mul_of_nonneg_right hI (total δ hs).le))
  apply le_of_tendsto_of_tendsto ht ((hμ f).mul_const (W δ))
  filter_upwards [self_mem_nhdsWithin] with s hsd
  change δ < s at hsd
  have hw : Summable (w s) := boundary_series_summable Γ A (hd ▸ hp) (hd ▸ hsd)
  have hw' : W s ≤ W δ := hw.tsum_le_tsum (fun i => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hsd.le) (A.radial_nonneg _))) hs
  let b := fun i : Γ => w s i * f (A.left i.val)
  have hb (i) : 0 ≤ b i := mul_nonneg (pos s i).le (hf _)
  have hsum : Summable b := Summable.of_nonneg_of_le hb
    (fun i => mul_le_of_le_one_right (pos s i).le (hf1 _)) hw
  change w s 1 ≤ (∑' i, b i) / W s * W δ
  calc
    w s 1 = b 1 := by simp [b, f, x]
    _ ≤ ∑' i, b i := hsum.le_tsum 1 fun i _ => hb i
    _ = (∑' i, b i) / W s * W s := (div_mul_cancel₀ _ (total s hw).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hw' (div_nonneg (tsum_nonneg hb) (total s hw).le)

end Kontorovich.ApollonianLocalGlobal
