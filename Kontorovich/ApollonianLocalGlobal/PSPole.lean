module
public import Kontorovich.ApollonianLocalGlobal.SpinSeedPole
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Sullivan §5. Removing the pole when passing to the boundary plane
requires only the upper cap bound already used in the shell estimate. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Filter
open scoped Topology

theorem ps_singleton_null_of_cap {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    {C κ : ℝ} (hk : 0 < κ)
    (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) (x : BisectorSphere) :
    ν {x} = 0 := by
  have hc : Continuous (fun r : ℝ => C * r ^ κ) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hk.le))
  have h : (ν {x}).toReal ≤ C * (0 : ℝ)^κ := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 4 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr h4
    refine le_trans (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono ?_)) (hcap x r hr h4.le)
    exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)
  have he : (ν {x}).toReal = 0 := le_antisymm (by simpa [Real.zero_rpow hk.ne'] using h)
    ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top ν _)

theorem ps_ae_finite_boundary {ν : Measure BisectorSphere} (h : ν {spinNorth} = 0) :
    ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1 := by
  have ha : ∀ᵐ v ∂ν, v ∉ ({spinNorth} : Set BisectorSphere) := ae_iff.mpr (by simpa using h)
  filter_upwards [ha] with v hv
  have hn : ‖v.val‖ = 1 := by
    have H : dist v.val 0 = 1 := v.property
    rwa [dist_zero_right] at H
  have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
  rw [hn, Fin.sum_univ_three] at hs
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hs
  by_contra! h2
  have he : v.val 2 = 1 := by nlinarith [sq_nonneg (v.val 0), sq_nonneg (v.val 1)]
  have hx : v.val 0 = 0 := by nlinarith [sq_nonneg (v.val 1)]
  have hy : v.val 1 = 0 := by nlinarith
  apply hv
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  ext i
  fin_cases i
  · exact hx
  · exact hy
  · exact he

end Kontorovich.ApollonianLocalGlobal
