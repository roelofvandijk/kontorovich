module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeGraph
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

/-! Continue the Laplacian identity in L² from real exponents. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped InnerProductSpace Topology

theorem selberg_graph_continuation {N : ℕ} [NeZero N]
    (U : ℂ → Lp ℂ 2 (hypMeas N))
    (hU : DifferentiableOn ℂ U {w : ℂ | 0 < w.re}) (k : ℂ)
    (hr : ∀ s : ℝ, 1 < s →
      selbergMass N (selbergMassLift N (U (s - 1) +
        ((s * (1 - (s:ℂ))) • U (s - 1) + (k * s) • U s))) = U (s - 1)) :
    ∀ w : ℂ, 1 < w.re →
      selbergMass N (selbergMassLift N (U (w - 1) +
        ((w * (1 - w)) • U (w - 1) + (k * w) • U w))) = U (w - 1) := by
  let D := {w : ℂ | 1 < w.re}
  let A := fun w : ℂ => U (w - 1)
  let B := fun w : ℂ => selbergMass N (selbergMassLift N (A w +
    ((w * (1 - w)) • A w + (k * w) • U w)))
  have hopen : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ D := convex_halfSpace_gt Complex.reLm.isLinear _
  have hu : DifferentiableOn ℂ U D := hU.mono fun w hw => (show (0:ℝ) < w.re from zero_lt_one.trans (show 1 < w.re from hw))
  have hA : DifferentiableOn ℂ A D := by
    refine hU.comp (differentiableOn_id.sub_const 1) ?_
    intro z hz
    change 1 < z.re at hz
    change 0 < (z - 1).re
    simp [hz]
  have hB : DifferentiableOn ℂ B D := by
    have hi : DifferentiableOn ℂ (fun w : ℂ => A w +
        ((w * (1 - w)) • A w + (k * w) • U w)) D := by
      have hi : DifferentiableOn ℂ (fun w : ℂ => w) D := differentiableOn_id
      exact hA.add (((hi.mul (hi.const_sub 1)).smul hA).add ((hi.const_mul k).smul hu))
    exact (selbergMass N).differentiable.comp_differentiableOn
      ((selbergMassLift N).differentiable.comp_differentiableOn hi)
  have h2 : (2:ℂ) ∈ D := by show 1 < (2:ℂ).re; norm_num
  have he : ∃ᶠ z in 𝓝[≠] (2:ℂ), B z = A z := by
    have ht : Tendsto Complex.ofReal (𝓝[>] (2:ℝ)) (𝓝[≠] (2:ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa using (Complex.continuous_ofReal.continuousWithinAt
          (s := Ioi (2:ℝ)) (x := 2)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have h : (2:ℝ) < x := hx
        show (x:ℂ) ≠ 2
        exact_mod_cast h.ne'
    intro h
    obtain ⟨x,hx,hne⟩ := ((show ∀ᶠ x in 𝓝[>] (2:ℝ), 2 < x from self_mem_nhdsWithin).and (ht.eventually h)).exists
    exact hne (hr x (lt_trans (by norm_num : (1:ℝ) < 2) hx))
  exact fun w hw => (hB.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hA.analyticOnNhd hopen) hc.isPreconnected h2 he hw

end Kontorovich.ApollonianLocalGlobal
