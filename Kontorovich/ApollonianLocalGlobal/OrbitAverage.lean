module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

/-! BK (4.3). The finite exceptional part of the angular orbit disappears
when the normalizing mass tends to infinity. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Filter
open scoped Topology

theorem orbital_average_error {ι : Type*} {L : Filter ℝ}
    (w f : ℝ → ι → ℝ) (hw : ∀ᶠ s in L, Summable (w s))
    (hw' : ∀ᶠ s in L, ∀ i, 0 ≤ w s i ∧ w s i ≤ 1)
    (hW : Tendsto (fun s => ∑' i, w s i) L atTop)
    (hf : ∀ i, ∃ B : ℝ, ∀ᶠ s in L, |f s i| ≤ B)
    (he : Tendsto (Function.uncurry f) (L ×ˢ cofinite) (𝓝 0)) :
    Tendsto (fun s => (∑' i, w s i * f s i) / (∑' i, w s i)) L (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := half_pos hε
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp he (ε/2) hh)
  have hfin : {i | ¬ q i}.Finite := hq
  let F := hfin.toFinset
  choose B hB using hf
  let b := fun i ↦ if i ∈ F then |B i| else 0
  have hb : HasSum b (∑ i ∈ F, b i) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by simp [b,hi]
  have hlim := hW.eventually (eventually_gt_atTop ((∑ i ∈ F, b i) / (ε/2)))
  have ht : ∀ᶠ s in L, ∀ i ∈ F, |f s i| ≤ B i :=
    (eventually_all_finset F).mpr fun i _ ↦ hB i
  filter_upwards [hw,hw',hp,ht,hlim,hW.eventually (eventually_gt_atTop 0)]
    with s hs hw₁ hp₁ ht₁ hlt hpos
  have hle (i : ι) : ‖w s i * f s i‖ ≤ b i + w s i * (ε/2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₁ i).1]
    by_cases hi : i ∈ F
    · simp only [b, ite_eq_left hi]
      exact le_add_of_le_of_nonneg
        ((mul_le_of_le_one_left (abs_nonneg _) (hw₁ i).2).trans
          ((ht₁ i hi).trans (le_abs_self _))) (mul_nonneg (hw₁ i).1 hh.le)
    · have hqi : q i := by simpa [F] using hi
      have ha := h hp₁ hqi
      simp only [Function.uncurry_apply_pair, Real.dist_eq, sub_zero] at ha
      simpa only [b, ite_eq_right hi, zero_add] using mul_le_mul_of_nonneg_left ha.le (hw₁ i).1
  have hm := hb.summable.add (hs.mul_right (ε/2))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded hm.hasSum hle).trans_lt ?_
  rw [hb.summable.tsum_add (hs.mul_right _), hb.tsum_eq, tsum_mul_right]
  linarith only [(div_lt_iff₀ hh).mp hlt]

end Kontorovich.ApollonianLocalGlobal
