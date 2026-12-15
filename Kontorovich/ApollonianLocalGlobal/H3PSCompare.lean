module
public import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing the basepoint in (4.3) under a normalizer. Reindex before
passing to the limit. The bounded displacement changes the density by a
bounded factor independent of the observation point. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Filter MeasureTheory
open scoped Matrix Topology

theorem h3_pair_height (k : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    |orbitalPair z (bisectorHyperbolicAction k 1)| = h3Height (bkH3Act k⁻¹ z) := by
  let w := bkH3Act k⁻¹ z
  have hw : w ∈ bkH3 := bkH3Act_mem _ hz
  have h := orbitalPair_shift w hw k 1
  have he : bkH3Act k w = z := by
    unfold w
    rw [← bkH3Act_mul _ _ hz, mul_inv_cancel, bkH3Act_one hz]
  rw [he, mul_one, show bisectorHyperbolicAction 1 1 = 1 by
    simp [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_one]] at h
  have hr : orbitalPair w 1 = h3Height w := by
    rw [orbitalPair, h3Height_eq_chart_trace]
    simp [Matrix.det_fin_two, Complex.mul_re]
    ring
  have hp : 0 < w.2 := hw
  rw [h, hr, abs_of_pos (show 0 < h3Height w by unfold h3Height; positivity)]

theorem h3_pair_compare (Γ : Subgroup BKH3Spin) (g : BKH3Spin)
    (e : Γ ≃* Γ) (he : ∀ a : Γ, (e a).val = g * a.val * g⁻¹)
    {B : ℝ} (hb : 1 ≤ B)
    (hs : ∀ z ∈ bkH3, h3Height (bkH3Act g z) ≤ B * h3Height z)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) (a : Γ) {s : ℝ} (hp : 0 < s) (hu : s ≤ 3) :
    |orbitalPair z (bisectorHyperbolicAction a.val 1)| ^ (-s) ≤
      B^3 * |orbitalPair (bkH3Act g z) (bisectorHyperbolicAction (e a).val 1)| ^ (-s) := by
  rw [h3_pair_height _ hz, h3_pair_height _ (bkH3Act_mem _ hz), he,
    ← bkH3Act_mul _ _ hz, mul_inv_rev, mul_inv_rev, inv_inv,
    mul_assoc g, mul_assoc a.val⁻¹, inv_mul_cancel, mul_one, bkH3Act_mul _ _ hz]
  have hpos := zero_lt_one.trans_le hb
  let w := bkH3Act a.val⁻¹ z
  have hw : w ∈ bkH3 := bkH3Act_mem _ hz
  have h₁ : 0 < h3Height w := by
    have hh : 0 < w.2 := hw
    unfold h3Height
    positivity
  have h₂ : 0 < h3Height (bkH3Act g w) := by
    have hh : 0 < (bkH3Act g w).2 := bkH3Act_mem _ hw
    unfold h3Height
    positivity
  have hB : B ^ s ≤ B ^ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hb hu
  have h := Real.rpow_le_rpow h₂.le (hs w hw) hp.le
  rw [Real.mul_rpow hpos.le h₁.le] at h
  change h3Height w ^ (-s) ≤ B^3 * h3Height (bkH3Act g w) ^ (-s)
  rw [Real.rpow_neg h₁.le, Real.rpow_neg h₂.le, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos h₁ _) (Real.rpow_pos_of_pos h₂ _), one_mul]
  exact h.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_pos_of_pos h₁ _).le)

theorem h3_ps_compare (Γ : Subgroup BKH3Spin) (g : BKH3Spin)
    (e : Γ ≃* Γ) (he : ∀ a : Γ, (e a).val = g * a.val * g⁻¹)
    {B : ℝ} (hb : 1 ≤ B)
    (hs : ∀ z ∈ bkH3, h3Height (bkH3Act g z) ≤ B * h3Height z)
    (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {k : BisectorSL2 | k ∈ Γ ∧ bisectorFrobeniusSq k < T}.Finite)
    {δ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ) (hu : δ < 2)
    (hdiv : ¬ Summable (fun a : Γ => Real.exp (-δ * A.radial a.val)))
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan Γ A δ ν)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    psPoissonIntegral δ ν z ≤ B^3 * psPoissonIntegral δ ν (bkH3Act g z) := by
  let L := 𝓝[>] δ
  have h₁ := orbital_average_poisson Γ A hfin hd hp hdiv (L := L) le_rfl hμ z hz
  have h₂ := orbital_average_poisson Γ A hfin hd hp hdiv (L := L) le_rfl hμ _
    (bkH3Act_mem g hz)
  have hpos := ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) (bkH3Act_mem g hz)
  refine le_of_tendsto_of_tendsto h₁ (h₂.const_mul (B^3)) ?_
  have hlt : ∀ᶠ s in L, s < 3 := (eventually_lt_nhds (by linarith : δ < 3)).filter_mono
    nhdsWithin_le_nhds
  filter_upwards [h₂.eventually (eventually_gt_nhds hpos), hlt,
    (show ∀ᶠ s in L, δ < s from self_mem_nhdsWithin)] with s h hsmax hd'
  let u (a : Γ) := |orbitalPair z (bisectorHyperbolicAction a.val 1)| ^ (-s)
  let v (a : Γ) := |orbitalPair (bkH3Act g z) (bisectorHyperbolicAction a.val 1)| ^ (-s)
  let d := ∑' a : Γ, Real.exp (-s * A.radial a.val)
  have hv : Summable v := by
    by_contra hf
    change 0 < (∑' a, v a) / d at h
    rw [tsum_eq_zero_of_not_summable hf, zero_div] at h
    exact (lt_irrefl _ h)
  have hsum : Summable (fun a => B^3 * v (e a)) :=
    (e.toEquiv.summable_iff.mpr hv).mul_left _
  have hle (a) : u a ≤ B^3 * v (e a) := h3_pair_compare Γ g e he hb hs hz a (hp.trans hd') hsmax.le
  have hsu : Summable u := Summable.of_nonneg_of_le
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hle hsum
  change (∑' a, u a) / d ≤ B^3 * ((∑' a, v a) / d)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (tsum_nonneg fun _ => (Real.exp_pos _).le)
  exact (hsu.tsum_le_tsum hle hsum).trans_eq (by rw [tsum_mul_left]; erw [e.toEquiv.tsum_eq])

end Kontorovich.ApollonianLocalGlobal
