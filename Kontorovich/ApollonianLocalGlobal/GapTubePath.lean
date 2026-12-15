module

public import Kontorovich.ApollonianLocalGlobal.GapGroundFibre
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! FTC and Cauchy–Schwarz on the paths joining a cross-section to its translate
in the spectral-gap transfer. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped BigOperators

/-- The squared displacement is at most the path length times the integral
of the squared derivative. -/
theorem bkPath_sq_displacement {v d : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hv : ContinuousOn v (Icc 0 l))
    (hd : ∀ t ∈ Ioo (0 : ℝ) l, HasDerivAt v (d t) t)
    (hi : IntervalIntegrable d volume 0 l)
    (hi2 : IntervalIntegrable (fun t => d t ^ 2) volume 0 l) :
    (v l - v 0) ^ 2 ≤ l * ∫ t in 0..l, d t ^ 2 := by
  rcases hl.eq_or_lt with hzero | hpos
  · subst l
    simp
  have hFTC : (∫ t in 0..l, d t) = v l - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpos.le hv hd hi
  let c := (v l - v 0) / l
  have hnon : 0 ≤ ∫ t in 0..l, (d t - c)^2 :=
    intervalIntegral.integral_nonneg_of_forall hpos.le fun t => sq_nonneg _
  have hid : (∫ t in 0..l, (d t - c)^2) =
      (∫ t in 0..l, d t ^ 2) - (2*c)*(v l - v 0) + l*c^2 := by
    have hc : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 l := intervalIntegrable_const
    have hm : IntervalIntegrable (fun t => (2*c)*d t) volume 0 l := hi.const_mul _
    calc
      _ = ∫ t in 0..l, (d t^2 - (2*c)*d t) + c^2 := by
        congr 1
        funext t
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hi2.sub hm) hc, intervalIntegral.integral_sub hi2 hm,
          intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const]
        simp
  rw [hid] at hnon
  have h := mul_nonneg hpos.le hnon
  have hc : c * l = v l - v 0 := div_mul_cancel₀ _ (ne_of_gt hpos)
  rw [← hc] at h ⊢
  nlinarith only [h]

/-- The path estimate integrated across a cross-section, with a bound on the
integrated squared derivatives in the tube. -/
theorem bkTube_sq_displacement {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (v d : X → I → ℝ → ℝ) (l : X → ℝ) {L C E : ℝ}
    (hpath : ∀ᵐ z ∂μ, 0 ≤ l z ∧ l z ≤ L ∧ ∀ x,
      ContinuousOn (v z x) (Icc 0 (l z)) ∧
      (∀ t ∈ Ioo 0 (l z), HasDerivAt (v z x) (d z x t) t) ∧
      IntervalIntegrable (d z x) volume 0 (l z) ∧
      IntervalIntegrable (fun t => d z x t ^ 2) volume 0 (l z))
    (hdisp : Integrable (fun z => ∑ x, (v z x (l z) - v z x 0) ^ 2) μ)
    (hint : Integrable (fun z => ∑ x, ∫ t in 0..l z, d z x t ^ 2) μ)
    (henergy : (∫ z, ∑ x, (∫ t in 0..l z, d z x t ^ 2) ∂μ) ≤ C * E)
    (hL : 0 ≤ L) :
    (∫ z, ∑ x, (v z x (l z) - v z x 0) ^ 2 ∂μ) ≤ (L * C) * E := by
  calc
    _ ≤ ∫ z, L * (∑ x, ∫ t in 0..l z, d z x t ^ 2) ∂μ := by
      apply integral_mono_ae hdisp (hint.const_mul L)
      filter_upwards [hpath] with z hz
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨hv, hd, hi, hi2⟩ := hz.2.2 x
      exact (bkPath_sq_displacement hz.1 hv hd hi hi2).trans
        (mul_le_mul_of_nonneg_right hz.2.1
          (intervalIntegral.integral_nonneg_of_forall hz.1 fun t => sq_nonneg _))
    _ = L * (∫ z, ∑ x, (∫ t in 0..l z, d z x t ^ 2) ∂μ) := integral_const_mul L _
    _ ≤ (L * C) * E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left henergy hL

end Kontorovich.ApollonianLocalGlobal
