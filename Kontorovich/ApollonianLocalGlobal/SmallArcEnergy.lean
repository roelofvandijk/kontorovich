module
public import Kontorovich.ApollonianLocalGlobal.ArcMultiplier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! BK Theorem 7.3. Treat both sides of the tent breakpoint in one
integrable majorant. The singular estimate is needed only away from zero. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Finset

private theorem minor_cauchy_majorant (w t D : ℝ) (hw : 0 < w) (_hD : 0 ≤ D)
    (m z : ℂ) (hm : ‖m‖ ≤ 1) (ht : ‖m‖ * w ≤ |t|)
    (hz : t ≠ 0 → ‖z‖ ≤ D / |t|) :
    ‖m*z‖^2 ≤ (2*D^2 / w^2) * (1+(w⁻¹*t)^2)⁻¹ := by
  by_cases he : t = 0
  · have hm0 : ‖m‖ = 0 := by
      rw [he,abs_zero] at ht
      exact le_antisymm (nonpos_of_mul_nonpos_left ht hw) (norm_nonneg _)
    rw [norm_mul,hm0,zero_mul,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have ha := (le_div_iff₀ (abs_pos.mpr he)).mp (hz he)
  have h₁ : ‖m*z‖ * w ≤ D := by
    rw [norm_mul, mul_right_comm, mul_comm _ ‖z‖]
    exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ha
  have h₂ : ‖m*z‖ * |t| ≤ D := by
    rw [norm_mul,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hm).trans ha
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_pow,sq_abs] at h₄
  rw [mul_pow] at h₃
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  field_simp
  linarith

theorem minor_arc_integral (A : Set ℝ) (hA : MeasurableSet A) (w D : ℝ) (hw : 0 < w) (hD : 0 ≤ D)
    (m z : ℝ → ℂ) (hm : ∀ t ∈ A, ‖m t‖ ≤ 1)
    (ht : ∀ t ∈ A, ‖m t‖ * w ≤ |t|)
    (hz : ∀ t ∈ A, t ≠ 0 → ‖z t‖ ≤ D / |t|) :
    (∫ t in A, ‖m t*z t‖^2) ≤ 2*Real.pi*D^2/w := by
  let f (t : ℝ) := (2*D^2 / w^2) * (1+(w⁻¹*t)^2)⁻¹
  have hf : Integrable f := (integrable_inv_one_add_mul_sq (inv_ne_zero hw.ne')).const_mul _
  by_cases h : IntegrableOn (fun t => ‖m t*z t‖^2) A
  · have hn : 0 ≤ᵐ[volume] f := by
      filter_upwards with t
      change 0 ≤ f t
      unfold f
      positivity
    refine (setIntegral_mono_on h hf.integrableOn hA
        (fun t ht' => minor_cauchy_majorant w t D hw hD _ _ (hm t ht') (ht t ht') (hz t ht'))).trans
      ((setIntegral_le_integral hf hn).trans_eq ?_)
    unfold f
    rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hw)]
    field_simp

  · rw [integral_undef h]
    positivity

end Kontorovich.ApollonianLocalGlobal
