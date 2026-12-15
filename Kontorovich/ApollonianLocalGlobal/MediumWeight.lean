module

public import Kontorovich.ApollonianLocalGlobal.MinorSmall
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! BK §8. An integrable squared envelope for each archimedean coefficient. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped FourierTransform ContDiff

private theorem medium_weight_envelope_of_bounds (z : ℂ) (D t : ℝ)
    (h₁ : ‖z‖ ≤ D) (h₂ : ‖z‖ * |t| ≤ D) :
    ‖z‖ ≤ Real.sqrt ((2 * D^2) * (1 + t^2)⁻¹) := by
  have hD := (norm_nonneg z).trans h₁
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hs₁ := pow_le_pow_left₀ (norm_nonneg z) h₁ 2
  have hs₂ := pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (abs_nonneg t)) h₂ 2
  rw [mul_pow, sq_abs] at hs₂
  calc
    ‖z‖^2 * (1+t^2) = ‖z‖^2 + ‖z‖^2*t^2 := by ring
    _ ≤ 2*D^2 := by linarith

theorem minor_weight_envelope (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X T : ℝ) (q₀ u : ℕ) (A B C a : ℤ) (β : ℝ) (n : Fin 2 → ℤ),
      0 < X → 0 < T → T/100 ≤ |(a : ℝ)| → A*C-B^2=a^2 →
      ‖minorPoissonWeight χ X q₀ u A B C β n‖ ≤
        Real.sqrt ((2*(K*X^2/(u:ℝ)^2)^2) * (1+(X^2*T*β)^2)⁻¹) := by
  let L : ℝ := ∫ z : OscillatoryPlane, ‖χ z‖
  let F : ℝ := ∫ η : OscillatoryPlane, ‖𝓕 χ η‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hF : 0 ≤ F := integral_nonneg fun _ => norm_nonneg _
  let K := 1 + L + 50*F
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, ?_⟩
  intro X T q u A B C a β n hX hT ha hd
  let Z := minorPoissonWeight χ X q u A B C β n
  apply medium_weight_envelope_of_bounds Z
  · have hsmall (A' B' C' : ℝ) (ξ : OscillatoryPlane) :
        ‖bkQuadraticIntegral χ X A' B' C' β ξ‖ ≤ X^2*L := by
      rw [bkQuadraticIntegral_rescale χ X A' B' C' β hX, norm_smul,
        Real.norm_of_nonneg (sq_nonneg X)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg X)
      unfold oscillatoryIntegral L
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    dsimp only [Z]
    rw [minorPoissonWeight, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ ((u : ℝ)^2)⁻¹ * (X^2*L) :=
        mul_le_mul_of_nonneg_left (hsmall _ _ _ _) (by positivity)
      _ = L * X^2 / (u : ℝ)^2 := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : L ≤ K) (sq_nonneg X))
        (sq_nonneg _)
  · by_cases hb : β = 0
    · simp only [hb, mul_zero, abs_zero]
      positivity
    have ha' : 0 < |(a : ℝ)| := (by positivity : 0 < T/100).trans_le ha
    have ha₀ : a ≠ 0 := by
      intro h
      simp [h] at ha'
    have hstat := minor_weight_stationary χ hχ hc X hX q u A B C a ha₀ hd β hb n
    change ‖Z‖ ≤ ((u : ℝ)^2)⁻¹ * (F / (2 * |β| * |(a : ℝ)|)) at hstat
    rw [← mul_div_assoc] at hstat
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * |β| * |(a : ℝ)|)).1 hstat
    have hscale : T * |β| ≤ 50 * (2 * |β| * |(a : ℝ)|) := by
      calc
        _ ≤ (100 * |(a : ℝ)|) * |β| :=
          mul_le_mul_of_nonneg_right (by linarith : T ≤ 100 * |(a : ℝ)|) (abs_nonneg β)
        _ = _ := by ring
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg X), abs_of_pos hT]
    calc
      ‖Z‖ * (X^2*T*|β|) = X^2 * (‖Z‖ * (T * |β|)) := by ring
      _ ≤ X^2 * (‖Z‖ * (50 * (2 * |β| * |(a : ℝ)|))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (norm_nonneg Z)) (sq_nonneg X)
      _ = (50*X^2) * (‖Z‖ * (2 * |β| * |(a : ℝ)|)) := by ring
      _ ≤ (50*X^2) * (((u : ℝ)^2)⁻¹ * F) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (50*F)*X^2/(u:ℝ)^2 := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith : 50*F ≤ K) (sq_nonneg X))
        (sq_nonneg _)

theorem integrable_medium_envelope_sq (D v : ℝ) (hv : v ≠ 0) :
    Integrable fun β : ℝ => (Real.sqrt ((2*D^2)*(1+(v*β)^2)⁻¹))^2 := by
  have hs (β : ℝ) : (Real.sqrt ((2*D^2)*(1+(v*β)^2)⁻¹))^2 = (2*D^2)*(1+(v*β)^2)⁻¹ :=
    Real.sq_sqrt (by positivity)
  simp_rw [hs]
  exact (integrable_inv_one_add_mul_sq hv).const_mul _

theorem medium_envelope_integral (D v : ℝ) (hv : 0 < v) :
    (∫ β : ℝ, (Real.sqrt ((2*D^2)*(1+(v*β)^2)⁻¹))^2) = 2*D^2*Real.pi/v := by
  have hs (β : ℝ) : (Real.sqrt ((2*D^2)*(1+(v*β)^2)⁻¹))^2 = (2*D^2)*(1+(v*β)^2)⁻¹ :=
    Real.sq_sqrt (by positivity)
  simp_rw [hs]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hv]
  ring

end Kontorovich.ApollonianLocalGlobal
