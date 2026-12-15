module

public import Kontorovich.ApollonianLocalGlobal.BisectorRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A decaying angular error keeps its power saving under Cartan radial integration. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set

private theorem bcr_coefficient_unscale {s q B L : ℝ} (hs' : s < 2)
    (hq : 0 < 2*q) (hqs : 2*q < s-1) (f : ℝ → ℂ) (z : ℂ)
    (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    (hl : ∀ t, 1 ≤ t → ‖(Real.exp ((2-s)*t) : ℂ) * f t - z‖ ≤ L * Real.exp (-2*q*t))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖f t - z * (Real.exp ((s-2)*t) : ℂ)‖ ≤
      Real.exp 1 * (B+L+‖z‖) * Real.exp (-(2-s+2*q)*t) := by
  have hB := (norm_nonneg (f 0)).trans (hb 0 le_rfl)
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hl 1 le_rfl)) (Real.exp_pos _)
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hs0 : 0 ≤ B+L+‖z‖ := by linarith
  by_cases h : 1 ≤ t
  · have hc : (Real.exp ((s-2)*t) : ℂ) * (Real.exp ((2-s)*t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show (s-2)*t+(2-s)*t=0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    have he : ‖f t - z * (Real.exp ((s-2)*t) : ℂ)‖ =
        Real.exp ((s-2)*t) * ‖(Real.exp ((2-s)*t) : ℂ) * f t - z‖ := by
      calc
        _ = ‖(Real.exp ((s-2)*t) : ℂ) * ((Real.exp ((2-s)*t) : ℂ) * f t - z)‖ := by
          congr 1
          rw [mul_sub, ← mul_assoc, hc, one_mul, mul_comm]
        _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ = _ := he
      _ ≤ Real.exp ((s-2)*t) * (L * Real.exp (-2*q*t)) :=
        mul_le_mul_of_nonneg_left (hl t h) (Real.exp_pos _).le
      _ = L * Real.exp (-(2-s+2*q)*t) := by
        rw [mul_left_comm, ← Real.exp_add, show (s-2)*t + -2*q*t = -(2-s+2*q)*t by ring]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
        exact (show L ≤ B+L+‖z‖ by linarith).trans (le_mul_of_one_le_left hs0 h1)
  · have he : Real.exp ((s-2)*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    have h1 : 1 ≤ Real.exp 1 * Real.exp (-(2-s+2*q)*t) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hp : 0 ≤ 2-s+2*q := by linarith
      have hh := mul_le_mul_of_nonneg_left (lt_of_not_ge h).le hp
      linarith
    calc
      _ ≤ ‖f t‖ + ‖z * (Real.exp ((s-2)*t) : ℂ)‖ := norm_sub_le _ _
      _ ≤ B + ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact add_le_add (hb t ht) (mul_le_of_le_one_right hz he)
      _ ≤ B+L+‖z‖ := by linarith
      _ ≤ _ := by
        rw [mul_right_comm]
        exact le_mul_of_one_le_left hs0 h1

private theorem bcr_radial_coefficient_density {s q B L : ℝ}
    (hs : 1 < s) (hs' : s < 2) (hq : 0 < 2*q) (hqs : 2*q < s-1)
    (f : ℝ → ℂ) (z : ℂ) (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    (hl : ∀ t, 1 ≤ t → ‖(Real.exp ((2-s)*t) : ℂ) * f t - z‖ ≤ L * Real.exp (-2*q*t))
    {R : ℝ} (hr : 2 ≤ R) :
    ‖f (Real.arcosh (R/2)) * (Real.sqrt (R^2-4) : ℂ) - z * ((R^(s-1) : ℝ) : ℂ)‖ ≤
      (2*Real.exp 1+2) * (B+L+‖z‖) * R^(s-1-2*q) := by
  let t := Real.arcosh (R/2)
  let p := 2-s+2*q
  let S := Real.sqrt (R^2-4)
  have ht : 0 ≤ t := Real.arcosh_nonneg (by linarith)
  have hB := (norm_nonneg (f 0)).trans (hb 0 le_rfl)
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hl 1 le_rfl)) (Real.exp_pos _)
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hS : S ≤ R := (Real.sqrt_le_left (by linarith)).2 (by linarith)
  have hE := Real.one_le_exp_iff.mpr ht
  have hR : Real.exp t + (Real.exp t)⁻¹ = R := by
    have hc := Real.cosh_arcosh (show 1 ≤ R/2 by linarith)
    change Real.cosh t = R/2 at hc
    rw [Real.cosh_eq, Real.exp_neg] at hc
    linarith
  have hE₁ : Real.exp t ≤ R := by linarith [inv_nonneg.mpr (Real.exp_pos t).le]
  have hE₂ : R ≤ 2 * Real.exp t := by linarith [inv_le_one_of_one_le₀ hE]
  have hp : 0 ≤ 1-p := by dsimp [p]; linarith
  have hp' : 1-p = s-1-2*q := by dsimp [p]; ring
  have hpow : Real.exp (-p*t)*S ≤ 2 * R^(s-1-2*q) := calc
    _ ≤ Real.exp (-p*t) * (2 * Real.exp t) :=
      mul_le_mul_of_nonneg_left (hS.trans hE₂) (Real.exp_pos _).le
    _ = 2 * (Real.exp t)^(1-p) := by
      rw [mul_left_comm, ← Real.exp_add, ← Real.exp_mul]
      congr 2
      ring
    _ ≤ _ := hp' ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hE₁ hp) (by norm_num)
  have hkg : 1 ≤ R^(s-1-2*q) := Real.one_le_rpow (by linarith) (by linarith)
  let F := f t
  let E := Real.exp ((s-2)*t)
  let M := (R^(s-1) : ℝ)
  change ‖F * (S : ℂ) - z * (M : ℂ)‖ ≤ _
  rw [show F * (S:ℂ) - z * (M:ℂ) =
    (F - z * (E:ℂ)) * (S:ℂ) + z * ((E*S-M : ℝ) : ℂ) by
      rw [Complex.ofReal_sub, Complex.ofReal_mul]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul z, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs]
  have hd : |E*S-M| ≤ 2 := bcr_cartan_density hs hs' hr
  have hu := bcr_coefficient_unscale hs' hq hqs f z hb hl ht
  have hbase : 0 ≤ B+L+‖z‖ := by linarith
  calc
    _ ≤ (Real.exp 1 * (B+L+‖z‖) * Real.exp (-p*t))*S + ‖z‖ * 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hd hz)
    _ = (Real.exp 1 * (B+L+‖z‖)) * (Real.exp (-p*t)*S) + ‖z‖ * 2 := by ring
    _ ≤ (Real.exp 1 * (B+L+‖z‖)) * (2 * R^(s-1-2*q)) +
        (B+L+‖z‖) * (2 * R^(s-1-2*q)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hbase)) ?_
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) hbase
    _ = _ := by ring

/-- BK (4.10), radial integration of a uniform angular coefficient estimate. -/
theorem bcr_radial_coefficient_error {s q B L : ℝ}
    (hs : 1 < s) (hs' : s < 2) (hq : 0 < 2*q) (hqs : 2*q < s-1)
    (f : ℝ → ℂ) (z : ℂ) (hf : Continuous f) (hb : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    (hl : ∀ t, 1 ≤ t → ‖(Real.exp ((2-s)*t) : ℂ) * f t - z‖ ≤ L * Real.exp (-2*q*t))
    {T : ℝ} (ht : 2 ≤ T) :
    ‖(∫ R in Ioo 2 T, f (Real.arcosh (R/2)) * (Real.sqrt (R^2-4) : ℂ)) -
      z * ((T^s/s : ℝ) : ℂ)‖ ≤ (2*Real.exp 1+6)*(B+L+‖z‖)*T^(s-2*q) := by
  let F := fun R : ℝ => f (Real.arcosh (R/2)) * (Real.sqrt (R^2-4) : ℂ)
  let a := s-1-2*q
  let β := s-2*q
  let D := (2*Real.exp 1+2)*(B+L+‖z‖)
  have ha : 0 < a := by dsimp [a]; linarith
  have he : a+1 = β := by dsimp [a, β]; ring
  have hβ : 1 < β := by linarith
  have hB := (norm_nonneg (f 0)).trans (hb 0 le_rfl)
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hl 1 le_rfl)) (Real.exp_pos _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc : ContinuousOn F (Icc 2 T) :=
    (hf.comp_continuousOn (Real.continuousOn_arcosh.comp (continuous_id.div_const 2).continuousOn
      (fun r hr => show 1 ≤ r/2 by linarith [hr.1]))).mul (by fun_prop)
  have hF : IntegrableOn F (Ioo 2 T) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp (x : ℝ) (hx : 0 ≤ x) : Continuous (fun r : ℝ => r^x) :=
    continuous_id.rpow_const (fun _ => Or.inr hx)
  have hG : IntegrableOn (fun r : ℝ => z * ((r^(s-1) : ℝ) : ℂ)) (Ioo 2 T) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (hp _ (by linarith)))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hI : IntegrableOn (fun r : ℝ => D * r^a) (Ioo 2 T) :=
    (continuous_const.mul (hp _ ha.le)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpower {x : ℝ} (hx : 0 < x+1) : (∫ r in Ioo 2 T, r^x) = (T^(x+1)-2^(x+1))/(x+1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_rpow (Or.inl (by linarith))]
  have hGint : (∫ r in Ioo 2 T, z * ((r^(s-1) : ℝ) : ℂ)) =
      z * (((T^s-2^s)/s : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal, hpower (by linarith), sub_add_cancel]
  have herr := norm_integral_le_of_norm_le (μ := volume.restrict (Ioo 2 T))
    (f := fun r => F r - z * ((r^(s-1) : ℝ) : ℂ)) hI
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr =>
      bcr_radial_coefficient_density hs hs' hq hqs f z hb hl hr.1.le)
  rw [integral_sub hF hG, hGint, integral_const_mul, hpower (by linarith), he] at herr
  have hβp : 0 ≤ T^β := Real.rpow_nonneg (by linarith) _
  have hpow : 1 ≤ T^β := Real.one_le_rpow (by linarith) (by linarith)
  have hJ : (T^β-2^β)/β ≤ T^β := by
    apply (div_le_iff₀ (by linarith)).2
    exact (sub_le_self _ (Real.rpow_nonneg (by norm_num) _)).trans
      (le_mul_of_one_le_right hβp hβ.le)
  have hsmall : (2:ℝ)^s / s ≤ 4 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hs'.le
    rw [show (2:ℝ)^(2:ℝ) = 4 by norm_num] at h2
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have htail : ‖z * (((T^s-2^s)/s : ℝ) : ℂ) - z * ((T^s/s : ℝ) : ℂ)‖ ≤
      4 * (B+L+‖z‖) * T^β := by
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show (T^s-2^s)/s - T^s/s = -(2^s/s) by rw [sub_div]; ring, abs_neg,
      abs_of_nonneg (by positivity)]
    calc
      _ ≤ ‖z‖*4 := mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)
      _ ≤ (B+L+‖z‖)*4 := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [mul_comm (B+L+‖z‖) 4]
        exact le_mul_of_one_le_right (by positivity) hpow
  rw [← dist_eq_norm]
  refine (dist_triangle _ (z * (((T^s-2^s)/s : ℝ) : ℂ)) _).trans ?_
  simp only [dist_eq_norm]
  change ‖(∫ R in Ioo 2 T, F R) - _‖ + _ ≤ _
  exact (add_le_add (herr.trans (mul_le_mul_of_nonneg_left hJ hD)) htail).trans_eq (by
    simp only [D, β]
    ring)

end Kontorovich.ApollonianLocalGlobal
