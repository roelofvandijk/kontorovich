module

public import Kontorovich.ApollonianLocalGlobal.BisectorDual
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! BK (4.10). In squared Frobenius coordinates the Cartan Jacobian
times the leading exponential differs from the power density by at most two. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set

theorem bcr_cartan_density {s R : ℝ} (hs : 1 < s) (hs' : s < 2) (hr : 2 ≤ R) :
    |Real.exp ((s-2)*Real.arcosh (R/2)) * Real.sqrt (R^2-4) - R^(s-1)| ≤ 2 := by
  let t := Real.arcosh (R/2)
  let E := Real.exp t
  have h : 1 ≤ R/2 := by linarith
  have he : 1 ≤ E := Real.one_le_exp_iff.mpr (Real.arcosh_nonneg h)
  have he0 : 0 < E := Real.exp_pos _
  have hR : E + E⁻¹ = R := by
    have hc := Real.cosh_arcosh h
    rw [Real.cosh_eq, Real.exp_neg] at hc
    exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp hc
  have hD : Real.sqrt (R^2-4) = E-E⁻¹ := by
    have hh := Real.sinh_arcosh h
    rw [Real.sinh_eq,Real.exp_neg] at hh
    have hx : Real.sqrt (R^2-4) = 2 * Real.sqrt ((R/2)^2-1) := by
      rw [show R^2-4 = 4*((R/2)^2-1) by ring,Real.sqrt_mul (by norm_num)]
      rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    rw [hx,← hh,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have heR : E ≤ R := by linarith [inv_pos.mpr he0]
  have hpow : E^(s-2)*E = E^(s-1) := by rw [← Real.rpow_add_one he0.ne',show s-2+1=s-1 by ring]
  have h₁ := Real.rpow_le_rpow he0.le heR (sub_nonneg.mpr hs.le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos he0 heR
    (show s-2 ≤ 0 by linarith)) (show 0 ≤ R by linarith)
  rw [← Real.rpow_add_one (by linarith : R ≠ 0),show s-2+1=s-1 by ring] at h₂
  have h₃ : E^(s-2) * E⁻¹ ≤ 1 := (mul_le_of_le_one_left (inv_pos.mpr he0).le
    (Real.rpow_le_one_of_one_le_of_nonpos he (by linarith))).trans (inv_le_one_of_one_le₀ he)
  rw [hD,mul_comm (s-2),Real.exp_mul]
  change |E^(s-2)*(E-E⁻¹) - R^(s-1)| ≤ 2
  have h₄ : E^(s-2)*(E+E⁻¹) = E^(s-2)*R := by rw [hR]
  rw [mul_add] at h₄
  rw [abs_le,mul_sub]
  have hnn : 0 ≤ E^(s-2) * E⁻¹ := by positivity
  constructor <;> linarith

theorem bcr_radial_main_term {s T : ℝ} (hs : 1 < s) (hs' : s < 2) (ht : 2 ≤ T) :
    |(∫ R in Ioo 2 T, Real.exp ((s-2)*Real.arcosh (R/2)) * Real.sqrt (R^2-4)) -
      (T^s - 2^s)/s| ≤ 2*(T-2) := by
  let F := fun R : ℝ => Real.exp ((s-2)*Real.arcosh (R/2)) * Real.sqrt (R^2-4)
  have hc : ContinuousOn F (Icc 2 T) :=
    ((continuousOn_const (c := s-2)).mul (Real.continuousOn_arcosh.comp (continuous_id.div_const 2).continuousOn
      (fun r hr => show 1 ≤ r/2 by linarith [hr.1]))).rexp.mul (by fun_prop)
  have hi : IntegrableOn F (Icc 2 T) volume := hc.integrableOn_Icc
  have hp : Continuous (fun r : ℝ => r^(s-1)) := continuous_id.rpow_const (fun _ => Or.inr (by linarith))
  have he : (∫ r in Ioo 2 T, r^(s-1)) = (T^s-2^s)/s := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ht,
      integral_rpow (Or.inl (by linarith)),sub_add_cancel]
  rw [← he,← integral_sub (hi.mono_set Ioo_subset_Icc_self)
    ((hp.integrableOn_Icc (μ := volume) (a := 2) (b := T)).mono_set Ioo_subset_Icc_self)]
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioo 2 T))
    (f := fun r => F r - r^(s-1)) (integrable_const (2:ℝ))
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
      rw [Real.norm_eq_abs]; exact bcr_cartan_density hs hs' hr.1.le)
  rw [setIntegral_const,Real.volume_real_Ioo_of_le ht,smul_eq_mul,mul_comm] at h
  exact h

end Kontorovich.ApollonianLocalGlobal
