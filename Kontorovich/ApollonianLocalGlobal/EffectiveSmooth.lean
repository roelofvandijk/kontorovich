module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit derivative bound for `Real.smoothTransition`, used to make all
cutoff constants in Selberg–Brooks and H³ exhaustion explicit rationals. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

private lemma exp_pos_sq_bound {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 2 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma deriv_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) / x ^ 2) x := by
  have hev : expNegInvGlue =ᶠ[nhds x] fun y => Real.exp (-y⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simp [expNegInvGlue, not_le.mpr hy]
  have h1 : HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
    simpa [neg_neg] using (hasDerivAt_inv hx.ne').fun_neg
  have h2 := h1.exp.congr_of_eventuallyEq hev
  exact h2.congr_deriv (by rw [div_eq_mul_inv])

private lemma smoothTransition_deriv_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv Real.smoothTransition x =
      (Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) /
        (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2) *
      (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hf := deriv_expNegInvGlue_pos hx0
  have hg_inner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hg := (deriv_expNegInvGlue_pos h1x).comp x hg_inner
  have hf_val : expNegInvGlue x = Real.exp (-x⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hx0]
  have hg_val : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr h1x]
  have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 := by
    rw [hf_val, hg_val]; positivity
  have hd : HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) / x ^ 2 * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (Real.exp (-x⁻¹) / x ^ 2 + Real.exp (-(1 - x)⁻¹) / (1 - x) ^ 2 * (-1))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x :=
    hf.div (hf.add hg) hden
  rw [hd.deriv, hf_val, hg_val]
  field_simp [hx0.ne', h1x.ne']
  ring

private lemma smoothTransition_deriv_le_quarter {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    deriv Real.smoothTransition x ≤ 8 := by
  have hxlt1 : x < 1 := by linarith
  have h1x : 3 / 4 ≤ 1 - x := by linarith
  have h1xpos : 0 < 1 - x := by linarith
  rw [smoothTransition_deriv_eq hx0 hxlt1]
  have hexp_pos1 : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
  have hexp_pos2 : 0 < Real.exp (-(1 - x)⁻¹) := Real.exp_pos _
  have hfrac : Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) /
      (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2 ≤
      Real.exp (-x⁻¹) / Real.exp (-(1 - x)⁻¹) := by
    rw [div_le_div_iff₀ (by positivity) hexp_pos2]
    nlinarith [sq_nonneg (Real.exp (-x⁻¹)), mul_pos hexp_pos1 hexp_pos2]
  have hratio : Real.exp (-x⁻¹) / Real.exp (-(1 - x)⁻¹) = Real.exp ((1 - x)⁻¹ - x⁻¹) := by
    rw [← Real.exp_sub]; ring_nf
  have h1x_inv : (1 - x)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ h1xpos (by norm_num)]; linarith
  have hx_inv : 4 ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hx0]; linarith
  have hexp_diff : (1 - x)⁻¹ - x⁻¹ ≤ -(2 / 3 * x⁻¹) := by linarith
  have hE1 : Real.exp ((1 - x)⁻¹ - x⁻¹) ≤ Real.exp (-(2 / 3 * x⁻¹)) :=
    Real.exp_le_exp.mpr hexp_diff
  have hE2 : Real.exp (-(2 / 3 * x⁻¹)) * x⁻¹ ^ 2 ≤ 9 / 2 := by
    have ht : 0 ≤ 2 / 3 * x⁻¹ := by positivity
    have hsq := exp_pos_sq_bound ht
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    have hq : (2 / 3 * x⁻¹) ^ 2 / 2 = 2 / 9 * x⁻¹ ^ 2 := by ring
    nlinarith
  have hE3 : Real.exp (-(2 / 3 * x⁻¹)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h1x_sq : (1 - x)⁻¹ ^ 2 ≤ 16 / 9 := by
    nlinarith [inv_nonneg.mpr h1xpos.le]
  calc (Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) /
          (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)
      ≤ Real.exp ((1 - x)⁻¹ - x⁻¹) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
        rw [← hratio]
        exact mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ ≤ Real.exp (-(2 / 3 * x⁻¹)) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right hE1 (by positivity)
    _ = Real.exp (-(2 / 3 * x⁻¹)) * x⁻¹ ^ 2 + Real.exp (-(2 / 3 * x⁻¹)) * (1 - x)⁻¹ ^ 2 := by ring
    _ ≤ 9 / 2 + 1 * (16 / 9) := add_le_add hE2 (mul_le_mul hE3 h1x_sq (by positivity) zero_le_one)
    _ ≤ 8 := by norm_num

private lemma smoothTransition_deriv_symm {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    deriv Real.smoothTransition (1 - x) = deriv Real.smoothTransition x := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx1
  have h2 : 1 - x < 1 := by linarith
  rw [smoothTransition_deriv_eq h1 h2, smoothTransition_deriv_eq hx0 hx1]
  have : 1 - (1 - x) = x := by ring
  rw [this]; ring

/-- Explicit global derivative bound `|deriv Real.smoothTransition x| ≤ 8` for all `x : ℝ`. -/
theorem abs_deriv_smoothTransition_le (x : ℝ) : |deriv Real.smoothTransition x| ≤ 8 := by
  by_cases hx0 : x ≤ 0
  · by_cases hlt : x < 0
    · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const]; norm_num
    · have hx : x = 0 := le_antisymm hx0 (not_lt.mp hlt)
      subst hx
      have hcd := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
      have ht : Filter.Tendsto (deriv Real.smoothTransition) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hev : Real.smoothTransition =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
          exact Real.smoothTransition.zero_of_nonpos hz.le
        exact (hev.deriv_eq.trans (deriv_const y (0 : ℝ))).symm
      have h0 : deriv Real.smoothTransition 0 = 0 :=
        tendsto_nhds_unique (hcd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
      rw [h0]; norm_num
  · have hx0' : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : 1 ≤ x
    · by_cases hgt : 1 < x
      · have hev : Real.smoothTransition =ᶠ[nhds x] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const]; norm_num
      · have hx : x = 1 := le_antisymm (not_lt.mp hgt) hx1
        subst hx
        have hcd := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
        have ht : Filter.Tendsto (deriv Real.smoothTransition) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
          refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hev : Real.smoothTransition =ᶠ[nhds y] fun _ => (1 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
            exact Real.smoothTransition.one_of_one_le hz.le
          exact (hev.deriv_eq.trans (deriv_const y (1 : ℝ))).symm
        have h0 : deriv Real.smoothTransition 1 = 0 :=
          tendsto_nhds_unique (hcd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
        rw [h0]; norm_num
    · have hx1' : x < 1 := lt_of_not_ge hx1
      have hnn : 0 ≤ deriv Real.smoothTransition x := by
        rw [smoothTransition_deriv_eq hx0' hx1']; positivity
      rw [abs_of_nonneg hnn]
      by_cases h14 : x ≤ 1 / 4
      · exact smoothTransition_deriv_le_quarter hx0' h14
      · by_cases h34 : 3 / 4 ≤ x
        · rw [← smoothTransition_deriv_symm (by linarith) (by linarith)]
          exact smoothTransition_deriv_le_quarter (by linarith) (by linarith)
        · have h14' : 1 / 4 < x := lt_of_not_ge h14
          have h34' : x < 3 / 4 := lt_of_not_ge h34
          rw [smoothTransition_deriv_eq hx0' hx1']
          have h1 : Real.exp (-x⁻¹) * Real.exp (-(1 - x)⁻¹) /
              (Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹)) ^ 2 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg (Real.exp (-x⁻¹) - Real.exp (-(1 - x)⁻¹))]
          have h2 : x⁻¹ ≤ 4 := by rw [inv_le_comm₀ hx0' (by norm_num)]; linarith
          have h3 : (1 - x)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          have h4 : x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 ≤ 32 := by
            nlinarith [inv_nonneg.mpr hx0'.le, inv_nonneg.mpr (sub_pos.mpr hx1').le]
          nlinarith

end Kontorovich.ApollonianLocalGlobal
