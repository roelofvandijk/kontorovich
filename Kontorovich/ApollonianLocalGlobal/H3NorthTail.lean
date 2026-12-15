module
public import Kontorovich.ApollonianLocalGlobal.H3NorthPeriod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sullivan §5, exterior part above the north cusp. The boundary support
lies in the strip 0 ≤ Im w ≤ 2. Compare the kernel at transverse coordinate
yt with its value at height y max(1, |t|/4) above the real axis. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_north_distance {y t u : ℝ} (hy : 1 ≤ y) (hu : |u| ≤ 2) :
    (y * max 1 (|t| / 4)) ^ 2 ≤ (y*t-u)^2 + y^2 := by
  rcases le_total (|t| / 4) 1 with h|h
  · rw [max_eq_left h, mul_one]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_right h]
  have ht : 4 ≤ |y*t| := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hy)]
    exact le_trans (by linarith : 4 ≤ |t|) (le_mul_of_one_le_left (abs_nonneg _) hy)
  have he : |y*t| ≤ |y*t-u| + |u| := by simpa using abs_add_le (y*t-u) u
  have hf : y * (|t|/4) ≤ |y*t-u| := by
    rw [← mul_div_assoc, ← abs_of_pos (zero_lt_one.trans_le hy), ← abs_mul]
    (simp; grind only [= abs.eq_1, = abs_mul, = max_def])
  have hp := pow_le_pow_left₀ (by positivity) hf 2
  rw [sq_abs] at hp
  exact hp.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem h3_north_term {δ y t u a : ℝ} (hd : 1 < δ) (hy : 1 ≤ y) (hu : |u| ≤ 2) :
    let c := max 1 (|t|/4)
    c * psL2CuspTerm δ y (a^2 + (y*t-u)^2) ≤ (2:ℝ)^δ * psL2CuspTerm δ (y*c) (a^2 + (y*t-u)^2) := by
  intro c
  have hc : 1 ≤ c := le_max_left _ _
  have hp := zero_lt_one.trans_le hy
  have hcp := zero_lt_one.trans_le hc
  have hdist : a^2 + (y*c)^2 ≤ a^2 + (y*t-u)^2 + y^2 := by
    linarith [show (y*c)^2 ≤ (y*t-u)^2 + y^2 from h3_north_distance hy hu]
  unfold psL2CuspTerm
  have hc' : c ≤ c ^ δ := by simpa using Real.rpow_le_rpow_of_exponent_le hc hd.le
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← Real.mul_rpow hcp.le (by positivity), ← mul_div_assoc, mul_comm c y]
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ← mul_div_assoc]
  apply Real.rpow_le_rpow (by positivity) _ (zero_lt_one.trans hd).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : a^2 + (y*t-u)^2 + (y*c)^2 ≤ 2 * (a^2 + (y*t-u)^2 + y^2) := by
    linarith [sq_nonneg a, sq_nonneg y]
  linarith only [mul_le_mul_of_nonneg_left he (mul_pos hp hcp).le]

theorem h3_north_tail {δ y t : ℝ} (hd : 1 < δ) (hy : 1 ≤ y)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (hb : ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ 2)
    (w : ℂ) (hw : w.im = y*t) :
    let c := max 1 (|t|/4)
    c * psPoissonIntegral δ ν (w,y) ≤ (2:ℝ)^δ * psPoissonIntegral δ ν (w,y*c) := by
  intro c
  have hc : 1 ≤ c := le_max_left _ _
  have hp := zero_lt_one.trans_le hy
  have hcp := zero_lt_one.trans_le hc
  let μ := psL2CuspMeasure δ ν
  let F (z : ℝ) (x : ℝ × ℝ) := psL2CuspTerm δ z ((w.re - x.1)^2 + (w.im - x.2)^2)
  have he (z : ℝ) (hz : 0 < z) : psPoissonIntegral δ ν (w,z) = ∫ x, F z x ∂μ :=
    ps_l2_cusp_poisson_representation δ ν hn (z := (w,z)) hz
  have hi (z : ℝ) (hz : 0 < z) : Integrable (F z) μ := by
    by_contra h
    exact (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) (z := (w,z)) hz).ne'
      ((he z hz).trans (integral_undef h))
  rw [he y hp, he _ (mul_pos hp hcp), ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((hi _ hp).const_mul _) ((hi _ (mul_pos hp hcp)).const_mul _)
  filter_upwards [hb] with x hx
  unfold F
  rw [hw]
  exact h3_north_term (a := w.re - x.1) (t := t) hd hy hx

end Kontorovich.ApollonianLocalGlobal
