module
public import Kontorovich.ApollonianLocalGlobal.H3NorthIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sullivan §5 away from the limit set. On a vertical line separated from
the planar support, comparison with height one gives y^δ decay. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_vertical_poisson_bound {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (w : ℂ) {y : ℝ} (hy : 0 < y)
    {B : ℝ} (hB : 0 < B)
    (hsep : ∀ᵐ x ∂psL2CuspMeasure δ ν,
      let r := (w.re - x.1)^2 + (w.im - x.2)^2
      r + 1 ≤ B * (r + y^2)) :
    psPoissonIntegral δ ν (w,y) ≤ (B*y)^δ * psPoissonIntegral δ ν (w,1) := by
  let μ := psL2CuspMeasure δ ν
  let F (z : ℝ) (x : ℝ × ℝ) := psL2CuspTerm δ z ((w.re - x.1)^2 + (w.im - x.2)^2)
  have he (z : ℝ) (hz : 0 < z) : psPoissonIntegral δ ν (w,z) = ∫ x, F z x ∂μ :=
    ps_l2_cusp_poisson_representation δ ν hn (z := (w,z)) hz
  have hi (z : ℝ) (hz : 0 < z) : Integrable (F z) μ := by
    by_contra h
    exact (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) (z := (w,z)) hz).ne'
      ((he z hz).trans (integral_undef h))
  rw [he y hy, he 1 zero_lt_one, ← integral_const_mul]
  apply integral_mono_ae (hi _ hy) ((hi _ zero_lt_one).const_mul _)
  filter_upwards [hsep] with x hx
  unfold F psL2CuspTerm
  rw [← Real.mul_rpow (by positivity) (by positivity), one_pow, ← mul_div_assoc, mul_one]
  apply Real.rpow_le_rpow (by positivity) _ (zero_lt_one.trans hd).le
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm B y, mul_assoc]
  exact mul_le_mul_of_nonneg_left hx hy.le

theorem h3_vertical_l2 {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] {A : ℂ → ℝ} {S : Set ℂ}
    (hA : IntegrableOn (fun x => A x ^ 2) S)
    {D : Set BKH3Coordinates} (hD : MeasurableSet D)
    (hs : D ⊆ S ×ˢ Ioc (0:ℝ) 1)
    (hb : ∀ z ∈ D, psPoissonIntegral δ ν z ≤ A z.1 * z.2 ^ δ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2^3) D := by
  have ht : IntegrableOn (fun y : ℝ => y ^ (δ + δ - 3)) (Ioc (0:ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))
  have h : IntegrableOn (fun z : BKH3Coordinates => (A z.1)^2 * z.2^(δ+δ-3))
      (S ×ˢ Ioc (0:ℝ) 1) := by
    have H := Integrable.mul_prod hA ht
    rw [Measure.prod_restrict] at H
    exact H
  have hm := ps_poisson_measurable δ ν
  apply (h.mono_set hs).mono' ((hm.mul hm).div (measurable_snd.pow_const 3)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hD] with z hz
  have hy : 0 < z.2 := (hs hz).2.1
  have hp := ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) (z := z) hy
  rw [Real.norm_eq_abs]; erw [abs_of_pos (by positivity : 0 < psPoissonIntegral δ ν z *
    psPoissonIntegral δ ν z / z.2^3), ← pow_two]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le (hb z hz) 2) (by positivity)).trans_eq ?_
  rw [mul_pow, Real.rpow_sub hy, Real.rpow_add hy, show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast]
  ring

end Kontorovich.ApollonianLocalGlobal
