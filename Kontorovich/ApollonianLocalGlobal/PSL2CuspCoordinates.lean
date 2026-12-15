module

public import Kontorovich.ApollonianLocalGlobal.PSL2Cusp
public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The finite boundary coordinates for the Poisson estimate in Sullivan
(1984), §5, with the parabolic fixed point placed at infinity. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped ENNReal

@[expose] def psL2BoundaryPlane (v : BisectorSphere) : ℝ × ℝ :=
  (v.val 0 / (1 - v.val 2), v.val 1 / (1 - v.val 2))

@[expose] def psL2CuspWeight (δ : ℝ) (v : BisectorSphere) : ℝ :=
  Real.exp (δ * Real.log (2 / (1 - v.val 2)))

@[expose] def psL2CuspMeasure (δ : ℝ) (ν : Measure BisectorSphere) : Measure (ℝ × ℝ) :=
  Measure.map psL2BoundaryPlane (ν.withDensity (fun v => ENNReal.ofReal (psL2CuspWeight δ v)))

private theorem ps_l2_cusp_denom (v : BisectorSphere) (hv : v.val 2 < 1)
    (z : BKH3Coordinates) :
    psQ z v.val = (1 - v.val 2) / 2 *
      ((z.1.re - (psL2BoundaryPlane v).1) ^ 2 +
        (z.1.im - (psL2BoundaryPlane v).2) ^ 2 + z.2 ^ 2) := by
  have hn : ‖v.val‖ = 1 := by
    have h : dist v.val 0 = 1 := v.property
    rwa [dist_zero_right] at h
  have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
  rw [hn, Fin.sum_univ_three] at hs
  simp only [one_pow, Real.norm_eq_abs, sq_abs] at hs
  let w := 1 - v.val 2
  let x := (psL2BoundaryPlane v).1
  let y := (psL2BoundaryPlane v).2
  have hw : w ≠ 0 := (sub_pos.mpr hv).ne'
  have hx : w * x = v.val 0 := by
    change w * (v.val 0 / w) = v.val 0
    field_simp [hw]
  have hy : w * y = v.val 1 := by
    change w * (v.val 1 / w) = v.val 1
    field_simp [hw]
  have hs₁ : v.val 0 ^ 2 + v.val 1 ^ 2 = w * (1 + v.val 2) := by
    dsimp [w]
    nlinarith
  have hnorm : w * (x ^ 2 + y ^ 2) = 1 + v.val 2 := by
    change w * ((v.val 0 / w) ^ 2 + (v.val 1 / w) ^ 2) = _
    rw [div_pow, div_pow, ← add_div, hs₁]
    field_simp [hw]
  have h₀ : psCoord 0 z = z.1.re := by norm_num [psCoord]
  have h₁ : psCoord 1 z = z.1.im := by norm_num [psCoord]
  rw [psQ, h₀, h₁]
  change w / 2 * (z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2) -
      v.val 0 * z.1.re - v.val 1 * z.1.im + (1 + v.val 2) / 2 =
    w / 2 * ((z.1.re - x) ^ 2 + (z.1.im - y) ^ 2 + z.2 ^ 2)
  linear_combination z.1.re * hx + z.1.im * hy - hnorm / 2

theorem ps_l2_cusp_coordinates_kernel (δ : ℝ) (v : BisectorSphere) (hv : v.val 2 < 1)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    psKernel δ z v.val = psL2CuspWeight δ v *
      psL2CuspTerm δ z.2 ((z.1.re - (psL2BoundaryPlane v).1) ^ 2 +
        (z.1.im - (psL2BoundaryPlane v).2) ^ 2) := by
  have hy : 0 < z.2 := hz
  have hw := sub_pos.mpr hv
  let T := (z.1.re - (psL2BoundaryPlane v).1) ^ 2 + (z.1.im - (psL2BoundaryPlane v).2) ^ 2
  have hT : 0 < T + z.2 ^ 2 := by dsimp [T]; positivity
  have he : z.2 / ((1 - v.val 2) / 2 * (T + z.2 ^ 2)) =
      (2 / (1 - v.val 2)) * (z.2 / (T + z.2 ^ 2)) := by
    field_simp [hw.ne', hT.ne']
  rw [ps_kernel_rpow δ v hz, ps_l2_cusp_denom v hv z]
  change (z.2 / ((1 - v.val 2) / 2 * (T + z.2 ^ 2))) ^ δ =
    psL2CuspWeight δ v * psL2CuspTerm δ z.2 T
  rw [he, Real.mul_rpow (by positivity) (div_pos hy hT).le, psL2CuspWeight, psL2CuspTerm,
    Real.rpow_def_of_pos (by positivity : 0 < 2 / (1 - v.val 2))]
  rw [mul_comm (Real.log _)]

/-- In the absence of an atom at infinity, the Poisson transform is the
finite-coordinate kernel integrated against the weighted boundary measure. -/
theorem ps_l2_cusp_poisson_representation (δ : ℝ) (ν : Measure BisectorSphere)
    (hν : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    psPoissonIntegral δ ν z =
      ∫ x : ℝ × ℝ, psL2CuspTerm δ z.2 ((z.1.re - x.1) ^ 2 + (z.1.im - x.2) ^ 2)
        ∂psL2CuspMeasure δ ν := by
  have hy : 0 < z.2 := hz
  have hplane : Measurable psL2BoundaryPlane := by unfold psL2BoundaryPlane; fun_prop
  have hw : Measurable (fun v => ENNReal.ofReal (psL2CuspWeight δ v)) := by
    unfold psL2CuspWeight
    have hv : Measurable (fun v : BisectorSphere => v.val 2) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp continuous_subtype_val.measurable
    exact ((measurable_const.mul (measurable_const.div (measurable_const.sub hv)).log).exp).ennreal_ofReal
  let F (x : ℝ × ℝ) := psL2CuspTerm δ z.2 ((z.1.re - x.1) ^ 2 + (z.1.im - x.2) ^ 2)
  have hbase : Continuous (fun x : ℝ × ℝ =>
      z.2 / ((z.1.re - x.1) ^ 2 + (z.1.im - x.2) ^ 2 + z.2 ^ 2)) :=
    continuous_const.div (by fun_prop) (fun _ => ne_of_gt (by positivity))
  have hF : Measurable F := by
    unfold F psL2CuspTerm
    exact (hbase.rpow_const (fun _ => Or.inl (ne_of_gt (by positivity)))).measurable
  change (∫ v : BisectorSphere, psKernel δ z v.val ∂ν) = ∫ x, F x ∂psL2CuspMeasure δ ν
  rw [psL2CuspMeasure, integral_map hplane.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hν] with v hv
  have hpos : 0 ≤ psL2CuspWeight δ v := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
  exact ps_l2_cusp_coordinates_kernel δ v hv hz

end Kontorovich.ApollonianLocalGlobal
