module

public import Kontorovich.ApollonianLocalGlobal.Multiplier
public import Kontorovich.ApollonianLocalGlobal.SincMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The coefficient of one centered triangular arc.
Adapted from S. McColm's MIT-0 FordTentSeries.lean in smccolm/Lean,
commit 572877c0984474622f30d1e799fe5eeb6f3c41b6, under the Gafni–Tao
extension. The period is 1 and the coefficient uses the existing real kernel.
-/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle CircleMethod MeasureTheory

/-- The centered periodic tent of height 1 and radius `W.width`. -/
def tentSignal (W : Window) : Signal :=
  ⟨fun x => ((max 0 (1 - ‖x‖ / W.width) : ℝ) : ℂ), by fun_prop⟩

@[simp] theorem tentSignal_apply (W : Window) (x : AddCircle (1 : ℝ)) :
    tentSignal W x = ((max 0 (1 - ‖x‖ / W.width) : ℝ) : ℂ) := rfl

private theorem integral_linear_tent_cos {w a : ℝ} (hw : w ≠ 0) (ha : a ≠ 0) :
    (∫ x in (0 : ℝ)..w, (1 - x / w) * Real.cos (a * x)) =
      (1 - Real.cos (a * w)) / (w * a ^ 2) := by
  let F : ℝ → ℝ := fun x =>
    (1 - x / w) * Real.sin (a * x) / a - Real.cos (a * x) / (w * a ^ 2)
  have hF (x : ℝ) : HasDerivAt F ((1 - x / w) * Real.cos (a * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => 1 - y / w) (-1 / w) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const w)
      change HasDerivAt (fun y : ℝ => 1 - y / w) (0 - 1 / w) x at h
      simpa only [zero_sub, neg_div] using h
    have harg : HasDerivAt (fun y : ℝ => a * y) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (a * y)) (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin (a * x)).comp x harg
    have hcos : HasDerivAt (fun y : ℝ => Real.cos (a * y)) (-Real.sin (a * x) * a) x :=
      (Real.hasDerivAt_cos (a * x)).comp x harg
    dsimp [F]
    convert ((hlin.mul hsin).div_const a).sub (hcos.div_const (w * a ^ 2)) using 1
    field_simp [hw, ha]
    ring
  rw [intervalIntegral.integral_deriv_eq_sub' F
    (funext fun x => (hF x).deriv) (fun x _ => (hF x).differentiableAt)]
  · dsimp [F]
    simp [hw]
    field_simp [hw, ha]
    ring
  · fun_prop

private theorem stdExp_pair_eq_cos (x : ℝ) :
    stdExp x + stdExp (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  rw [stdExp_def, stdExp_def]
  have hpos : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hneg : 2 * (Real.pi : ℂ) * Complex.I * ((-x : ℝ) : ℂ) =
      ((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hpos, hneg, Complex.exp_mul_I, Complex.exp_mul_I]
  apply Complex.ext <;> simp <;> ring

private theorem integral_tent_character_eq_cos {w : ℝ} (hw : 0 < w) (k : ℤ) :
    (∫ x in -w..w, ((1 - |x| / w : ℝ) : ℂ) * stdExp (-((k : ℝ) * x))) =
      ((2 * ∫ x in (0 : ℝ)..w,
        (1 - x / w) * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun x => ((1 - |x| / w : ℝ) : ℂ) * stdExp (-((k : ℝ) * x))
  have hchar : Continuous stdExp := by
    rw [funext stdExp_def]
    fun_prop
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hf (a b : ℝ) : IntervalIntegrable f volume a b := hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-w) 0) (hf 0 w)]
  have hneg : (∫ x in (0 : ℝ)..w, f (-x)) = ∫ x in -w..0, f x := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hfneg : IntervalIntegrable (fun x : ℝ => f (-x)) volume 0 w :=
    (hcont.comp continuous_neg).intervalIntegrable 0 w
  rw [← hneg, ← intervalIntegral.integral_add hfneg (hf 0 w)]
  calc
    (∫ x in (0 : ℝ)..w, f (-x) + f x) =
        ∫ x in (0 : ℝ)..w,
          ((2 * ((1 - x / w) * Real.cos (2 * Real.pi * (k : ℝ) * x)) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx0 : 0 ≤ x := ((Set.uIcc_of_le hw.le) ▸ hx).1
      simp only [f, abs_neg, abs_of_nonneg hx0]
      rw [show -((k : ℝ) * -x) = (k : ℝ) * x by ring, ← mul_add, stdExp_pair_eq_cos]
      push_cast
      ring
    _ = ((∫ x in (0 : ℝ)..w,
        2 * ((1 - x / w) * Real.cos (2 * Real.pi * (k : ℝ) * x)) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    _ = _ := by rw [intervalIntegral.integral_const_mul]

private theorem integral_tent_character (W : Window) (k : ℤ) :
    (∫ x in -W.width..W.width,
      ((1 - |x| / W.width : ℝ) : ℂ) * stdExp (-((k : ℝ) * x))) = (realKernel W k : ℂ) := by
  rw [integral_tent_character_eq_cos W.width_pos]
  let w := W.width
  have hw : w ≠ 0 := W.width_pos.ne'
  by_cases hk : k = 0
  · subst k
    have hzero : realKernel W 0 = W.width := by simp [realKernel]
    rw [hzero]
    simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
    have hlinear : (∫ x in (0 : ℝ)..w, (1 - x / w)) = w / 2 := by
      let F (x : ℝ) := x - x * x / (2 * w)
      have hF (x : ℝ) : HasDerivAt F (1 - x / w) x := by
        have hid := hasDerivAt_id x
        have h := hid.sub ((hid.mul hid).div_const (2 * w))
        change HasDerivAt F (1 - (1 * x + x * 1) / (2 * w)) x at h
        convert h using 1
        field_simp [hw]; ring
      rw [intervalIntegral.integral_deriv_eq_sub' F
        (funext fun x => (hF x).deriv) (fun x _ => (hF x).differentiableAt)]
      · dsimp [F]
        field_simp [hw]
        ring
      · fun_prop
    change ((2 * ∫ x in (0 : ℝ)..w, (1 - x / w) : ℝ) : ℂ) = (w : ℂ)
    rw [hlinear]
    norm_cast
    ring
  · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have ha : 2 * Real.pi * (k : ℝ) ≠ 0 := by positivity
    rw [integral_linear_tent_cos hw ha]
    rw [show 2 * Real.pi * (k : ℝ) * w = 2 * (Real.pi * w * (k : ℝ)) by ring]
    have htrig : 1 - Real.cos (2 * (Real.pi * w * (k : ℝ))) =
        2 * Real.sin (Real.pi * w * (k : ℝ)) ^ 2 := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * w * (k : ℝ))]
    rw [htrig]
    simp only [realKernel, ite_eq_right hk]
    change ((2 * (2 * Real.sin (Real.pi * w * (k : ℝ)) ^ 2 /
      (w * (2 * Real.pi * (k : ℝ)) ^ 2)) : ℝ) : ℂ) =
      ((w * (Real.sin (Real.pi * w * (k : ℝ)) / (Real.pi * w * (k : ℝ))) ^ 2 : ℝ) : ℂ)
    norm_cast
    field_simp [Real.pi_ne_zero, hw, hkR]

private theorem fourier_neg_coe_eq_stdExp (k : ℤ) (x : ℝ) :
    @fourier (1 : ℝ) (-k) (x : AddCircle (1 : ℝ)) = stdExp (-((k : ℝ) * x)) := by
  rw [fourier_coe_apply]
  rw [stdExp_def]
  congr 1
  push_cast
  ring

/-- The exact centered tent coefficient, including the zero frequency. -/
theorem fourierCoeff_tentSignal (W : Window) (hw : W.width ≤ 1 / 2) (k : ℤ) :
    fourierCoeff (⇑(tentSignal W)) k = (realKernel W k : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral (tentSignal W) k (-1 / 2)]
  rw [show (1 / (1 : ℝ)) = 1 by norm_num, one_smul,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  let w := W.width
  have hwpos : 0 < w := W.width_pos
  let f : ℝ → ℂ := fun x => ((max 0 (1 - |x| / w) : ℝ) : ℂ) * stdExp (-((k : ℝ) * x))
  have hsupport : Function.support f ⊆ Set.Ioc (-w) w := by
    intro x hx
    have hmax : max 0 (1 - |x| / w) ≠ 0 := by
      intro hn
      exact hx (by simp [f, hn])
    have hp : 0 < 1 - |x| / w := by
      by_contra! h
      exact hmax (max_eq_left h)
    have habs : |x| < w := (div_lt_one hwpos).mp (by linarith)
    exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
  have hlarge : (∫ x in (-1 / 2 : ℝ)..1 / 2, f x) = ∫ x : ℝ, f x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    obtain ⟨hlo, hhi⟩ := hsupport hx
    exact ⟨by linarith, by linarith⟩
  calc
    (∫ x in (-1 / 2 : ℝ)..1 / 2, @fourier (1 : ℝ) (-k) x • tentSignal W x) =
        ∫ x in (-1 / 2 : ℝ)..1 / 2, f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx' : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        simpa only [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] using hx
      have hxabs : |x| ≤ (1 : ℝ) / 2 := abs_le.mpr ⟨by linarith [hx'.1], hx'.2⟩
      have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
        (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2 (by simpa using hxabs)
      simp only [tentSignal_apply, fourier_neg_coe_eq_stdExp, smul_eq_mul, hnorm, f, w]
      ring
    _ = ∫ x in -w..w, f x := hlarge.trans
      (intervalIntegral.integral_eq_integral_of_support_subset hsupport).symm
    _ = ∫ x in -w..w, ((1 - |x| / w : ℝ) : ℂ) * stdExp (-((k : ℝ) * x)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hle : -w ≤ w := by linarith
      have hx' : x ∈ Set.Icc (-w) w := (Set.uIcc_of_le hle) ▸ hx
      have habs : |x| ≤ w := abs_le.mpr hx'
      have hlinear : 0 ≤ 1 - |x| / w := sub_nonneg.mpr ((div_le_one hwpos).mpr habs)
      dsimp only [f]
      rw [max_eq_right hlinear]
    _ = _ := integral_tent_character W k

end Kontorovich.ApollonianLocalGlobal
