module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
public import Kontorovich.ApollonianLocalGlobal.SpinRadialMoment
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp

/-! Frobenius sublevels in upper half-space coordinates. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

theorem spin_origin_height (g : BKSpinGroup) :
    bisectorFrobeniusSq g = h3Height (bkH3Act g (0,1)) := by
  have hz : ((0,1) : BKH3Coordinates) ∈ bkH3 := by
    change (0 : ℝ) < 1
    norm_num
  have h₀ : h3Chart (0,1) = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  rw [h3Height_eq_chart_trace, h3Chart_action g hz, h₀]
  simp only [bisectorHyperbolicAction, mul_one, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, bisectorFrobeniusSq,
    Complex.add_re, Complex.mul_re, Complex.normSq_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

def spinSimilarity (z : ℂ) (t : ℝ) (ht : 0 < t) : BKSpinGroup := by
  refine Matrix.SpecialLinearGroup.mk
    !![((Real.sqrt t : ℝ) : ℂ), z/(Real.sqrt t : ℂ);
      0, 1/(Real.sqrt t : ℂ)] ?_
  have h : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ht).ne'
  simp [Matrix.det_fin_two_of, h]

theorem spinSimilarity_act (z : ℂ) (t : ℝ) (ht : 0 < t) (w : BKH3Coordinates) :
    bkH3Act (spinSimilarity z t ht) w = (z + (t : ℂ)*w.1, t*w.2) := by
  let s : ℂ := (Real.sqrt t : ℂ)
  have hrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs : s ≠ 0 := by
    change (Real.sqrt t : ℂ) ≠ 0
    exact_mod_cast hrt.ne'
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hs2 : s^2 = (t : ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt ht.le
  have hnorm : ‖(1/s : ℂ)‖^2 = 1/t := by
    rw [norm_div, norm_one]
    change (1 / ‖(Real.sqrt t : ℂ)‖)^2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrt, div_pow, one_pow, Real.sq_sqrt ht.le]
  have hconj : star (1/s : ℂ) = 1/s := by simp [s]
  let b := (0 : ℂ)*w.1 + 1/s
  let d := ‖b‖^2 + ‖(0 : ℂ)‖^2*w.2^2
  change (((s*w.1 + z/s) * star b + s*star (0 : ℂ)*(w.2 : ℂ)^2)/(d : ℂ), w.2/d) = _
  have hb : b = 1/s := by simp [b]
  have hd : d = 1/t := by
    simpa only [d, hb, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] using hnorm
  rw [hb, hd, hconj]
  simp only [star_zero, mul_zero, zero_mul, add_zero]
  congr 1
  · push_cast
    field_simp
    rw [← hs2]
    ring
  · field_simp

theorem spin_ball_translate (g : BKSpinGroup) (z : ℂ) (t : ℝ) (ht : 0 < t)
    (hlo : t ≤ (bkH3Act g (0,1)).2) (hhi : (bkH3Act g (0,1)).2 ≤ 2*t)
    (hd : ‖(bkH3Act g (0,1)).1-z‖ ≤ 2*t) :
    bisectorFrobeniusSq ((spinSimilarity z t ht)⁻¹*g) ≤ 10 := by
  have hz : ((0,1) : BKH3Coordinates) ∈ bkH3 := by
    change (0 : ℝ) < 1
    norm_num
  let s := spinSimilarity z t ht
  let w := bkH3Act (s⁻¹*g) (0,1)
  let v := bkH3Act g (0,1)
  have hv : bkH3Act s w = v := by
    dsimp only [w,v]
    rw [← bkH3Act_mul _ _ hz, mul_inv_cancel_left]
  have he : (z + (t : ℂ)*w.1, t*w.2) = v := (spinSimilarity_act z t ht w).symm.trans hv
  have hx : z + (t : ℂ)*w.1 = v.1 := congrArg Prod.fst he
  have hy : t*w.2 = v.2 := congrArg Prod.snd he
  have h1 : 1 ≤ w.2 := (mul_le_mul_iff_right₀ ht).mp (by simpa only [hy,mul_one] using hlo)
  have h2 : w.2 ≤ 2 := (mul_le_mul_iff_right₀ ht).mp (by simpa only [hy,mul_comm t 2] using hhi)
  have hnorm : ‖w.1‖ ≤ 2 := by
    have hh : (t : ℂ)*w.1 = v.1-z := by rw [← hx]; ring
    change ‖v.1-z‖ ≤ 2*t at hd
    rw [← hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_comm 2 t] at hd
    exact (mul_le_mul_iff_right₀ ht).mp hd
  rw [spin_origin_height]
  change h3Height w ≤ 10
  unfold h3Height
  rw [← add_div]
  refine (div_le_iff₀ (zero_lt_one.trans_le h1)).mpr ?_
  nlinarith only [h1, pow_le_pow_left₀ (norm_nonneg w.1) hnorm 2,
    pow_le_pow_left₀ (zero_le_one.trans h1) h2 2]

end Kontorovich.ApollonianLocalGlobal
