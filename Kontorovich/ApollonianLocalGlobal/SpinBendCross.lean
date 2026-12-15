module

public import Kontorovich.ApollonianLocalGlobal.SpinBendHeight
public import Kontorovich.ApollonianLocalGlobal.SpinChamber

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix.Norms.Frobenius Matrix

theorem spinCutBend_cross_le (s : Seed) (σ : Equiv.Perm (Fin 4))
    (a : bkAppendixGroup) (g u : BKSpinGroup) :
    let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
    let G := bisectorFrobeniusSq g
    let U := bisectorFrobeniusSq u
    let b := spinCutBend s σ a
    |b g * U - b u * G| ≤ 4 * bisectorFrobeniusSq (spinEmbed a) *
      ‖(U : ℂ) • bisectorHyperbolicAction g X -
        (G : ℂ) • bisectorHyperbolicAction u X‖ := by
  intro X G U b
  let D := (U : ℂ) • bisectorHyperbolicAction g X -
    (G : ℂ) • bisectorHyperbolicAction u X
  let W := bisectorHyperbolicAction (spinEmbed a) D
  have action_mul (q : BKSpinGroup) :
      bisectorHyperbolicAction (spinEmbed a * q) X =
        bisectorHyperbolicAction (spinEmbed a) (bisectorHyperbolicAction q X) := by
    simp only [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hW : W = (U : ℂ) • bisectorHyperbolicAction (spinEmbed a * g) X -
      (G : ℂ) • bisectorHyperbolicAction (spinEmbed a * u) X := by
    rw [action_mul, action_mul]
    simp only [W, D, bisectorHyperbolicAction, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have decode_cross (p q : ℝ) (M N : BisectorMatrix) (i : Fin 4) :
      decodeSpin ((p : ℂ) • M - (q : ℂ) • N) i =
        decodeSpin M i * p - decodeSpin N i * q := by
    fin_cases i <;>
      simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] <;> ring
  have hb : b g * U - b u * G = decodeSpin W (σ 0) := by
    rw [hW, decode_cross]
    rfl
  have hr (j k) : |(W j k).re| ≤ ‖W‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm W j k)
  have hi : |(W 0 1).im| ≤ ‖W‖ :=
    (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm W 0 1)
  have hdec : |decodeSpin W (σ 0)| ≤ 4 * ‖W‖ := by
    have h₀₀ := abs_le.mp (hr 0 0)
    have h₁₁ := abs_le.mp (hr 1 1)
    have h₀₁ := abs_le.mp (hr 0 1)
    have hIm := abs_le.mp hi
    generalize σ 0 = i
    fin_cases i <;>
      simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h₀₀.1, h₀₀.2, h₁₁.1, h₁₁.2, h₀₁.1, h₀₁.2, hIm.1, hIm.2]
  have hnorm : ‖W‖ ≤ (‖(spinEmbed a).val‖ * ‖D‖) * ‖(spinEmbed a).val‖ := by
    unfold W bisectorHyperbolicAction
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
  have hsq : ‖(spinEmbed a).val‖^2 = bisectorFrobeniusSq (spinEmbed a) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
  rw [hb]
  calc
    _ ≤ 4 * ‖W‖ := hdec
    _ ≤ 4 * ((‖(spinEmbed a).val‖ * ‖D‖) * ‖(spinEmbed a).val‖) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by
      rw [← hsq]
      change _ = 4 * ‖(spinEmbed a).val‖^2 * ‖D‖
      ring

end Kontorovich.ApollonianLocalGlobal
