module
public import Kontorovich.ApollonianLocalGlobal.SpinDirectionForm
public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Kontorovich.ApollonianLocalGlobal.SpinPhaseBox

/-! BK (5.23). Freeze the leading form at the centers of the two caps. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix.Norms.Frobenius Matrix

def spinInnerQuad (s : Seed) (a : bkAppendixGroup) (x y : BisectorSphere) : RealQuad :=
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  decodeSpin (bisectorHyperbolicAction (spinEmbed a) (spinLeading X (spinLine x) (spinLine y)))

theorem spin_inner_quad_approx (A : BisectorCartan) (s : Seed) (a : bkAppendixGroup)
    (x y : BisectorSphere) {r : ℝ} (hr : 0 < r) (g : BisectorSL2)
    (hg : 2 < bisectorFrobeniusSq g) (hx : dist (A.left g) x ≤ 2*r)
    (hy : dist (A.right g) y ≤ 2*r) (i : Fin 4) :
    |spinQuad s.bend (spinEmbed a * g) i - bisectorFrobeniusSq g * spinInnerQuad s a x y i| ≤
      spinBendScale s a * (32 + 128*r*bisectorFrobeniusSq g) := by
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  let H := bisectorFrobeniusSq g
  let P := spinLeading X (spinLine x) (spinLine y)
  let D := bisectorHyperbolicAction g X - (H:ℂ) • P
  let q := spinEmbed a
  let W := bisectorHyperbolicAction q D
  have hH : 0 ≤ H := by change 0 ≤ bisectorFrobeniusSq g; linarith
  have hcap (u v : BisectorSphere) (h : dist u v ≤ 2*r) :
      ‖spinLine u - spinLine v‖ ≤ 8*r := (spinLine_sub_norm_le u v).trans (by linarith)
  have hp : ‖spinDirectionForm A X g - P‖ ≤ 128*r*‖X‖ :=
    spin_leading_diff _ _ _ _ _ _ hr (spinLine_norm_le _) (spinLine_norm_le _)
      (hcap _ _ hx) (hcap _ _ hy)
  have hd : ‖D‖ ≤ (32 + 128*r*H)*‖X‖ := by
    have he : D =
        (bisectorHyperbolicAction g X - (H:ℂ) • spinDirectionForm A X g) +
          (H:ℂ) • (spinDirectionForm A X g - P) := by
      unfold D
      rw [smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
    exact (add_le_add (spin_direction_error A X g hg)
      (mul_le_mul_of_nonneg_left hp hH)).trans_eq (by ring)
  have ha : bisectorHyperbolicAction (q*g) X =
      bisectorHyperbolicAction q (bisectorHyperbolicAction g X) := by
    simp only [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hw : W = bisectorHyperbolicAction (q*g) X - (H:ℂ) • bisectorHyperbolicAction q P := by
    rw [ha]
    simp only [W, D, bisectorHyperbolicAction, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdecode (M N : BisectorMatrix) :
      decodeSpin (M - (H:ℂ) • N) i = decodeSpin M i - H * decodeSpin N i := by
    fin_cases i <;>
      simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] <;> ring
  have hr' (j k) : |(W j k).re| ≤ ‖W‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm W j k)
  have hi : |(W 0 1).im| ≤ ‖W‖ :=
    (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm W 0 1)
  have hdec : |decodeSpin W i| ≤ 4 * ‖W‖ := by
    have h₀₀ := abs_le.mp (hr' 0 0)
    have h₁₁ := abs_le.mp (hr' 1 1)
    have h₀₁ := abs_le.mp (hr' 0 1)
    have hIm := abs_le.mp hi
    fin_cases i <;>
      simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h₀₀.1, h₀₀.2, h₁₁.1, h₁₁.2, h₀₁.1, h₀₁.2, hIm.1, hIm.2]
  have hn : ‖W‖ ≤ (‖q.val‖*‖D‖)*‖q.val‖ := by
    unfold W bisectorHyperbolicAction
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
  have hsq : ‖q.val‖^2 = bisectorFrobeniusSq q := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
  change |decodeSpin (bisectorHyperbolicAction (q*g) X) i -
    H * decodeSpin (bisectorHyperbolicAction q P) i| ≤ _
  rw [← hdecode, ← hw]
  calc
    _ ≤ 4 * ‖W‖ := hdec
    _ ≤ 4 * ((‖q.val‖ * ((32 + 128*r*H)*‖X‖))*‖q.val‖) :=
      mul_le_mul_of_nonneg_left
        (hn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
          (norm_nonneg _))) (by norm_num)
    _ = _ := by
      unfold spinBendScale
      change _ = (4*‖X‖*bisectorFrobeniusSq q)*(32 + 128*r*H)
      rw [← hsq]
      ring

theorem spin_inner_value_approx (A : BisectorCartan) (s : Seed) (a : bkAppendixGroup)
    (x y : BisectorSphere) {r : ℝ} (hr : 0 < r) (g : BisectorSL2)
    (hg : 2 < bisectorFrobeniusSq g) (hx : dist (A.left g) x ≤ 2*r)
    (hy : dist (A.right g) y ≤ 2*r) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ) :
    |spinCellValue s σ p (spinEmbed a * g) -
        bisectorFrobeniusSq g * linearValue (2*(p.1:ℝ)) p.2 (spinInnerQuad s a x y ∘ σ)| ≤
      (2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1) *
        (spinBendScale s a * (32 + 128*r*bisectorFrobeniusSq g)) := by
  let H := bisectorFrobeniusSq g
  let v := spinInnerQuad s a x y ∘ σ
  have he : linearValue (2*(p.1:ℝ)) p.2 (fun i => H*v i) =
      H * linearValue (2*(p.1:ℝ)) p.2 v := by
    unfold linearValue
    ring
  unfold spinCellValue
  change |linearValue (2*(p.1:ℝ)) p.2 (spinQuad s.bend (spinEmbed a*g) ∘ σ) -
    H * linearValue (2*(p.1:ℝ)) p.2 v| ≤ _
  rw [← he]
  exact spin_linear_diff _ _ (by positivity) (by positivity) _ _
    (fun i => spin_inner_quad_approx A s a x y hr g hg hx hy (σ i))

end Kontorovich.ApollonianLocalGlobal
