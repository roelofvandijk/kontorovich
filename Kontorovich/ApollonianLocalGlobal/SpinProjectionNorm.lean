module
public import Kontorovich.ApollonianLocalGlobal.SpinVariation

/-! Frobenius bounds for the rank-one projector associated to a sphere point. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix.Norms.Frobenius

def spinLine (x : BisectorSphere) : BisectorMatrix :=
  let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
  !![((1:ℂ)+v 2)/2, ((v 0:ℂ)+Complex.I*v 1)/2;
    ((v 0:ℂ)-Complex.I*v 1)/2, (1-(v 2:ℂ))/2]

private theorem spin_frob_sq (A : BisectorMatrix) :
    ‖A‖^2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Complex.normSq_eq_norm_sq]

theorem spinLine_sub_norm_le (x y : BisectorSphere) : ‖spinLine x - spinLine y‖ ≤ 4 * dist x y := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  change ‖spinLine x - spinLine y‖^2 ≤ (4 * dist x.val y.val)^2
  calc
    ‖spinLine x - spinLine y‖^2 = (dist x.val y.val)^2 / 2 := by
      rw [spin_frob_sq, PiLp.dist_sq_eq_of_L2]
      norm_num [spinLine, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sub_apply,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      dist_eq_norm, Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ _ := by nlinarith only [sq_nonneg (dist x.val y.val)]

theorem spinLine_norm_le (x : BisectorSphere) : ‖spinLine x‖ ≤ 4 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  have hx : dist x.val 0 = 1 := x.property
  have hn : ‖x.val‖ = 1 := (dist_zero_right _).symm.trans hx
  calc
    ‖spinLine x‖^2 = (1 + ‖x.val‖^2)/2 := by
      rw [spin_frob_sq, PiLp.norm_sq_eq_of_L2]
      norm_num [spinLine, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sub_apply,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      dist_eq_norm, Real.norm_eq_abs, sq_abs]
      ring
    _ ≤ _ := by norm_num [hn]

end Kontorovich.ApollonianLocalGlobal
