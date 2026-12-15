module
public import Kontorovich.ApollonianLocalGlobal.SpinDiagonal

/-! BK (5.22)–(5.23). Extract the rank-one term uniformly in the twist. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinLeading (X P Q : BisectorMatrix) := (Q * X).trace • P

theorem spin_unitary_norm (U : BisectorMatrix) (h : Uᴴ*U = 1) : ‖U‖ ≤ 2 := by
  have he : ‖U‖^2 = (Uᴴ*U).trace.re := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp only [Real.rpow_two,← Complex.normSq_eq_norm_sq]
    norm_num [Matrix.trace_fin_two, Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.add_re, Complex.mul_re,Complex.normSq_apply]
    ring
  rw [h] at he
  have ht : ((1 : BisectorMatrix).trace).re = 2 := by norm_num [Matrix.trace_fin_two]
  nlinarith

private theorem spin_leading_trace (V X : BisectorMatrix) :
    (spinProjector V * X).trace = (Vᴴ*X*V) 0 0 := by
  unfold spinProjector
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  simp [spinPole]
  ring

theorem spin_cartan_remainder (t q : ℝ) (ht : 0 ≤ t) (U V X : BisectorMatrix)
    (hu : Uᴴ*U = 1) (hv : Vᴴ*V = 1) :
    let G := U * bisectorCartanDiagonal t * bisectorTwistDiagonal q * Vᴴ
    let H := Real.exp (t/2)^2 + Real.exp (-t/2)^2
    ‖G*X*Gᴴ - (H:ℂ) • spinLeading X (spinProjector U) (spinProjector V)‖ ≤ 32*‖X‖ := by
  intro G H
  let M := bisectorCartanDiagonal t * bisectorTwistDiagonal q
  let W := Vᴴ*X*V
  let E := M*W*Mᴴ - (H:ℂ) • (W 0 0 • spinPole)
  have he : G*X*Gᴴ - (H:ℂ) • spinLeading X (spinProjector U) (spinProjector V) =
      U*E*Uᴴ := by
    unfold spinLeading
    rw [spin_leading_trace]
    unfold E G M W spinProjector
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
  have hU := spin_unitary_norm U hu
  have hV := spin_unitary_norm V hv
  have hw : ‖W‖ ≤ 4*‖X‖ := by
    refine (Matrix.frobenius_norm_mul _ _).trans ((mul_le_mul
      ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
        (show ‖Vᴴ‖ ≤ 2 by rwa [Matrix.frobenius_norm_conjTranspose]) (norm_nonneg X)))
      hV (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hd : ‖E‖ ≤ 2*(4*‖X‖) := (spin_diagonal_remainder t q ht W).trans
    (mul_le_mul_of_nonneg_left hw (by norm_num))
  rw [he]
  have hu' : ‖Uᴴ‖ ≤ 2 := by rwa [Matrix.frobenius_norm_conjTranspose]
  exact (Matrix.frobenius_norm_mul _ _).trans ((mul_le_mul
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hU hd (norm_nonneg _) (by norm_num)))
    hu' (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Kontorovich.ApollonianLocalGlobal
