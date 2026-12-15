module
public import Kontorovich.ApollonianLocalGlobal.SpinVariation

/-! BK (5.22)–(5.23). Extract the rank-one term uniformly in the twist. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinPole : BisectorMatrix := !![1,0;0,0]

def spinProjector (U : BisectorMatrix) := U * spinPole * Uᴴ

theorem spin_matrix_bound (X : BisectorMatrix) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ i j, ‖X i j‖ ≤ D) : ‖X‖ ≤ 2*D := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [Real.rpow_two]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i j) 2))).trans_eq ?_
  simp
  ring

theorem spin_diagonal_remainder (t q : ℝ) (ht : 0 ≤ t) (W : BisectorMatrix) :
    let M := bisectorCartanDiagonal t * bisectorTwistDiagonal q
    let H := Real.exp (t/2)^2 + Real.exp (-t/2)^2
    ‖M * W * Mᴴ - (H:ℂ) • (W 0 0 • spinPole)‖ ≤ 2*‖W‖ := by
  intro M H
  let a := Real.exp (t/2)
  let b := Real.exp (-t/2)
  let z := Complex.exp ((2*Real.pi*q:ℝ)*Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hb : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hb₀ : 0 < b := Real.exp_pos _
  have hab : a*b = 1 := by unfold a b; rw [← Real.exp_add]; ring_nf; simp
  have ha : (a:ℂ)*b = 1 := by exact_mod_cast hab
  have hzz : z * star z = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have hm : M = !![(a:ℂ)*z,0;0,(b:ℂ)*star z] := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [M,a,b,z,bisectorCartanDiagonal,bisectorTwistDiagonal]
  have hh : (H:ℂ) = (a:ℂ)^2+(b:ℂ)^2 := by unfold H a b; push_cast; rfl
  have he : M * W * Mᴴ - (H:ℂ) • (W 0 0 • spinPole) =
      !![-(b:ℂ)^2 * W 0 0,z^2 * W 0 1; (star z)^2 * W 1 0,(b:ℂ)^2 * W 1 1] := by
    rw [hm,hh]
    ext i j : 2
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul] <;>
      simp [spinPole]
    · change z * (starRingEnd ℂ) z = 1 at hzz
      linear_combination (a:ℂ)^2 * W 0 0 * hzz
    · linear_combination z^2 * W 0 1 * ha
    · linear_combination ((starRingEnd ℂ) z)^2 * W 1 0 * ha
    · change z * (starRingEnd ℂ) z = 1 at hzz
      linear_combination (b:ℂ)^2 * W 1 1 * hzz
  rw [he]
  apply spin_matrix_bound _ _ (norm_nonneg _)
  have hb' : b^2 ≤ 1 := by nlinarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [norm_pow,hz]
  · exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans (Matrix.norm_apply_le_frobenius_norm W _ _)
  · exact Matrix.norm_apply_le_frobenius_norm W _ _
  · exact Matrix.norm_apply_le_frobenius_norm W _ _
  · exact (mul_le_of_le_one_left (norm_nonneg _) hb').trans (Matrix.norm_apply_le_frobenius_norm W _ _)

end Kontorovich.ApollonianLocalGlobal
