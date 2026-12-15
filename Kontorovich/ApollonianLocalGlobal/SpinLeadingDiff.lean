module
public import Kontorovich.ApollonianLocalGlobal.SpinLeading

/-! BK (5.22)–(5.23). Extract the rank-one term uniformly in the twist. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

theorem spin_trace_product_le (Q X : BisectorMatrix) :
    ‖(Q*X).trace‖ ≤ 2*‖Q‖*‖X‖ := by
  rw [Matrix.trace_fin_two]
  exact (norm_add_le _ _).trans ((add_le_add
    ((Matrix.norm_apply_le_frobenius_norm _ _ _).trans (Matrix.frobenius_norm_mul _ _))
    ((Matrix.norm_apply_le_frobenius_norm _ _ _).trans (Matrix.frobenius_norm_mul _ _))).trans_eq
      (by ring))

theorem spin_leading_diff (X P Q P' Q' : BisectorMatrix) (r : ℝ) (hr : 0 < r)
    (hp : ‖P'‖ ≤ 4) (hq : ‖Q‖ ≤ 4) (hd : ‖P-P'‖ ≤ 8*r) (hd' : ‖Q-Q'‖ ≤ 8*r) :
    ‖spinLeading X P Q - spinLeading X P' Q'‖ ≤ 128*r*‖X‖ := by
  have he : spinLeading X P Q - spinLeading X P' Q' =
      (Q*X).trace • (P-P') + ((Q-Q')*X).trace • P' := by
    unfold spinLeading
    rw [sub_mul,Matrix.trace_sub,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have h₁ := (spin_trace_product_le Q X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  have h₂ := (spin_trace_product_le (Q-Q') X).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
  exact (add_le_add (mul_le_mul h₁ hd (norm_nonneg _) (by positivity))
    (mul_le_mul h₂ hp (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem spin_matrix_cross (X A B P Q : BisectorMatrix) (G U Y r : ℝ)
    (hg : 0 ≤ G) (hu : 0 ≤ U) (hy : 0 < Y) (_hr : 0 < r) (hg' : G ≤ 4*Y) (hu' : U ≤ 4*Y)
    (ha : ‖A - (G:ℂ) • P‖ ≤ 32*‖X‖) (hb : ‖B - (U:ℂ) • Q‖ ≤ 32*‖X‖)
    (hd : ‖P-Q‖ ≤ 128*r*‖X‖) :
    ‖(U:ℂ) • A - (G:ℂ) • B‖ ≤ (256*Y + 2048*r*Y^2)*‖X‖ := by
  have he : (U:ℂ) • A - (G:ℂ) • B =
      ((U:ℂ) • (A - (G:ℂ) • P) - (G:ℂ) • (B - (U:ℂ) • Q)) +
        ((U:ℂ)*(G:ℂ)) • (P-Q) := by
    simp only [smul_sub,smul_smul,mul_comm (G:ℂ) (U:ℂ)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul,norm_smul,norm_smul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hg,abs_of_nonneg hu]
  exact (add_le_add (add_le_add (mul_le_mul hu' ha (norm_nonneg _) (by positivity))
    (mul_le_mul hg' hb (norm_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul hu' hg' hg (by positivity)) hd (norm_nonneg _) (by positivity))).trans_eq
      (by ring)

end Kontorovich.ApollonianLocalGlobal
