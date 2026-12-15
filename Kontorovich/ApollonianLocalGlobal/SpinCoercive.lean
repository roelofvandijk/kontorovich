module

public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Compact trace sublevels for the concrete spin group on Hermitian
hyperbolic space. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def bisectorRowForm (X : BisectorMatrix) (x y : ℂ) : ℝ :=
  ((x * X 0 0 + y * X 1 0) * star x + (x * X 0 1 + y * X 1 1) * star y).re

private theorem bisectorRowForm_eq_square {X : BisectorMatrix} (hX : bisectorHyperbolicPoint X)
    (x y : ℂ) :
    (X 0 0).re * bisectorRowForm X x y =
      Complex.normSq ((((X 0 0).re : ℝ) : ℂ) * x + star (X 0 1) * y) + Complex.normSq y := by
  obtain ⟨hHerm, _, hd⟩ := hX
  have h₀ : (X 0 0).im = 0 := by
    have hh := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
    linarith
  have h₁ : (X 1 1).im = 0 := by
    have hh := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh
    linarith
  have hb : X 1 0 = star (X 0 1) :=
    (congrArg (fun M : BisectorMatrix => M 1 0) hHerm).symm
  have hdR : (X 0 0).re * (X 1 1).re -
      ((X 0 1).re * (X 0 1).re + (X 0 1).im * (X 0 1).im) = 1 := by
    rw [Matrix.det_fin_two, hb] at hd
    simpa [Complex.mul_re, Complex.star_def, h₀, h₁] using congrArg Complex.re hd
  simp only [bisectorRowForm, hb, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, h₀, h₁, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  linear_combination (y.re * y.re + y.im * y.im) * hdR

theorem bisectorRowForm_coercive {X : BisectorMatrix} (hX : bisectorHyperbolicPoint X)
    (x y : ℂ) :
    (X 0 0).re * (Complex.normSq x + Complex.normSq y) ≤
      (2 + 2 * Complex.normSq (X 0 1) + (X 0 0).re^2) * bisectorRowForm X x y := by
  let a := (X 0 0).re
  let b := X 0 1
  let z := (a : ℂ) * x + star b * y
  have ha : 0 < a := hX.2.1
  have hQ : a * bisectorRowForm X x y = Complex.normSq z + Complex.normSq y :=
    bisectorRowForm_eq_square hX x y
  have hn : Complex.normSq ((a : ℂ) * x) ≤ 2 * Complex.normSq z + 2 * Complex.normSq (star b * y) := by
    have hh : z - star b * y = (a : ℂ) * x := by simp [z]
    have hp := Complex.normSq_nonneg (z + star b * y)
    rw [← hh, Complex.normSq_sub]
    rw [Complex.normSq_add] at hp
    linarith
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj] at hn
  change a * (Complex.normSq x + Complex.normSq y) ≤
    (2 + 2 * Complex.normSq b + a^2) * bisectorRowForm X x y
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    _ = (a*a) * Complex.normSq x + (a*a) * Complex.normSq y := by ring
    _ ≤ (2 + 2 * Complex.normSq b + a^2) * (Complex.normSq z + Complex.normSq y) := by
      nlinarith only [hn, Complex.normSq_nonneg y,
        mul_nonneg (show 0 ≤ 2 * Complex.normSq b + a^2 from
          add_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg b)) (sq_nonneg a))
          (Complex.normSq_nonneg z)]
    _ = _ := by rw [← hQ]; ring

private theorem bisectorRowForm_nonneg {X : BisectorMatrix} (hX : bisectorHyperbolicPoint X) (x y : ℂ) :
    0 ≤ bisectorRowForm X x y := by
  apply (mul_le_mul_iff_right₀ hX.2.1).mp
  rw [mul_zero, bisectorRowForm_eq_square hX]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem bisectorHyperbolicAction_diagonal (g : BisectorSL2) (X : BisectorMatrix) (i : Fin 2) :
    ((bisectorHyperbolicAction g X) i i).re = bisectorRowForm X (g i 0) (g i 1) := by
  simp only [bisectorHyperbolicAction, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, bisectorRowForm]

private theorem bisectorHyperbolicAction_row_nonneg (g : BisectorSL2) {X : BisectorMatrix}
    (hX : bisectorHyperbolicPoint X) (i : Fin 2) :
    0 ≤ ((bisectorHyperbolicAction g X) i i).re := by
  rw [bisectorHyperbolicAction_diagonal]
  exact bisectorRowForm_nonneg hX _ _

theorem bisectorHyperbolicAction_point (g : BisectorSL2) {X : BisectorMatrix}
    (hX : bisectorHyperbolicPoint X) : bisectorHyperbolicPoint (bisectorHyperbolicAction g X) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [bisectorHyperbolicAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.1, Matrix.mul_assoc]
  · have hrow : 0 < Complex.normSq (g 0 0) + Complex.normSq (g 0 1) := by
      by_contra! hn
      have h₀ : g 0 0 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith only [hn, Complex.normSq_nonneg (g 0 1)]) (Complex.normSq_nonneg _))
      have h₁ : g 0 1 = 0 := Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith only [hn, Complex.normSq_nonneg (g 0 0)]) (Complex.normSq_nonneg _))
      have hd := g.det_coe
      rw [Matrix.det_fin_two] at hd
      change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
      simp [h₀, h₁] at hd
    rw [bisectorHyperbolicAction_diagonal]
    apply pos_of_mul_pos_right ((mul_pos hX.2.1 hrow).trans_le
      (bisectorRowForm_coercive hX (g 0 0) (g 0 1)))
    exact add_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) (sq_nonneg _)
  · simp only [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose,
      g.det_coe, hX.2.2, star_one, mul_one]

theorem spin_geometric_height_finite {X : BisectorMatrix} (hX : bisectorHyperbolicPoint X) (T : ℝ) :
    {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup 1 ∧
      ((bisectorHyperbolicAction g X) 0 0).re + ((bisectorHyperbolicAction g X) 1 1).re ≤ T}.Finite := by
  let a := (X 0 0).re
  let D := 2 + 2 * Complex.normSq (X 0 1) + a^2
  have ha : 0 < a := hX.2.1
  have hD : 0 ≤ D := add_nonneg (add_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))) (sq_nonneg _)
  refine (spin_height_finite 1 (D*T/a + 1)).subset ?_
  intro g hg
  refine ⟨hg.1, ?_⟩
  have hd : a * bisectorFrobeniusSq g ≤ D * T := by
    calc
      _ = a * (Complex.normSq (g 0 0) + Complex.normSq (g 0 1)) +
          a * (Complex.normSq (g 1 0) + Complex.normSq (g 1 1)) := by
        simp only [bisectorFrobeniusSq, Fin.sum_univ_two, mul_add]
      _ ≤ D * (bisectorRowForm X (g 0 0) (g 0 1) + bisectorRowForm X (g 1 0) (g 1 1)) := by
        (conv_rhs => rw [mul_add])
        exact add_le_add (bisectorRowForm_coercive hX _ _) (bisectorRowForm_coercive hX _ _)
      _ ≤ D * T := by
        rw [← bisectorHyperbolicAction_diagonal, ← bisectorHyperbolicAction_diagonal]
        exact mul_le_mul_of_nonneg_left hg.2 hD
  have hle : bisectorFrobeniusSq g ≤ D*T/a :=
    (le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le hd)
  exact hle.trans_lt (lt_add_one _)

end Kontorovich.ApollonianLocalGlobal
