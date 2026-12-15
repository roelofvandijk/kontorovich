module
public import Kontorovich.ApollonianLocalGlobal.SpinVariation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinBendWidth (s : Seed) (a : bkAppendixGroup) (Y ξ : ℝ) :=
  48 * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖ *
    bisectorFrobeniusSq (spinEmbed a) * Y * ξ

def spinPhaseCost (p : ℕ × ℕ) (β : ℝ) :=
  2*Real.pi * |β| * (2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1)

theorem spin_bend_diff {Y ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    {l r : BKSpinGroup} (hl : l ∈ spinSmallBall (ξ/128)) (hr : r ∈ spinSmallBall (ξ/128))
    (s : Seed) (a : bkAppendixGroup) (u : BKSpinGroup) (hu : bisectorFrobeniusSq u < 4*Y)
    (i : Fin 4) :
    |spinQuad s.bend (spinEmbed a*u) i - spinQuad s.bend (spinEmbed a*(l*u*r)) i| ≤
      spinBendWidth s a Y ξ := by
  let A := spinEmbed a
  let M := ‖A.val‖*‖u.val‖
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  have he (m : BKSpinGroup) : ‖m.val‖^2 = bisectorFrobeniusSq m := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq,Complex.normSq_eq_norm_sq]
  have hm : 0 ≤ M := by unfold M; positivity
  have hd := spin_product_diff hξ hξ' hl hr A u
  have ha : ‖(A*u).val‖ ≤ M := Matrix.frobenius_norm_mul _ _
  have hb : ‖(A*(l*u*r)).val‖ ≤ 2*M := by
    have hh := norm_le_norm_sub_add (A*(l*u*r)).val (A*u).val
    rw [norm_sub_rev] at hh
    have hd' : ‖(A*u).val - (A*(l*u*r)).val‖ ≤ M :=
      hd.trans (mul_le_of_le_one_left hm (by linarith))
    linarith
  refine (spin_decode_diff _ _ _ _).trans (mul_le_mul_of_nonneg_left
    ((spin_action_diff _ _ X).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) (add_le_add ha hb)
      (by positivity) (by positivity))) (by norm_num) |>.trans ?_)
  unfold spinBendWidth
  rw [← he]
  have hy : ‖u.val‖^2 ≤ 4*Y := (he u).trans_le hu.le
  calc
    _ = (12*‖X‖*‖A.val‖^2*ξ)*‖u.val‖^2 := by unfold M; ring
    _ ≤ (12*‖X‖*‖A.val‖^2*ξ)*(4*Y) := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = _ := by unfold X A; ring

theorem spin_linear_diff (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (v w : Fin 4 → ℝ) {D : ℝ} (h : ∀ i, |v i - w i| ≤ D) :
    |linearValue x y v - linearValue x y w| ≤ (2*x^2 + 4*x*y + 2*y^2 + 1)*D := by
  let d i := v i - w i
  have hh (i) : -D ≤ d i ∧ d i ≤ D := abs_le.mp (h i)
  have ha : |d 0 + d 1| ≤ 2*D := by rw [abs_le]; constructor <;> linarith [hh 0,hh 1]
  have hb : |d 0 + d 1 - d 2 + d 3| ≤ 4*D := by
    rw [abs_le]; constructor <;> linarith [hh 0,hh 1,hh 2,hh 3]
  have hc : |d 0 + d 3| ≤ 2*D := by rw [abs_le]; constructor <;> linarith [hh 0,hh 3]
  rw [show linearValue x y v - linearValue x y w =
    (d 0+d 1)*x^2 + (d 0+d 1-d 2+d 3)*(x*y) + (d 0+d 3)*y^2 - d 0 by
      unfold linearValue d; ring]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add (abs_add_le ..) le_rfl)) (h 0)).trans ?_)
  simp only [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x),abs_of_nonneg (sq_nonneg y),
    abs_of_nonneg (mul_nonneg hx hy)]
  exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (mul_nonneg hx hy)))
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) le_rfl).trans_eq (by ring)

theorem spin_exp_diff (x y β : ℝ) :
    ‖stdExp (-(x*β)) - stdExp (-(y*β))‖ ≤ 2*Real.pi * |β| * |x-y| := by
  let t := 2*Real.pi*(-(x-y)*β)
  let z := 2*(Real.pi:ℂ)*Complex.I*((-(y*β):ℝ):ℂ)
  have hz : ‖Complex.exp z‖ = 1 := by simp [z,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [stdExp_def,stdExp_def,show 2*(Real.pi:ℂ)*Complex.I*((-(x*β):ℝ):ℂ) =
    z + Complex.I*(t:ℂ) by unfold z t; push_cast; ring,Complex.exp_add]
  change ‖Complex.exp z * _ - Complex.exp z‖ ≤ _
  rw [← mul_sub_one,norm_mul,hz,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  simp only [t,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

end Kontorovich.ApollonianLocalGlobal
