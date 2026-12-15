module
public import Kontorovich.ApollonianLocalGlobal.SpinTestError

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

theorem spin_product_diff {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    {l r : BKSpinGroup} (hl : l ∈ spinSmallBall (ξ/128)) (hr : r ∈ spinSmallBall (ξ/128))
    (a u : BKSpinGroup) :
    ‖(a*u).val - (a*(l*u*r)).val‖ ≤ ξ*(‖a.val‖*‖u.val‖) := by
  let t := 2*(ξ/128)
  have ht : 0 ≤ t := by unfold t; positivity
  have ha : ‖(l.val-1)*u.val‖ ≤ t*‖u.val‖ :=
    (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (spinSmallBall_frob (by positivity) hl) (norm_nonneg _))
  have hb : ‖l.val*u.val‖ ≤ (1+t)*‖u.val‖ := by
    calc
      _ = ‖u.val+(l.val-1)*u.val‖ := by rw [sub_mul,one_mul,add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add le_rfl ha).trans_eq (by ring))
  have hc : ‖l.val*u.val*(r.val-1)‖ ≤ ((1+t)*‖u.val‖)*t :=
    (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul hb
      (spinSmallBall_frob (by positivity) hr) (norm_nonneg _) (by positivity))
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [norm_sub_rev,← mul_sub,show l.val*u.val*r.val-u.val =
    (l.val-1)*u.val + l.val*u.val*(r.val-1) by rw [sub_mul,one_mul,mul_sub,mul_one]; abel]
  refine (Matrix.frobenius_norm_mul _ _).trans ((mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ha hc)) (norm_nonneg _)).trans ?_)
  have ht' : t+(1+t)*t ≤ ξ := by unfold t; nlinarith
  exact (show _ = (t+(1+t)*t)*(‖a.val‖*‖u.val‖) by ring).trans_le
    (mul_le_mul_of_nonneg_right ht' (by positivity))

theorem spin_action_diff (g h : BKSpinGroup) (X : BisectorMatrix) :
    ‖bisectorHyperbolicAction g X - bisectorHyperbolicAction h X‖ ≤
      ‖g.val-h.val‖ * ‖X‖ * (‖g.val‖+‖h.val‖) := by
  change ‖g.val*X*g.valᴴ - h.val*X*h.valᴴ‖ ≤ _
  rw [show g.val*X*g.valᴴ - h.val*X*h.valᴴ =
      (g.val-h.val)*X*g.valᴴ + h.val*X*(g.val-h.val)ᴴ by
    rw [Matrix.conjTranspose_sub,sub_mul,sub_mul,mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)))
    ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
      (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)))).trans_eq ?_)
  rw [Matrix.frobenius_norm_conjTranspose,Matrix.frobenius_norm_conjTranspose]
  ring

theorem spin_decode_diff (v : Quad) (g h : BKSpinGroup) (i : Fin 4) :
    let X := GaussianInt.toComplex.mapMatrix (spinForm v)
    |spinQuad v g i - spinQuad v h i| ≤
      4*‖bisectorHyperbolicAction g X - bisectorHyperbolicAction h X‖ := by
  intro X
  let A := bisectorHyperbolicAction g X
  let B := bisectorHyperbolicAction h X
  have hr (j k) : |(A j k).re - (B j k).re| ≤ ‖A-B‖ :=
    (Complex.abs_re_le_norm (A j k - B j k)).trans (Matrix.norm_apply_le_frobenius_norm (A-B) j k)
  have hi : |(A 0 1).im - (B 0 1).im| ≤ ‖A-B‖ :=
    (Complex.abs_im_le_norm (A 0 1 - B 0 1)).trans (Matrix.norm_apply_le_frobenius_norm (A-B) 0 1)
  have ha := abs_le.mp (hr 0 0)
  have hb := abs_le.mp (hr 1 1)
  have hc := abs_le.mp (hr 0 1)
  have hd := abs_le.mp hi
  fin_cases i <;> simp only [spinQuad,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

end Kontorovich.ApollonianLocalGlobal
