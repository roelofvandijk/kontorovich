module
public import Kontorovich.ApollonianLocalGlobal.SpinMovingSector

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinBendScale (s : Seed) (a : bkAppendixGroup) :=
  4 * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖ * bisectorFrobeniusSq (spinEmbed a)

private theorem spinCutBend_le (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (u : BKSpinGroup) :
    |spinCutBend s σ a u| ≤ spinBendScale s a * bisectorFrobeniusSq u := by
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  let g := spinEmbed a * u
  let A := bisectorHyperbolicAction g X
  have he (m : BKSpinGroup) : ‖m.val‖^2 = bisectorFrobeniusSq m := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq,Complex.normSq_eq_norm_sq]
  have hr (j k) : |(A j k).re| ≤ ‖A‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm A j k)
  have hi : |(A 0 1).im| ≤ ‖A‖ :=
    (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm A 0 1)
  have hm : |spinQuad s.bend g (σ 0)| ≤ 4*‖A‖ := by
    have ha := abs_le.mp (hr 0 0)
    have hb := abs_le.mp (hr 1 1)
    have hc := abs_le.mp (hr 0 1)
    have hd := abs_le.mp hi
    generalize σ 0 = i
    fin_cases i <;> simp only [spinQuad,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]
  have hp : ‖g.val‖ ≤ ‖(spinEmbed a).val‖*‖u.val‖ := Matrix.frobenius_norm_mul _ _
  have hx : ‖A‖ ≤ (‖g.val‖*‖X‖)*‖g.val‖ := by
    unfold A bisectorHyperbolicAction
    refine (Matrix.frobenius_norm_mul _ _).trans ?_
    rw [Matrix.frobenius_norm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
  refine hm.trans ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  unfold spinBendScale
  rw [← he,← he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg X))
    hp (norm_nonneg _) (by positivity)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by unfold X; ring)

theorem spinBendBand_height (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup)
    {T Y ξ R : ℝ} (hT : spinBendScale s a * R + spinBendWidth s a Y ξ < T/100)
    {u : BKSpinGroup} (hu : u ∈ spinBendBand s σ a T Y ξ) :
    R < bisectorFrobeniusSq u := by
  by_contra! hh
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hl := (abs_le.mp (mem_filter.mp hu).2).1
  have hb := (le_abs_self _).trans ((spinCutBend_le s σ a u).trans
    (mul_le_mul_of_nonneg_left hh (by unfold spinBendScale; positivity)))
  linarith only [hl,hb,hT]

theorem spin_bend_radial_gap {T Y D w b b' t t' : ℝ} (ht : 0 < T)
    (hy : 0 < Y) (hd : 0 ≤ D) (hw : 1600*D ≤ T*w)
    (ha : 0 ≤ t) (ha' : t ≤ 4*Y) (hz : 0 ≤ t') (hz' : t' ≤ 4*Y)
    (hb : |b - T/100| ≤ D) (hb' : |b' - T/100| ≤ D)
    (hcross : b*t' - b'*t ≤ T*w*Y/200) :
    t' - t ≤ w*Y := by
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hz
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hb').2 ha
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [hcross,h₁,h₂,mul_le_mul_of_nonneg_left ha' hd,
    mul_le_mul_of_nonneg_left hz' hd,mul_le_mul_of_nonneg_right hw hy.le]

end Kontorovich.ApollonianLocalGlobal
