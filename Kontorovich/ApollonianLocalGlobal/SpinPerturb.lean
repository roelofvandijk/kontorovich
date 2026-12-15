module
public import Kontorovich.ApollonianLocalGlobal.SpinSmallVolume
public import Kontorovich.ApollonianLocalGlobal.SpinLayer
public import Mathlib.Analysis.Matrix.Normed

/-! BK (5.7)–(5.9). Left and right perturbations in entry coordinates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix.Norms.Frobenius
open Finset

theorem spinSmallBall_inv {r : ℝ} (hr : 0 ≤ r) {g : BKSpinGroup} (hg : g ∈ spinSmallBall r) :
    g⁻¹ ∈ spinSmallBall r := by
  change ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ r at hg
  have hh (i j) : ‖g i j - (1:BisectorMatrix) i j‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr).mp ((pi_norm_le_iff_of_nonneg hr).mp hg i) j
  change ‖bkSpinEntries g⁻¹ - bkSpinEntries 1‖ ≤ r
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  change ‖(g⁻¹ : BKSpinGroup).val i j - (1:BisectorMatrix) i j‖ ≤ r
  rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp
  · simpa [Matrix.one_apply] using hh 1 1
  · simpa [Matrix.one_apply] using hh 0 1
  · simpa [Matrix.one_apply] using hh 1 0
  · simpa [Matrix.one_apply] using hh 0 0

theorem spinSmallBall_frob {r : ℝ} (hr : 0 ≤ r) {g : BKSpinGroup} (hg : g ∈ spinSmallBall r) :
    ‖g.val - (1:BisectorMatrix)‖ ≤ 2*r := by
  change ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ r at hg
  have hh (i j) : ‖(g.val - (1:BisectorMatrix)) i j‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr).mp ((pi_norm_le_iff_of_nonneg hr).mp hg i) j
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  simp only [Real.rpow_two]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hh i j) 2))).trans_eq ?_
  simp
  ring

theorem spin_translate_sq_le {r : ℝ} (hr : 0 ≤ r) {u v : BKSpinGroup}
    (hu : u ∈ spinSmallBall r) (hv : v ∈ spinSmallBall r) (g : BKSpinGroup) :
    bisectorFrobeniusSq (u*g*v) ≤ (1+2*r)^4 * bisectorFrobeniusSq g := by
  have he (m : BKSpinGroup) : ‖m.val‖^2 = bisectorFrobeniusSq m := by
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp [bisectorFrobeniusSq,Complex.normSq_eq_norm_sq]
  have hl : ‖u.val*g.val‖ ≤ (1+2*r)*‖g.val‖ := by
    calc
      _ = ‖g.val+(u.val-1)*g.val‖ := by rw [sub_mul,one_mul,add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add le_rfl
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right
          (spinSmallBall_frob hr hu) (norm_nonneg _)))).trans_eq (by ring))
  have hr' (A : BisectorMatrix) : ‖A*v.val‖ ≤ (1+2*r)*‖A‖ := by
    calc
      _ = ‖A+A*(v.val-1)‖ := by rw [mul_sub,mul_one,add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add le_rfl
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left
          (spinSmallBall_frob hr hv) (norm_nonneg _)))).trans_eq (by ring))
  rw [← he,← he,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((hr' _).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))) 2).trans_eq (by ring)

theorem spin_radius_factor {ξ : ℝ} (hξ : 0 ≤ ξ) (hu : ξ ≤ 1) :
    (1+2*(ξ/128))^4 ≤ 1+ξ := by
  have h₂ : ξ^2 ≤ ξ := pow_le_pow_of_le_one hξ hu (by decide : 1 ≤ 2) |>.trans_eq (pow_one _)
  have h₃ : ξ^3 ≤ ξ := pow_le_pow_of_le_one hξ hu (by decide : 1 ≤ 3) |>.trans_eq (pow_one _)
  have h₄ : ξ^4 ≤ ξ := pow_le_pow_of_le_one hξ hu (by decide : 1 ≤ 4) |>.trans_eq (pow_one _)
  linarith

theorem spin_annulus_stable {Y ξ : ℝ} (hY : 0 < Y) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    {u v g : BKSpinGroup} (hu : u ∈ spinSmallBall (ξ/128)) (hv : v ∈ spinSmallBall (ξ/128))
    (hg : g ∈ bkAppendixH3Subgroup 1)
    (h₁ : g ∉ spinLayer (Y-4*ξ*Y) (Y+4*ξ*Y))
    (h₂ : g ∉ spinLayer (2*Y-4*ξ*Y) (2*Y+4*ξ*Y)) :
    spinAnnulus Y (u*g*v) = spinAnnulus Y g := by
  let a := bisectorFrobeniusSq g
  let b := bisectorFrobeniusSq (u*g*v)
  have hr : 0 ≤ ξ/128 := by positivity
  have hc := spin_radius_factor hξ.le (by linarith)
  have he : b ≤ (1+ξ)*a := (spin_translate_sq_le hr hu hv g).trans
    (mul_le_mul_of_nonneg_right hc (bisectorFrobeniusSq_pos _).le)
  have hf : a ≤ (1+ξ)*b := by
    have hh := spin_translate_sq_le hr (spinSmallBall_inv hr hu) (spinSmallBall_inv hr hv) (u*g*v)
    rw [← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hc (bisectorFrobeniusSq_pos _).le)
  have edge (z : ℝ) (hz : z ≤ 2*Y) (h : g ∉ spinLayer (z-4*ξ*Y) (z+4*ξ*Y)) :
      z ≤ b ↔ z ≤ a := by
    constructor
    · intro hz'
      by_contra ha
      have ht : a < z := lt_of_not_ge ha
      apply h
      refine ⟨hg,?_,?_⟩
      · change z-4*ξ*Y ≤ a
        nlinarith [mul_le_mul_of_nonneg_left (ht.le.trans hz) hξ.le]
      · change a < z+4*ξ*Y
        nlinarith
    · intro hz'
      by_contra hb
      have ht := lt_of_not_ge hb
      apply h
      refine ⟨hg,?_,?_⟩
      · change z-4*ξ*Y ≤ a
        nlinarith
      · change a < z+4*ξ*Y
        nlinarith [mul_le_mul_of_nonneg_left (ht.le.trans hz) hξ.le]
  change (if Y ≤ b ∧ b < 2*Y then (1:ℝ) else 0) = if Y ≤ a ∧ a < 2*Y then 1 else 0
  simp only [← not_le,edge Y (by linarith) h₁,edge (2*Y) le_rfl h₂]

end Kontorovich.ApollonianLocalGlobal
