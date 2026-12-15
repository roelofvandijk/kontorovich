module

public import Kontorovich.ApollonianLocalGlobal.SpinRadialMoment
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-! The compact subgroup in BK's scalar realization and the invariance
of its spherical coefficient. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix
open MeasureTheory

theorem bk_rayleigh_adjoint_eq_inv (g : BKSpinGroup)
    (hg : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1) :
    (g : BisectorMatrix)ᴴ = ((g⁻¹ : BKSpinGroup) : BisectorMatrix) := by
  have hr : (g : BisectorMatrix) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    _ = (g : BisectorMatrix)ᴴ * ((g : BisectorMatrix) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix)) := by
      rw [hr, mul_one]
    _ = _ := by rw [← mul_assoc, hg, one_mul]

/-- The special unitary subgroup of the spin realization. -/
def bkRayleighCompactSubgroup : Subgroup BKSpinGroup where
  carrier := {g | (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1}
  one_mem' := by
    change (1 : BisectorMatrix)ᴴ * 1 = 1
    simp
  mul_mem' := by
    intro g h hg hh
    change (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 at hg
    change (h : BisectorMatrix)ᴴ * (h : BisectorMatrix) = 1 at hh
    change ((g*h : BKSpinGroup) : BisectorMatrix)ᴴ * ((g*h : BKSpinGroup) : BisectorMatrix) = 1
    calc
      _ = (h : BisectorMatrix)ᴴ * (((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) * (h : BisectorMatrix)) := by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = 1 := by rw [hg, one_mul, hh]
  inv_mem' := by
    intro g hg
    change (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 at hg
    change ((g⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = 1
    have h := bk_rayleigh_adjoint_eq_inv g hg
    rw [← h, Matrix.conjTranspose_conjTranspose, h, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem bk_rayleigh_compact_mul_adjoint (k : bkRayleighCompactSubgroup) :
    ((k.val : BKSpinGroup) : BisectorMatrix) * ((k.val : BKSpinGroup) : BisectorMatrix)ᴴ = 1 := by
  rw [bk_rayleigh_adjoint_eq_inv k.val k.property, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem bk_rayleigh_frobenius_trace (g : BKSpinGroup) :
    bisectorFrobeniusSq g = (((g : BisectorMatrix)ᴴ) * (g : BisectorMatrix)).trace.re := by
  have h (M : BisectorMatrix) : (Mᴴ * M).trace.re =
      ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M j i) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.normSq_apply, mul_comm]
  rw [h, Finset.sum_comm]
  rfl

theorem bk_rayleigh_compact_subgroup : IsCompact (bkRayleighCompactSubgroup : Set BKSpinGroup) := by
  have hc : IsClosed (bkRayleighCompactSubgroup : Set BKSpinGroup) := by
    change IsClosed {g : BKSpinGroup | (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1}
    apply isClosed_eq _ continuous_const
    fun_prop
  apply (isCompact_spin_radial_le 2).of_isClosed_subset hc
  intro g hg
  have h : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 := hg
  change bisectorFrobeniusSq g ≤ 2
  rw [bk_rayleigh_frobenius_trace, h]
  norm_num [Matrix.trace, Fin.sum_univ_two]

theorem bk_rayleigh_spherical_biinvariant (s : ℝ) (g : BKSpinGroup)
    (k l : bkRayleighCompactSubgroup) :
    bkSphericalCoefficient s (k.val⁻¹ * g * l.val) = bkSphericalCoefficient s g := by
  have hs (a : BKSpinGroup) : bkFrobenius a = Real.sqrt (bisectorFrobeniusSq a) := by
    unfold bkFrobenius bisectorFrobeniusSq
    simp only [Complex.sq_norm]
  have hk : (((k⁻¹ : bkRayleighCompactSubgroup).val : BKSpinGroup) : BisectorMatrix)ᴴ *
      (((k⁻¹ : bkRayleighCompactSubgroup).val : BKSpinGroup) : BisectorMatrix) = 1 := (k⁻¹).property
  have he : bisectorFrobeniusSq (k.val⁻¹ * g * l.val) = bisectorFrobeniusSq g := by
    rw [bk_rayleigh_frobenius_trace, bk_rayleigh_frobenius_trace]
    let M : BisectorMatrix := ((k.val⁻¹ : BKSpinGroup) : BisectorMatrix)
    let A : BisectorMatrix := g
    let B : BisectorMatrix := l.val
    have hM : Mᴴ * M = 1 := by simpa only [M, Subgroup.coe_inv] using hk
    have hB : B * Bᴴ = 1 := bk_rayleigh_compact_mul_adjoint l
    have h : ((M * A * B)ᴴ * (M * A * B)).trace = (Aᴴ * A).trace := by
      calc
        _ = (Bᴴ * (Aᴴ * ((Mᴴ*M)*A)) * B).trace := by
          simp only [Matrix.conjTranspose_mul, mul_assoc]
        _ = _ := by rw [hM, one_mul, Matrix.trace_mul_cycle, hB, one_mul]
    have hr : ((k.val⁻¹ * g * l.val : BKSpinGroup) : BisectorMatrix) = M * A * B := by
      simp only [M, A, B, Matrix.SpecialLinearGroup.coe_mul]
    rw [hr, h]
  unfold bkSphericalCoefficient
  dsimp only
  rw [hs (k.val⁻¹ * g * l.val), hs g, he]

end Kontorovich.ApollonianLocalGlobal
