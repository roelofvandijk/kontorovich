module

public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-! The half-period translation and its action on the signed Appendix A group. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical Matrix

def bkH3HalfGaussian : BKGaussianSL2 :=
  Matrix.SpecialLinearGroup.mk !![1, 2; 0, 1] (by decide)

def bkH3HalfTranslation : BKH3Spin := bkAppendixSpinEmbedding bkH3HalfGaussian

theorem bkH3HalfTranslation_matrix : bkH3HalfTranslation.val = !![1, 2; 0, 1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [bkH3HalfTranslation, bkH3HalfGaussian,
    bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, RingHom.mapMatrix_apply]
  exact map_natCast GaussianInt.toComplex 2

private theorem bkH3HalfGaussian_conj_generator (i : Fin 3) :
    bkH3HalfGaussian * bkAppendixGenerator i * bkH3HalfGaussian⁻¹ =
      if i = 0 then bkAppendixGenerator i
      else -(bkAppendixGenerator 0 * (bkAppendixGenerator i)⁻¹) := by
  fin_cases i <;> decide

private theorem bkH3HalfGaussian_inv_conj_generator (i : Fin 3) :
    bkH3HalfGaussian⁻¹ * bkAppendixGenerator i * bkH3HalfGaussian =
      if i = 0 then bkAppendixGenerator i
      else -((bkAppendixGenerator i)⁻¹ * bkAppendixGenerator 0) := by
  fin_cases i <;> decide

private theorem bkH3Half_gaussian_neg_mem {g : BKGaussianSL2} (hg : g ∈ bkAppendixGroup) :
    -g ∈ bkAppendixGroup := by
  have hm : (-1 : BKGaussianSL2) ∈ bkAppendixGroup :=
    (spin_group_iff _).mpr ⟨[], Even.zero, fun v => (spinAct_neg _ _).trans (spinAct_one _)⟩
  have hh : (-1 : BKGaussianSL2) * g = -g := by
    apply Subtype.ext
    change (-(1 : Matrix (Fin 2) (Fin 2) GaussianInt)) * g.val = -g.val
    simp
  rw [← hh]
  exact bkAppendixGroup.mul_mem hm hg

private theorem bkH3Half_conj_mem_of_generators (e : BKGaussianSL2)
    (he : ∀ i, e * bkAppendixGenerator i * e⁻¹ ∈ bkAppendixGroup)
    {g : BKGaussianSL2} (hg : g ∈ bkAppendixGroup) : e * g * e⁻¹ ∈ bkAppendixGroup := by
  let c := (MulAut.conj e).toMonoidHom
  have hneg (x : BKGaussianSL2) : c (-x) = -(c x) := by
    apply Subtype.ext
    change e.val * (-x.val) * (e⁻¹).val = -(e.val * x.val * (e⁻¹).val)
    simp
  have hsub : bkAppendixGroup ≤ bkAppendixGroup.comap c := by
    change Subgroup.closure (bkAppendixGenerators : Set BKGaussianSL2) ≤ _
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨⟨i, b, s⟩, _, rfl⟩ := Finset.mem_image.mp (show x ∈ bkAppendixGenerators from hx)
    let v := if b then (bkAppendixGenerator i)⁻¹ else bkAppendixGenerator i
    have hv : c v ∈ bkAppendixGroup := by
      cases b
      · exact he i
      · change c ((bkAppendixGenerator i)⁻¹) ∈ bkAppendixGroup
        rw [map_inv]
        exact bkAppendixGroup.inv_mem (he i)
    change c (if s then -v else v) ∈ bkAppendixGroup
    cases s
    · exact hv
    · change c (-v) ∈ bkAppendixGroup
      rw [hneg]
      exact bkH3Half_gaussian_neg_mem hv
  exact hsub hg

private theorem bkH3Half_gaussian_conj_mem {g : BKGaussianSL2} (hg : g ∈ bkAppendixGroup) :
    bkH3HalfGaussian * g * bkH3HalfGaussian⁻¹ ∈ bkAppendixGroup := by
  refine bkH3Half_conj_mem_of_generators _ (fun i => ?_) hg
  have hG (j : Fin 3) : bkAppendixGenerator j ∈ bkAppendixGroup :=
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨(j, false, false), Finset.mem_univ _, rfl⟩)
  rw [bkH3HalfGaussian_conj_generator]
  split
  · exact hG i
  · exact bkH3Half_gaussian_neg_mem (bkAppendixGroup.mul_mem (hG 0)
      (bkAppendixGroup.inv_mem (hG i)))

private theorem bkH3Half_gaussian_inv_conj_mem {g : BKGaussianSL2} (hg : g ∈ bkAppendixGroup) :
    bkH3HalfGaussian⁻¹ * g * bkH3HalfGaussian ∈ bkAppendixGroup := by
  have he (i : Fin 3) : bkH3HalfGaussian⁻¹ * bkAppendixGenerator i *
      (bkH3HalfGaussian⁻¹)⁻¹ ∈ bkAppendixGroup := by
    have hG (j : Fin 3) : bkAppendixGenerator j ∈ bkAppendixGroup :=
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(j, false, false), Finset.mem_univ _, rfl⟩)
    rw [inv_inv, bkH3HalfGaussian_inv_conj_generator]
    split
    · exact hG i
    · exact bkH3Half_gaussian_neg_mem (bkAppendixGroup.mul_mem
        (bkAppendixGroup.inv_mem (hG i)) (hG 0))
  simpa only [inv_inv] using bkH3Half_conj_mem_of_generators _ he hg

/-- Conjugation by the half translation preserves the signed level-one subgroup. -/
theorem bkH3HalfTranslation_conj_mem_iff (g : BKH3Spin) :
    bkH3HalfTranslation * g * bkH3HalfTranslation⁻¹ ∈ bkAppendixH3Subgroup 1 ↔
      g ∈ bkAppendixH3Subgroup 1 := by
  rw [spin_level_one]
  constructor
  · rintro ⟨x, hx, hxg⟩
    refine ⟨bkH3HalfGaussian⁻¹ * x * bkH3HalfGaussian, bkH3Half_gaussian_inv_conj_mem hx, ?_⟩
    rw [map_mul, map_mul, map_inv, hxg]
    change bkH3HalfTranslation⁻¹ * (bkH3HalfTranslation * g * bkH3HalfTranslation⁻¹) *
      bkH3HalfTranslation = g
    group
  · rintro ⟨x, hx, rfl⟩
    exact ⟨bkH3HalfGaussian * x * bkH3HalfGaussian⁻¹, bkH3Half_gaussian_conj_mem hx, by
      simp only [map_mul, map_inv, bkH3HalfTranslation]⟩

end Kontorovich.ApollonianLocalGlobal
