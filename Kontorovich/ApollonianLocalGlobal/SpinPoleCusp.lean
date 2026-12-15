module

public import Kontorovich.ApollonianLocalGlobal.SpinSeedPole
import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

/-- The first two Appendix A generators fix the north and south projectors. -/
theorem exists_spin_pole_cusp (x : BisectorSphere) (hx : x = spinNorth ∨ x = spinSouth) :
    ∃ g : BisectorSL2, g ∈ bkAppendixH3Subgroup 1 ∧ g.val ≠ 1 ∧
      (g.val - 1) ^ 2 = 0 ∧ g.val * spinLine x = spinLine x := by
  classical
  have hmem (i : Fin 3) : bkAppendixSpinEmbedding (bkAppendixGenerator i) ∈ bkAppendixH3Subgroup 1 := by
    rw [spin_level_one]
    exact ⟨bkAppendixGenerator i,
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(i, false, false), Finset.mem_univ _, rfl⟩), rfl⟩
  rcases hx with rfl | rfl
  · have hU : (bkAppendixSpinEmbedding (bkAppendixGenerator 0)).val =
        (!![1, 4; 0, 1] : BisectorMatrix) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [bkAppendixSpinEmbedding,
        Matrix.SpecialLinearGroup.map, bkAppendixGenerator, bkAppendixMatrix, RingHom.mapMatrix_apply]
      exact map_natCast GaussianInt.toComplex 4
    refine ⟨_, hmem 0, ?_⟩
    rw [hU, spinLine_spinNorth]
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have hh := congrArg (fun M : BisectorMatrix => M 0 1) he
      norm_num [Matrix.one_apply] at hh
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [spinPole, Matrix.mul_apply, Fin.sum_univ_two]
  · have hL : (bkAppendixSpinEmbedding (bkAppendixGenerator 1)).val =
        (!![1, 0; 1, 1] : BisectorMatrix) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [bkAppendixSpinEmbedding,
        Matrix.SpecialLinearGroup.map, bkAppendixGenerator, bkAppendixMatrix, RingHom.mapMatrix_apply]
    refine ⟨_, hmem 1, ?_⟩
    rw [hL, spinLine_spinSouth]
    refine ⟨?_, ?_, ?_⟩
    · intro he
      have hh := congrArg (fun M : BisectorMatrix => M 1 0) he
      norm_num [Matrix.one_apply] at hh
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
    · apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]

end Kontorovich.ApollonianLocalGlobal
