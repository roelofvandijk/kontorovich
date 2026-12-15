module

public import Kontorovich.ApollonianLocalGlobal.SpinDiagonal
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def spinNorth : BisectorSphere :=
  ⟨!₂[(0 : ℝ), 0, 1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [PiLp.toLp_apply, Real.norm_eq_abs]⟩

def spinSouth : BisectorSphere :=
  ⟨!₂[(0 : ℝ), 0, -1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [PiLp.toLp_apply, Real.norm_eq_abs]⟩

theorem spinLine_spinNorth : spinLine spinNorth = spinPole := by
  norm_num [spinLine, spinNorth, spinPole, EuclideanSpace.equiv, WithLp.equiv]

theorem spinLine_spinSouth : spinLine spinSouth = !![0, 0; 0, 1] := by
  norm_num [spinLine, spinSouth, EuclideanSpace.equiv, WithLp.equiv]

/-- At least one coordinate pole detects a positive diagonal entry of the
Hermitian form of an oriented integral Descartes seed. -/
theorem exists_spin_seed_pole (s : Seed) :
    ∃ (y : BisectorSphere) (c : ℝ), (y = spinNorth ∨ y = spinSouth) ∧ 1 ≤ c ∧
      (spinLine y * GaussianInt.toComplex.mapMatrix (spinForm s.bend)).trace = (c : ℂ) := by
  have ht := s.oriented
  unfold total at ht
  have hcone :
      (s.bend 0 - s.bend 2) ^ 2 + (s.bend 1 - s.bend 3) ^ 2 =
        2 * (s.bend 0 + s.bend 2) * (s.bend 1 + s.bend 3) := by
    have hc := s.cone
    unfold descartes total at hc
    nlinarith only [hc]
  by_cases hn : 0 < s.bend 1 + s.bend 3
  · have hc : (1 : ℤ) ≤ 4 * (s.bend 1 + s.bend 3) := by omega
    refine ⟨spinNorth, ((4 * (s.bend 1 + s.bend 3) : ℤ) : ℝ), Or.inl rfl, ?_, ?_⟩
    · exact_mod_cast hc
    · rw [spinLine_spinNorth, Matrix.trace_fin_two]
      norm_num [spinPole, Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply,
        spinForm, GaussianInt.toComplex_def']
  · have hz : s.bend 1 + s.bend 3 = 0 := by
      by_contra hnz
      have hneg : s.bend 1 + s.bend 3 < 0 := by omega
      have hpos : 0 < s.bend 0 + s.bend 2 := by omega
      nlinarith only [hcone, mul_neg_of_pos_of_neg hpos hneg,
        sq_nonneg (s.bend 0 - s.bend 2), sq_nonneg (s.bend 1 - s.bend 3)]
    rw [hz, mul_zero] at hcone
    have ha₂ : (s.bend 0 - s.bend 2) ^ 2 = 0 := by
      nlinarith only [hcone, sq_nonneg (s.bend 0 - s.bend 2), sq_nonneg (s.bend 1 - s.bend 3)]
    have hb₂ : (s.bend 1 - s.bend 3) ^ 2 = 0 := by
      nlinarith only [hcone, sq_nonneg (s.bend 0 - s.bend 2), sq_nonneg (s.bend 1 - s.bend 3)]
    have ha : s.bend 0 - s.bend 2 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp ha₂
    have hb : s.bend 1 - s.bend 3 = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hb₂
    have hc : (1 : ℤ) ≤ s.bend 2 + s.bend 3 := by omega
    refine ⟨spinSouth, ((s.bend 2 + s.bend 3 : ℤ) : ℝ), Or.inr rfl, ?_, ?_⟩
    · exact_mod_cast hc
    · rw [spinLine_spinSouth, Matrix.trace_fin_two]
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, RingHom.mapMatrix_apply,
        spinForm, GaussianInt.toComplex_def']

end Kontorovich.ApollonianLocalGlobal
