module

public import Kontorovich.ApollonianLocalGlobal.MixingBoost
import all Kontorovich.ApollonianLocalGlobal.MixingBoostBracketCore
import all Kontorovich.ApollonianLocalGlobal.MixingRepTempered
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compact–boost and compact–compact commutators on smooth vectors for BK (4.7). -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Set Filter
open scoped ContDiff InnerProductSpace Matrix Topology

universe u

local instance (priority := low) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private theorem bracket_generator_table (i : Fin 3) :
    bkMatMul (bkKGenMatrix i) (bkBoostGen (i + 1)) -
        bkMatMul (bkBoostGen (i + 1)) (bkKGenMatrix i) = (2 : ℝ) • bkBoostGen (i + 2) ∧
    bkMatMul (bkKGenMatrix i) (bkBoostGen (i + 2)) -
        bkMatMul (bkBoostGen (i + 2)) (bkKGenMatrix i) = (-2 : ℝ) • bkBoostGen (i + 1) ∧
    bkMatMul (bkKGenMatrix i) (bkBoostGen i) -
        bkMatMul (bkBoostGen i) (bkKGenMatrix i) = (0 : ℝ) • bkBoostGen i ∧
    bkMatMul (bkKGenMatrix i) (bkKGenMatrix (i + 1)) -
        bkMatMul (bkKGenMatrix (i + 1)) (bkKGenMatrix i) = (2 : ℝ) • bkKGenMatrix (i + 2) ∧
    bkMatMul (bkKGenMatrix i) (bkKGenMatrix (i + 2)) -
        bkMatMul (bkKGenMatrix (i + 2)) (bkKGenMatrix i) = (-2 : ℝ) • bkKGenMatrix (i + 1) ∧
    bkMatMul (bkKGenMatrix i) (bkKGenMatrix i) -
        bkMatMul (bkKGenMatrix i) (bkKGenMatrix i) = (0 : ℝ) • bkKGenMatrix i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a b <;>
    simp only [Pi.smul_apply] <;> fin_cases i <;>
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num (config := {decide := true}) [bkMatMul, bkKGenMatrix, bkBoostGen,
      Fin.sum_univ_two, Complex.real_smul, Complex.mul_re, Complex.mul_im]


public theorem bkKDerivative_boost_cyclic {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkBoostDerivative ρ (i + 1) v) =
      bkBoostDerivative ρ (i + 1) (bkKDerivative ρ i v) + (2 : ℂ) • bkBoostDerivative ρ (i + 2) v := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkBoost_zero (i + 1))
    (bkBoost_zero (i + 2)) (bkKCurve_hasDerivAt_zero i) (bkBoost_entries_hasDerivAt_zero (i + 1))
    (bkBoost_entries_hasDerivAt_zero (i + 2)) (bracket_generator_table i).1
  change bkKDerivative ρ i (bkBoostDerivative ρ (i + 1) v) -
    bkBoostDerivative ρ (i + 1) (bkKDerivative ρ i v) = (2 : ℝ) • bkBoostDerivative ρ (i + 2) v at hb
  calc
    _ = (bkKDerivative ρ i (bkBoostDerivative ρ (i + 1) v) - bkBoostDerivative ρ (i + 1) (bkKDerivative ρ i v)) + bkBoostDerivative ρ (i + 1) (bkKDerivative ρ i v) :=
      (sub_add_cancel _ _).symm
    _ = _ := by
      rw [hb]
      simp only [two_smul, add_comm]

public theorem bkKDerivative_boost_reverse {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkBoostDerivative ρ (i + 2) v) =
      bkBoostDerivative ρ (i + 2) (bkKDerivative ρ i v) - (2 : ℂ) • bkBoostDerivative ρ (i + 1) v := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkBoost_zero (i + 2))
    (bkBoost_zero (i + 1)) (bkKCurve_hasDerivAt_zero i) (bkBoost_entries_hasDerivAt_zero (i + 2))
    (bkBoost_entries_hasDerivAt_zero (i + 1)) (bracket_generator_table i).2.1
  change bkKDerivative ρ i (bkBoostDerivative ρ (i + 2) v) -
    bkBoostDerivative ρ (i + 2) (bkKDerivative ρ i v) = (-2 : ℝ) • bkBoostDerivative ρ (i + 1) v at hb
  calc
    _ = (bkKDerivative ρ i (bkBoostDerivative ρ (i + 2) v) - bkBoostDerivative ρ (i + 2) (bkKDerivative ρ i v)) + bkBoostDerivative ρ (i + 2) (bkKDerivative ρ i v) :=
      (sub_add_cancel _ _).symm
    _ = _ := by
      rw [hb]
      simp only [neg_smul, sub_eq_add_neg, two_smul, add_comm]

public theorem bkKDerivative_boost_diagonal {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkBoostDerivative ρ i v) =
      bkBoostDerivative ρ i (bkKDerivative ρ i v) := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkBoost_zero i)
    (bkBoost_zero i) (bkKCurve_hasDerivAt_zero i) (bkBoost_entries_hasDerivAt_zero i)
    (bkBoost_entries_hasDerivAt_zero i) (bracket_generator_table i).2.2.1
  change bkKDerivative ρ i (bkBoostDerivative ρ i v) -
    bkBoostDerivative ρ i (bkKDerivative ρ i v) = (0 : ℝ) • bkBoostDerivative ρ i v at hb
  rw [zero_smul] at hb
  exact sub_eq_zero.mp hb

public theorem bkKDerivative_compact_cyclic {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkKDerivative ρ (i + 1) v) =
      bkKDerivative ρ (i + 1) (bkKDerivative ρ i v) + (2 : ℂ) • bkKDerivative ρ (i + 2) v := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkKCurve_zero (i + 1))
    (bkKCurve_zero (i + 2)) (bkKCurve_hasDerivAt_zero i) (bkKCurve_hasDerivAt_zero (i + 1))
    (bkKCurve_hasDerivAt_zero (i + 2)) (bracket_generator_table i).2.2.2.1
  change bkKDerivative ρ i (bkKDerivative ρ (i + 1) v) -
    bkKDerivative ρ (i + 1) (bkKDerivative ρ i v) = (2 : ℝ) • bkKDerivative ρ (i + 2) v at hb
  calc
    _ = (bkKDerivative ρ i (bkKDerivative ρ (i + 1) v) - bkKDerivative ρ (i + 1) (bkKDerivative ρ i v)) + bkKDerivative ρ (i + 1) (bkKDerivative ρ i v) :=
      (sub_add_cancel _ _).symm
    _ = _ := by
      rw [hb]
      simp only [two_smul, add_comm]

public theorem bkKDerivative_compact_reverse {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkKDerivative ρ (i + 2) v) =
      bkKDerivative ρ (i + 2) (bkKDerivative ρ i v) - (2 : ℂ) • bkKDerivative ρ (i + 1) v := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkKCurve_zero (i + 2))
    (bkKCurve_zero (i + 1)) (bkKCurve_hasDerivAt_zero i) (bkKCurve_hasDerivAt_zero (i + 2))
    (bkKCurve_hasDerivAt_zero (i + 1)) (bracket_generator_table i).2.2.2.2.1
  change bkKDerivative ρ i (bkKDerivative ρ (i + 2) v) -
    bkKDerivative ρ (i + 2) (bkKDerivative ρ i v) = (-2 : ℝ) • bkKDerivative ρ (i + 1) v at hb
  calc
    _ = (bkKDerivative ρ i (bkKDerivative ρ (i + 2) v) - bkKDerivative ρ (i + 2) (bkKDerivative ρ i v)) + bkKDerivative ρ (i + 2) (bkKDerivative ρ i v) :=
      (sub_add_cancel _ _).symm
    _ = _ := by
      rw [hb]
      simp only [neg_smul, sub_eq_add_neg, two_smul, add_comm]

public theorem bkKDerivative_compact_diagonal {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (i : Fin 3) :
    bkKDerivative ρ i (bkKDerivative ρ i v) =
      bkKDerivative ρ i (bkKDerivative ρ i v) := by
  have hb := bracket_orbit_generic ρ hv (bkKCurve_zero i) (bkKCurve_zero i)
    (bkKCurve_zero i) (bkKCurve_hasDerivAt_zero i) (bkKCurve_hasDerivAt_zero i)
    (bkKCurve_hasDerivAt_zero i) (bracket_generator_table i).2.2.2.2.2
  change bkKDerivative ρ i (bkKDerivative ρ i v) -
    bkKDerivative ρ i (bkKDerivative ρ i v) = (0 : ℝ) • bkKDerivative ρ i v at hb
  rw [zero_smul] at hb

end Kontorovich.ApollonianLocalGlobal
