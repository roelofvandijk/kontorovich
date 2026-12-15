module

public import Kontorovich.ApollonianLocalGlobal.DescartesOrbit
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-! Oriented Euclidean circles and lines in curvature-center coordinates. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical
open Module



/-- The entries are curvature, the two curvature-center coordinates, and
co-curvature. A zero curvature gives an oriented line. -/
abbrev CircleCoordinates := Fin 4 → ℝ

/-- The inversive product. For unit oriented circles, external tangency has
product `-1`, including the internally tangent case with opposite orientations. -/
def circlePair (c d : CircleCoordinates) : ℝ :=
  c 1 * d 1 + c 2 * d 2 - (c 0 * d 3 + c 3 * d 0) / 2

def CircleUnit (c : CircleCoordinates) : Prop := circlePair c c = 1

def CircleTangent (c d : CircleCoordinates) : Prop := circlePair c d = -1

def circleEval (c : CircleCoordinates) (x y : ℝ) : ℝ :=
  c 0 * (x ^ 2 + y ^ 2) - 2 * c 1 * x - 2 * c 2 * y + c 3

/-- The occupied open disk, exterior disk, or half plane. -/
def circleInterior (c : CircleCoordinates) : Set (ℝ × ℝ) :=
  {p | circleEval c p.1 p.2 < 0}

/-- The geometric boundary. -/
def circleBoundary (c : CircleCoordinates) : Set (ℝ × ℝ) :=
  {p | circleEval c p.1 p.2 = 0}

private theorem circleEval_center {c : CircleCoordinates} (hu : CircleUnit c) (hb : c 0 ≠ 0)
    (x y : ℝ) :
    circleEval c x y = c 0 * ((x - c 1 / c 0)^2 + (y - c 2 / c 0)^2 - (c 0)⁻¹ ^ 2) := by
  have h : c 1 * c 1 + c 2 * c 2 - (c 0 * c 3 + c 3 * c 0) / 2 = 1 := hu
  unfold circleEval
  field_simp
  linear_combination -h

private theorem circleEval_line {c : CircleCoordinates} (hu : CircleUnit c) (hb : c 0 = 0)
    (x y : ℝ) : c 1 ^ 2 + c 2 ^ 2 = 1 ∧
      circleEval c x y = -2 * c 1 * x - 2 * c 2 * y + c 3 := by
  constructor
  · unfold CircleUnit circlePair at hu
    rw [hb] at hu
    nlinarith only [hu]
  · simp [circleEval, hb]

theorem circleInterior_nonempty {c : CircleCoordinates} (hu : CircleUnit c) :
    (circleInterior c).Nonempty := by
  rcases lt_trichotomy (c 0) 0 with hb | hb | hb
  · refine ⟨((c 1 + 2) / c 0, c 2 / c 0), ?_⟩
    change circleEval c ((c 1 + 2) / c 0) (c 2 / c 0) < 0
    rw [circleEval_center hu hb.ne, add_div, add_sub_cancel_left, sub_self]
    apply mul_neg_of_neg_of_pos hb
    rw [show (2 / c 0)^2 + (0 : ℝ)^2 - (c 0)⁻¹ ^ 2 = 3 * (c 0)⁻¹ ^ 2 by
      simp [div_eq_mul_inv]; ring]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (inv_ne_zero hb.ne))
  · let t := |c 3| + 1
    refine ⟨(t * c 1, t * c 2), ?_⟩
    change circleEval c (t * c 1) (t * c 2) < 0
    obtain ⟨hn, he⟩ := circleEval_line hu hb (t * c 1) (t * c 2)
    rw [he, show -2 * c 1 * (t * c 1) - 2 * c 2 * (t * c 2) = -2 * t by
      linear_combination (-2 * t) * hn]
    dsimp [t]
    linarith only [le_abs_self (c 3), abs_nonneg (c 3)]
  · refine ⟨(c 1 / c 0, c 2 / c 0), ?_⟩
    change circleEval c (c 1 / c 0) (c 2 / c 0) < 0
    rw [circleEval_center hu hb.ne', sub_self, sub_self]
    apply mul_neg_of_pos_of_neg hb
    norm_num
    exact sq_pos_of_ne_zero hb.ne'

theorem circlePair_symm (c d : CircleCoordinates) : circlePair c d = circlePair d c := by
  unfold circlePair
  ring

noncomputable def circlePairLinear (d : CircleCoordinates) : CircleCoordinates →ₗ[ℝ] ℝ where
  toFun c := circlePair c d
  map_add' c e := by simp [circlePair]; ring
  map_smul' r c := by simp [circlePair]; ring

@[simp] theorem circlePairLinear_apply (c d : CircleCoordinates) :
    circlePairLinear d c = circlePair c d := rfl

private theorem circlePair_sum_smul (a : Fin 4 → ℝ) (C : Fin 4 → CircleCoordinates) (d : CircleCoordinates) :
    circlePair (∑ i, a i • C i) d = ∑ i, a i * circlePair (C i) d := by
  rw [← circlePairLinear_apply, map_sum]
  simp only [map_smul, circlePairLinear_apply, smul_eq_mul]

/-- Four mutually tangent unit circles, labeled independently of their bends.
The positive total bend selects the packing orientation. -/
structure CircleFrame where
  circle : Fin 4 → CircleCoordinates
  unit : ∀ i, CircleUnit (circle i)
  tangent : Pairwise fun i j => CircleTangent (circle i) (circle j)
  oriented : 0 < ∑ i, circle i 0

namespace CircleFrame

@[simp] theorem gram (F : CircleFrame) (i j : Fin 4) :
    circlePair (F.circle i) (F.circle j) = if i = j then 1 else -1 := by
  split
  · subst j; exact F.unit i
  · exact F.tangent ‹_›

theorem gram_sum (F : CircleFrame) (a : Fin 4 → ℝ) (j : Fin 4) :
    circlePair (∑ i, a i • F.circle i) (F.circle j) = 2 * a j - ∑ i, a i := by
  rw [circlePair_sum_smul]
  have he (i : Fin 4) : a i * circlePair (F.circle i) (F.circle j) =
      (if i = j then 2 * a i else 0) - a i := by
    rw [gram]
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

theorem independent (F : CircleFrame) : LinearIndependent ℝ F.circle := by
  refine Fintype.linearIndependent_iff.mpr fun a ha j => ?_
  have h (i : Fin 4) : 2 * a i - ∑ k, a k = 0 := by
    rw [← F.gram_sum, ha]
    simp [circlePair]
  have hs : ∑ k, a k = 0 := by
    simp only [Fin.sum_univ_four] at h ⊢
    linarith only [h 0, h 1, h 2, h 3]
  linarith only [h j, hs]

noncomputable def basis (F : CircleFrame) : Basis (Fin 4) ℝ CircleCoordinates :=
  basisOfLinearIndependentOfCardEqFinrank F.independent (by simp)

@[simp] theorem basis_apply (F : CircleFrame) (i : Fin 4) : F.basis i = F.circle i := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

private theorem expand (F : CircleFrame) (c : CircleCoordinates) :
    ∑ i, (F.basis.repr c i) • F.circle i = c := by
  simpa only [basis_apply] using F.basis.sum_repr c

theorem eq_of_pairings (F : CircleFrame) {c d : CircleCoordinates}
    (h : ∀ i, circlePair c (F.circle i) = circlePair d (F.circle i)) : c = d := by
  let a := F.basis.repr c
  let b := F.basis.repr d
  have he (i : Fin 4) : 2 * a i - (∑ j, a j) = 2 * b i - (∑ j, b j) := by
    rw [← F.gram_sum, ← F.gram_sum, F.expand, F.expand]
    exact h i
  have hs : (∑ j, a j) = ∑ j, b j := by
    simp only [Fin.sum_univ_four] at he ⊢
    linarith only [he 0, he 1, he 2, he 3]
  have hab (i : Fin 4) : a i = b i := by linarith only [he i, hs]
  rw [← F.expand c, ← F.expand d]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • F.circle i) (hab i)

theorem norm_pairings (F : CircleFrame) (c : CircleCoordinates) :
    4 * circlePair c c =
      2 * (∑ i, circlePair (F.circle i) c ^ 2) - (∑ i, circlePair (F.circle i) c)^2 := by
  let a := F.basis.repr c
  have he (i : Fin 4) : circlePair (F.circle i) c = 2 * a i - ∑ j, a j := by
    rw [circlePair_symm, ← F.gram_sum, F.expand]
  have hn := circlePair_sum_smul a F.circle c
  rw [F.expand] at hn
  simp_rw [he] at hn ⊢
  rw [hn]
  simp only [Fin.sum_univ_four]
  ring

theorem descartes (F : CircleFrame) :
    2 * (∑ i, (F.circle i 0) ^ 2) - (∑ i, F.circle i 0) ^ 2 = 0 := by
  let p : CircleCoordinates := fun i => if i = 3 then -2 else 0
  have he (i : Fin 4) : circlePair (F.circle i) p = F.circle i 0 := by
    simp [circlePair, p]
    ring
  have hn := F.norm_pairings p
  simp_rw [he] at hn
  simpa [circlePair, p] using hn.symm

end CircleFrame
end Kontorovich.ApollonianLocalGlobal
