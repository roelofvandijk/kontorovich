module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
public import Kontorovich.ApollonianLocalGlobal.SpinBoundaryData
public import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.CapRadius
import Kontorovich.ApollonianLocalGlobal.ChamberDomain
import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Kontorovich.ApollonianLocalGlobal.SpinChamber
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two endpoint conventions in (4.9)–(4.10)

For the Euler sections used here, the forward endpoint of the inverse
is the antipode of the image of the north pole under the right section.
The product of boundary masses in (4.10) uses the inverse endpoint.
Testing both north-pole images against the same small cap about the
cusp (0, 4/5, 3/5) instead gives an empty set despite positive cap mass.
-/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

private lemma bk_realOrbit_decode_one_nonneg (w : List (Fin 4)) (j : Fin 4) :
    0 ≤ realOrbit (decodeSpin (1 : BisectorMatrix)) w j := by
  obtain ⟨r, hr, _, he, _⟩ := realOrbit_reduce w
  rw [← he]
  let P (x : RealQuad) (i : Fin 4) : Prop :=
    (∀ k, 0 ≤ x k) ∧ 0 ≤ -realFace x i ∧ ∀ k, k ≠ i → -realFace x i ≤ realFace x k
  have step (y : RealQuad) (i : Fin 4) (hy : ∀ k, 0 ≤ y k)
      (hi : 0 ≤ realFace y i) (hpair : ∀ k, k ≠ i → 0 ≤ realFace y i + realFace y k) :
      P (realReflect i y) i := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp [realReflect]; unfold realFace at hi; linarith [hy i]
      · simpa [realReflect, hk] using hy k
    · rwa [realReflect_face_self, neg_neg]
    · intro k hk
      rw [realReflect_face_self, realReflect_face_of_ne y hk]
      linarith [hpair k hk]
  have follow (v : List (Fin 4)) {y : RealQuad} {i : Fin 4}
      (hv : (i :: v).IsChain (· ≠ ·)) (hy : P y i) :
      ∀ k, 0 ≤ realOrbit y v k := by
    induction v generalizing y i with
    | nil => exact hy.1
    | cons m v ih =>
      have hmi : m ≠ i := hv.rel.symm
      have hm : 0 ≤ realFace y m := by linarith [hy.2.1, hy.2.2 m hmi]
      refine ih hv.tail (step y m hy.1 hm fun k hkm => ?_)
      by_cases hki : k = i
      · subst k; linarith [hy.2.2 m hmi]
      · linarith [hy.2.1, hy.2.2 k hki]
  have hx0 : ∀ k, 0 ≤ decodeSpin (1 : BisectorMatrix) k := by
    intro k; fin_cases k <;> norm_num [decodeSpin, Matrix.one_apply]
  have hf0 : ∀ k, 0 ≤ realFace (decodeSpin (1 : BisectorMatrix)) k := by
    intro k; fin_cases k <;> norm_num [realFace, realHeight, decodeSpin, Matrix.one_apply]
  cases r with
  | nil => exact hx0 j
  | cons i r =>
    exact follow r hr (step _ i hx0 (hf0 i) fun k _ => add_nonneg (hf0 i) (hf0 k)) j

private lemma bk_twist_unitary (u : ℝ) :
    bisectorTwistDiagonal u * (bisectorTwistDiagonal u)ᴴ = 1 ∧
      (bisectorTwistDiagonal u)ᴴ * bisectorTwistDiagonal u = 1 := by
  have hz : Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) = 1 := by
    have h : (2 * (Real.pi : ℂ) * (u : ℂ)) = ((2 * Real.pi * u : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
  have hz' : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) *
      Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) = 1 := by rw [mul_comm, hz]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [bisectorTwistDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hz, hz']

private lemma bk_cartan_diag_sq (t : ℝ) :
    bisectorCartanDiagonal t * bisectorCartanDiagonal t =
      (Real.exp t : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-t) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [bisectorCartanDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [← Complex.exp_add]; congr 1; ring

private lemma bk_cartan_diag_herm (t : ℝ) :
    (bisectorCartanDiagonal t)ᴴ = bisectorCartanDiagonal t := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [bisectorCartanDiagonal, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]

private lemma bk_cartan_left_gram (A : BisectorCartan) {g : BisectorSL2}
    (hp : 0 < A.radial g) :
    (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.left g) +
        (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.left g)) := by
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let D := bisectorCartanDiagonal (A.radial g)
  let T := bisectorTwistDiagonal (A.twist g)
  have hL := bisectorEulerSection_unitary (A.left g)
  have hR := bisectorEulerSection_unitary (A.right g)
  have hT := (bk_twist_unitary (A.twist g)).1
  have h1 : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ = L * (D * D) * Lᴴ := by
    rw [A.decomposition g hp]
    calc (L * D * T * Rᴴ) * (L * D * T * Rᴴ)ᴴ
        = L * D * T * (Rᴴ * R) * Tᴴ * Dᴴ * Lᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = L * D * (T * Tᴴ) * Dᴴ * Lᴴ := by
          rw [hR.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L * (D * D) * Lᴴ := by
          rw [hT, Matrix.mul_one, bk_cartan_diag_herm]; simp only [Matrix.mul_assoc]; rfl
  rw [h1, bk_cartan_diag_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL.1, bisectorEulerSection_projector]

private lemma bk_cartan_right_gram (A : BisectorCartan) {g : BisectorSL2}
    (hp : 0 < A.radial g) :
    (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.right g) +
        (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.right g)) := by
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let D := bisectorCartanDiagonal (A.radial g)
  let T := bisectorTwistDiagonal (A.twist g)
  have hL := bisectorEulerSection_unitary (A.left g)
  have hR := bisectorEulerSection_unitary (A.right g)
  have hT := (bk_twist_unitary (A.twist g)).2
  have hTD : Tᴴ * (D * D) * T = D * D := by
    have hcomm : Tᴴ * (D * D) = (D * D) * Tᴴ := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [T, D, bisectorTwistDiagonal, bisectorCartanDiagonal, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm]
    rw [hcomm, Matrix.mul_assoc, hT, Matrix.mul_one]
  have h1 : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = R * (D * D) * Rᴴ := by
    rw [A.decomposition g hp]
    calc (L * D * T * Rᴴ)ᴴ * (L * D * T * Rᴴ)
        = R * Tᴴ * Dᴴ * (Lᴴ * L) * D * T * Rᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = R * (Tᴴ * (D * D) * T) * Rᴴ := by
          rw [hL.2, Matrix.mul_one, bk_cartan_diag_herm]; simp only [Matrix.mul_assoc]; rfl
      _ = R * (D * D) * Rᴴ := by rw [hTD]
  rw [h1, bk_cartan_diag_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR.1, bisectorEulerSection_projector]

private lemma bk_cartan_radial_inv_pos (A : BisectorCartan) {g : BisectorSL2}
    (hp : 0 < A.radial g) : 0 < A.radial g⁻¹ := by
  rw [A.radial_pos]
  intro heq
  apply (A.radial_pos g).mp hp
  have hmul' : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
    change ((g⁻¹ * g : BisectorSL2) : BisectorMatrix) = 1; simp
  calc (g : BisectorMatrix)ᴴ * (g : BisectorMatrix)
      = (g : BisectorMatrix)ᴴ * (1 : BisectorMatrix) * (g : BisectorMatrix) := by simp
    _ = (g : BisectorMatrix)ᴴ * (((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
          ((g⁻¹ : BisectorSL2) : BisectorMatrix)) * (g : BisectorMatrix) := by rw [heq]
    _ = ((g : BisectorMatrix)ᴴ * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ) *
          (((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix)) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        have h1 : (g : BisectorMatrix)ᴴ * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, hmul', Matrix.conjTranspose_one]
        rw [h1, hmul', Matrix.one_mul]

private lemma bk_spinLine_idempotent (x : BisectorSphere) :
    spinLine x * spinLine x = spinLine x := by
  rw [← bisectorEulerSection_projector x]
  let R := bisectorEulerSection x
  have hR := (bisectorEulerSection_unitary x).2
  have hJ : (!![1, 0; 0, 0] : BisectorMatrix) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  calc R * !![1, 0; 0, 0] * Rᴴ * (R * !![1, 0; 0, 0] * Rᴴ)
      = R * !![1, 0; 0, 0] * (Rᴴ * R) * !![1, 0; 0, 0] * Rᴴ := by simp only [Matrix.mul_assoc]
    _ = R * (!![1, 0; 0, 0] * !![1, 0; 0, 0]) * Rᴴ := by
        rw [hR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = R * !![1, 0; 0, 0] * Rᴴ := by rw [hJ]

/-- For every `g ∈ bkAppendixH3Subgroup 1` with `0 < A.radial g`, the left Cartan direction lies
in the upper `y`-hemisphere `0 ≤ (A.left g).val 1`. -/
theorem bkAppendix_left_y_nonneg (A : BisectorCartan) {g : BisectorSL2}
    (hg : g ∈ bkAppendixH3Subgroup 1) (hp : 0 < A.radial g) :
    0 ≤ (A.left g).val 1 := by
  rw [spin_level_one] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  have hdec := decodeSpin_action ⟨k, hk⟩ (1 : BisectorMatrix) (by simp)
  have him_nn : 0 ≤ (((bkAppendixSpinEmbedding k : BisectorMatrix) *
      (bkAppendixSpinEmbedding k : BisectorMatrix)ᴴ) 0 1).im := by
    have h3 : 0 ≤ decodeSpin (bisectorHyperbolicAction (bkAppendixSpinEmbedding k) 1) 3 := by
      rw [hdec]; exact bk_realOrbit_decode_one_nonneg (spinWord ⟨k, hk⟩) 3
    simp only [bisectorHyperbolicAction, Matrix.mul_one, decodeSpin] at h3
    norm_num at h3
    linarith
  have him_eq : (((bkAppendixSpinEmbedding k : BisectorMatrix) *
      (bkAppendixSpinEmbedding k : BisectorMatrix)ᴴ) 0 1).im =
      (Real.exp (A.radial (bkAppendixSpinEmbedding k)) -
        Real.exp (-A.radial (bkAppendixSpinEmbedding k))) *
        (A.left (bkAppendixSpinEmbedding k)).val 1 / 2 := by
    rw [bk_cartan_left_gram A hp]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, spinLine, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, EuclideanSpace.equiv, Fin.isValue]
    norm_num
    ring
  have hdiff : 0 < Real.exp (A.radial (bkAppendixSpinEmbedding k)) -
      Real.exp (-A.radial (bkAppendixSpinEmbedding k)) := by
    have h1 : Real.exp (-A.radial (bkAppendixSpinEmbedding k)) <
        Real.exp (A.radial (bkAppendixSpinEmbedding k)) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  nlinarith [him_nn, him_eq, hdiff]

/-- Exact antipodal relation between `A.left g⁻¹` and `A.right g` under `BisectorCartan`. -/
theorem bisectorCartan_left_inv (A : BisectorCartan) {g : BisectorSL2}
    (hp : 0 < A.radial g) :
    A.left g⁻¹ = sphereNeg (A.right g) := by
  have hpi := bk_cartan_radial_inv_pos A hp
  let P := spinLine (A.right g)
  let Q : BisectorMatrix :=
    (Real.exp (-A.radial g) : ℂ) • P + (Real.exp (A.radial g) : ℂ) • (1 - P)
  have hP2 : P * P = P := bk_spinLine_idempotent (A.right g)
  have hQmul : Q * ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) = 1 := by
    rw [bk_cartan_right_gram A hp]
    have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP2, sub_self]
    have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP2, sub_self]
    have h1P2 : (1 - P) * (1 - P) = 1 - P := by rw [Matrix.sub_mul, Matrix.one_mul, hP1, sub_zero]
    have he1 : (Real.exp (-A.radial g) : ℂ) * (Real.exp (A.radial g) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have he2 : (Real.exp (A.radial g) : ℂ) * (Real.exp (-A.radial g) : ℂ) = 1 := by
      rw [mul_comm, he1]
    change ((Real.exp (-A.radial g) : ℂ) • P + (Real.exp (A.radial g) : ℂ) • (1 - P)) *
      ((Real.exp (A.radial g) : ℂ) • P + (Real.exp (-A.radial g) : ℂ) • (1 - P)) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, he1, one_smul, hP2,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP1, smul_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1P, smul_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, he2, one_smul, h1P2]
    abel
  have hinv_gram : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ = Q := by
    have hmul : (g : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
      change ((g * g⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp
    have hmul' : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
      change ((g⁻¹ * g : BisectorSL2) : BisectorMatrix) = 1; simp
    have h1 : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) *
        (((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ) = 1 := by
      calc (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) *
            (((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ)
          = (g : BisectorMatrix)ᴴ * ((g : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)) *
              ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ := by simp only [Matrix.mul_assoc]
        _ = (g : BisectorMatrix)ᴴ * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ := by
            rw [hmul, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.conjTranspose_mul, hmul', Matrix.conjTranspose_one]
    calc ((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ
        = 1 * (((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ) :=
          (Matrix.one_mul _).symm
      _ = Q * ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) *
            (((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ) := by
          rw [hQmul]
      _ = Q * ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix) *
            (((g⁻¹ : BisectorSL2) : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ)) :=
          Matrix.mul_assoc _ _ _
      _ = Q := by rw [h1, Matrix.mul_one]
  have heq : (Real.exp (A.radial g⁻¹) : ℂ) • spinLine (A.left g⁻¹) +
      (Real.exp (-A.radial g⁻¹) : ℂ) • (1 - spinLine (A.left g⁻¹)) =
      (Real.exp (A.radial g) : ℂ) • spinLine (sphereNeg (A.right g)) +
        (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (sphereNeg (A.right g))) := by
    rw [← bk_cartan_left_gram A hpi, hinv_gram]
    dsimp [Q, P]
    rw [spinLine_neg, sub_sub_cancel, add_comm]
  have htr := congrArg (fun M : BisectorMatrix => M.trace.re) heq
  have htr_1m (v : BisectorSphere) : (1 - spinLine v).trace = 1 := by
    rw [Matrix.trace_sub, spinLine_trace]; norm_num [Matrix.trace_fin_two]
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, spinLine_trace, htr_1m, mul_one,
    Complex.add_re, Complex.ofReal_re] at htr
  have hrad : A.radial g⁻¹ = A.radial g := by
    have hprod : (Real.exp (A.radial g⁻¹) - Real.exp (A.radial g)) *
        (1 - Real.exp (-(A.radial g⁻¹ + A.radial g))) = 0 := by
      have ha : Real.exp (A.radial g⁻¹) * Real.exp (-(A.radial g⁻¹ + A.radial g)) =
          Real.exp (-A.radial g) := by rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (A.radial g) * Real.exp (-(A.radial g⁻¹ + A.radial g)) =
          Real.exp (-A.radial g⁻¹) := by rw [← Real.exp_add]; congr 1; ring
      linear_combination htr - ha + hb
    have hpos : 0 < 1 - Real.exp (-(A.radial g⁻¹ + A.radial g)) := by
      have : Real.exp (-(A.radial g⁻¹ + A.radial g)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    exact Real.exp_injective (by rcases mul_eq_zero.mp hprod with h0 | h0 <;> linarith)
  rw [hrad] at heq
  have hlin : ((Real.exp (A.radial g) - Real.exp (-A.radial g) : ℝ) : ℂ) •
      (spinLine (A.left g⁻¹) - spinLine (sphereNeg (A.right g))) = 0 := by
    have hsub := sub_eq_zero.mpr heq
    rw [← hsub]
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hne : ((Real.exp (A.radial g) - Real.exp (-A.radial g) : ℝ) : ℂ) ≠ 0 := by
    have hlt : Real.exp (-A.radial g) < Real.exp (A.radial g) := Real.exp_lt_exp.mpr (by linarith)
    exact_mod_cast (sub_pos.mpr hlt).ne'
  exact spinLine_injective (sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left hne))

/-- For every `g ∈ bkAppendixH3Subgroup 1` with `0 < A.radial g`, the right Cartan direction lies
in the lower `y`-hemisphere `(A.right g).val 1 ≤ 0`. -/
theorem bkAppendix_right_y_nonpos (A : BisectorCartan) {g : BisectorSL2}
    (hg : g ∈ bkAppendixH3Subgroup 1) (hp : 0 < A.radial g) :
    (A.right g).val 1 ≤ 0 := by
  have hnn := bkAppendix_left_y_nonneg A ((bkAppendixH3Subgroup 1).inv_mem hg)
    (bk_cartan_radial_inv_pos A hp)
  rw [bisectorCartan_left_inv A hp] at hnn
  change 0 ≤ -(A.right g).val 1 at hnn
  linarith

/-- The parabolic cusp `(0, 4/5, 3/5) ∈ BisectorSphere` corresponding to `z = 2i`, fixed by the
third Appendix A generator `g₂ = !![1 + 2i, 4; 1, 1 - 2i]`. -/
def bkCusp2i : BisectorSphere :=
  ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 4 / 5, 3 / 5], by
    have hsq : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 4 / 5, 3 / 5]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin 3, (![0, 4 / 5, 3 / 5] : Fin 3 → ℝ) i ^ 2 = 1
      norm_num [Fin.sum_univ_three]
    have h1 : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 4 / 5, 3 / 5]‖ = 1 := by
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 4 / 5, 3 / 5])]
    simpa [Metric.mem_sphere, dist_zero_right] using h1⟩

/-- The third Appendix A generator is parabolic and fixes `bkCusp2i`. -/
theorem bkCusp2i_parabolic :
    ∃ g ∈ bkAppendixH3Subgroup 1, g.val ≠ 1 ∧ (g.val - 1) ^ 2 = 0 ∧
      g.val * spinLine bkCusp2i = spinLine bkCusp2i := by
  classical
  have hmem : bkAppendixSpinEmbedding (bkAppendixGenerator 2) ∈ bkAppendixH3Subgroup 1 := by
    rw [spin_level_one]
    exact ⟨bkAppendixGenerator 2,
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(2, false, false), Finset.mem_univ _, rfl⟩), rfl⟩
  have hM : (bkAppendixSpinEmbedding (bkAppendixGenerator 2)).val =
      (!![1 + 2 * Complex.I, 4; 1, 1 - 2 * Complex.I] : BisectorMatrix) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, bkAppendixGenerator,
        bkAppendixMatrix, RingHom.mapMatrix_apply, GaussianInt.toComplex_def₂]
  have hP : spinLine bkCusp2i =
      (!![(4 : ℂ) / 5, (2 : ℂ) / 5 * Complex.I; -(2 : ℂ) / 5 * Complex.I, (1 : ℂ) / 5] : BisectorMatrix) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [spinLine, bkCusp2i, EuclideanSpace.equiv]
  refine ⟨_, hmem, ?_, ?_, ?_⟩
  · intro he
    have h10 := congrArg (fun M : BisectorMatrix => M 1 0) (hM.symm.trans he)
    norm_num [Matrix.one_apply] at h10
  · rw [hM]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  · rw [hM, hP]
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]

def rawBisectorBall (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (Φ Ψ : Set BisectorSphere) (I : BisectorArc) (T : ℝ) : Set BisectorSL2 :=
  {g | g ∈ Γ ∧ 0 < A.radial g ∧ A.left g ∈ Φ ∧ A.right g ∈ Ψ ∧
    A.twist g ∈ bisectorArc I ∧ bisectorFrobeniusSq g < T}

/-- For any `t ≤ 1/5` and any `T : ℝ`, the bisector ball with both caps centered at `bkCusp2i`
of radius `t` is empty. -/
theorem rawBisectorBall_cusp2i_empty (A : BisectorCartan) {t : ℝ} (ht : t ≤ 1 / 5) (T : ℝ) :
    rawBisectorBall (bkAppendixH3Subgroup 1) A
      (bisectorCap bkCusp2i t) (bisectorCap bkCusp2i t) bisectorFullArc T = ∅ := by
  ext g
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hg, hrad, _, hright, _, _⟩
  have hle : (A.right g).val 1 ≤ 0 := bkAppendix_right_y_nonpos A hg hrad
  have hdist : dist (A.right g).val bkCusp2i.val < t := hright
  have hcoord : |(A.right g).val 1 - bkCusp2i.val 1| ≤ dist (A.right g).val bkCusp2i.val := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ((A.right g).val - bkCusp2i.val) 1
  have hval : bkCusp2i.val 1 = 4 / 5 := by
    change ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 4 / 5, 3 / 5]) 1 = 4 / 5
    rfl
  rw [hval] at hcoord
  linarith [(abs_le.mp hcoord).1, hdist, ht, hle]

/-- Testing both north-pole images without reflecting the second cap does not give the product of forward boundary masses. -/
theorem raw_right_bisector_formula_false :
    ¬ (∀ (A : BisectorCartan)
      (δ D κ : ℝ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν],
      bisectorFiniteSideDomain (bkAppendixH3Subgroup 1) →
      (∃ g ∈ (bkAppendixH3Subgroup 1), (g : BisectorMatrix) = -1) →
      (∀ T : ℝ, {g : BisectorSL2 | g ∈ (bkAppendixH3Subgroup 1) ∧ bisectorFrobeniusSq g < T}.Finite) →
      δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A → 1 < δ → δ < 2 →
      bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν → 0 ≤ D → 0 < κ →
      ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧
      ∀ (x y : BisectorSphere) (r u : ℝ),
        0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
        bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
        ∀ T : ℝ, T₀ ≤ T →
        |((rawBisectorBall (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc T).ncard : ℝ) -
          c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * bisectorFullArc.length * T^δ| ≤ B * T^θ) := by
  intro H
  obtain ⟨A⟩ := apollonian_spin_cartan
  let δ := bisectorCriticalExponent (bkAppendixH3Subgroup 1) A
  obtain ⟨hδ₁, hδ₂⟩ := apollonian_critical_exponent_bounds A
  obtain ⟨_, ν, hprob, hν, _, _, hparab⟩ := spin_boundary_probability_and_cap_bound A δ rfl hδ₁ hδ₂
  let _ : IsProbabilityMeasure ν := hprob
  obtain ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, hcount⟩ :=
    H A δ 32 (1 / 2) ν spin_finite_domain spin_base_center (spin_height_finite 1)
      rfl hδ₁ hδ₂ hν (by norm_num) (by norm_num)
  let f : BisectorSphere → ℝ := fun y => 10 * dist y bkCusp2i
  have hf : Measurable f := (continuous_const.mul (continuous_id.dist continuous_const)).measurable
  obtain ⟨s, hs, hsbound⟩ := exists_level_boundary_sqrt ν f hf
  let t : ℝ := s / 10
  have ht_pos : 0 < t := by dsimp [t]; linarith [hs.1]
  have ht_le : t ≤ 1 / 5 := by dsimp [t]; linarith [hs.2]
  have hbd : bisectorCapBoundaryBound ν 32 (1 / 2) bkCusp2i t := by
    intro h hh _
    have hset : {y : BisectorSphere | |dist y bkCusp2i - t| ≤ h} =
        {y : BisectorSphere | |f y - s| ≤ 10 * h} := by
      ext y
      change |dist y bkCusp2i - s / 10| ≤ h ↔ |10 * dist y bkCusp2i - s| ≤ 10 * h
      have heq : 10 * dist y bkCusp2i - s = 10 * (dist y bkCusp2i - s / 10) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      constructor <;> intro h' <;> linarith
    rw [hset]
    refine (hsbound (10 * h) (by positivity)).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_eq_rpow h]
    have hsq10 : Real.sqrt 10 ≤ 4 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hpow_nn : 0 ≤ h ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh.le _
    nlinarith
  have hmass : 0 < (ν (bisectorCap bkCusp2i t)).toReal :=
    hparab bkCusp2i bkCusp2i_parabolic t ht_pos
  let Cpos : ℝ := c * (ν (bisectorCap bkCusp2i t)).toReal * (ν (bisectorCap bkCusp2i t)).toReal
  have hCpos : 0 < Cpos := by dsimp [Cpos]; positivity
  obtain ⟨W, hW⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hθδ)) ((B + 1) / Cpos)
  let T : ℝ := max T₀ W
  have hT₀' : T₀ ≤ T := le_max_left _ _
  have hTW : W ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have hgap := hW T hTW
  rw [Real.rpow_sub hTpos, div_le_div_iff₀ hCpos (Real.rpow_pos_of_pos hTpos θ)] at hgap
  have hcard := hcount bkCusp2i bkCusp2i t t ht_pos.le (by linarith) ht_pos.le (by linarith)
    hbd hbd T hT₀'
  rw [rawBisectorBall_cusp2i_empty A ht_le T, Set.ncard_empty] at hcard
  simp only [Nat.cast_zero, zero_sub, abs_neg, bisectorFullArc, mul_one] at hcard
  have hnn : 0 ≤ Cpos * T ^ δ := mul_nonneg hCpos.le (Real.rpow_nonneg hTpos.le _)
  rw [abs_of_nonneg hnn] at hcard
  have hTθ_pos : 0 < T ^ θ := Real.rpow_pos_of_pos hTpos θ
  nlinarith

end Kontorovich.ApollonianLocalGlobal
