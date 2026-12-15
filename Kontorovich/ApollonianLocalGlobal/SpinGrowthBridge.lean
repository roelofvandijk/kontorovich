module


public import Kontorovich.ApollonianLocalGlobal.ChamberFaces
public import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
public import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two reflection cosets and the comparison of Descartes height with Cartan radius. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal.Growth

open scoped Matrix

abbrev G := ↥(bkAppendixH3Subgroup 1)
abbrev State := G × Bool

def point (z : State) : RealQuad :=
  let x := decodeSpin (bisectorHyperbolicAction z.1.val (encodeSpin (fun _ => 1)))
  if z.2 then realReflect 0 x else x

theorem point_word (z : State) : ∃ w, point z = realOrbit (fun _ => 1) w := by
  rcases z with ⟨⟨g, hg⟩, b⟩
  rw [spin_level_one] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  let a : bkAppendixGroup := ⟨k, hk⟩
  have he : decodeSpin (bisectorHyperbolicAction (bkAppendixSpinEmbedding k)
      (encodeSpin (fun _ => 1))) = realOrbit (fun _ => 1) (spinWord a) := by
    rw [decodeSpin_action a _ (encodeSpin_hermitian _), decodeSpin_encodeSpin]
  cases b
  · exact ⟨spinWord a, he⟩
  · refine ⟨spinWord a ++ [0], ?_⟩
    change realReflect 0 (decodeSpin (bisectorHyperbolicAction (bkAppendixSpinEmbedding k)
      (encodeSpin (fun _ => 1)))) = _
    simp only [he, realOrbit, List.foldl_append]
    rfl

theorem move_exists (i : Fin 4) :
    ∃ k : G, ∀ X : BisectorMatrix, Xᴴ = X →
      decodeSpin (bisectorHyperbolicAction k.val X) =
        realReflect 0 (realReflect i (decodeSpin X)) := by
  obtain ⟨g, hg, h⟩ := spin_pair_lift i 0
  refine ⟨⟨bkAppendixSpinEmbedding g, ?_⟩, ?_⟩
  · rw [spin_level_one]
    exact ⟨g, hg, rfl⟩
  intro X hX
  let a : bkAppendixGroup := ⟨g, hg⟩
  rw [decodeSpin_action a X hX]
  apply chamber_real_eq (spinWord a) [i, 0]
  intro v
  exact spinForm_injective (((spinWord_spec a).2 v).symm.trans (h v))

def move (i : Fin 4) : G := (move_exists i).choose

private theorem move_spec (i : Fin 4) (X : BisectorMatrix) (hX : Xᴴ = X) :
    decodeSpin (bisectorHyperbolicAction (move i).val X) =
      realReflect 0 (realReflect i (decodeSpin X)) :=
  (move_exists i).choose_spec X hX

def step (i : Fin 4) (z : State) : State :=
  if z.2 then ((move i)⁻¹ * z.1, false) else (move i * z.1, true)

theorem step_inv (i : Fin 4) : Function.Involutive (step i) := by
  rintro ⟨g, b⟩
  cases b <;> simp [step, ← mul_assoc]

private theorem action_mul (g k : BisectorSL2) (X : BisectorMatrix) :
    bisectorHyperbolicAction (g * k) X =
      bisectorHyperbolicAction g (bisectorHyperbolicAction k X) := by
  simp [bisectorHyperbolicAction, Matrix.mul_assoc]

theorem point_step (i : Fin 4) (z : State) : point (step i z) = realReflect i (point z) := by
  rcases z with ⟨g, b⟩
  let X := encodeSpin (fun _ => 1)
  have herm (k : BisectorSL2) : (bisectorHyperbolicAction k X)ᴴ =
      bisectorHyperbolicAction k X := by
    simp [bisectorHyperbolicAction, Matrix.mul_assoc, X, encodeSpin_hermitian]
  cases b
  · simp only [step, point, Bool.false_eq_true, ite_false, ite_true, Subgroup.coe_mul]
    change realReflect 0 (decodeSpin (bisectorHyperbolicAction
      ((move i).val * g.val) X)) = realReflect i (decodeSpin (bisectorHyperbolicAction g.val X))
    rw [action_mul, move_spec i _ (herm _), realReflect_twice]
  · simp only [step, point, ite_true, Subgroup.coe_mul, Subgroup.coe_inv]
    change decodeSpin (bisectorHyperbolicAction ((move i).val⁻¹ * g.val) X) =
      realReflect i (realReflect 0 (decodeSpin (bisectorHyperbolicAction g.val X)))
    have he := move_spec i
      (bisectorHyperbolicAction ((move i).val⁻¹ * g.val) X) (herm _)
    rw [← action_mul, ← mul_assoc, mul_inv_cancel, one_mul] at he
    rw [he, realReflect_twice, realReflect_twice]

private theorem frobenius_eq_two_of_unitary (g : BisectorSL2)
    (hg : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1) :
    bisectorFrobeniusSq g = 2 := by
  have he (i : Fin 2) : Complex.normSq (g 0 i) + Complex.normSq (g 1 i) = 1 := by
    have h := congrArg (fun M : BisectorMatrix => (M i i).re) hg
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.mul_re] at h
    simp only [Complex.normSq_apply]
    linarith only [h]
  unfold bisectorFrobeniusSq
  rw [Finset.sum_comm, Fin.sum_univ_two]
  norm_num only [Fin.sum_univ_two, he]

theorem radial_frobenius (A : BisectorCartan) (g : BisectorSL2) :
    Real.exp (A.radial g) ≤ bisectorFrobeniusSq g ∧
      bisectorFrobeniusSq g ≤ 2 * Real.exp (A.radial g) := by
  have he (r : ℝ) : Real.exp (r / 2)^2 = Real.exp r := by
    rw [pow_two, ← Real.exp_add, add_halves]
  by_cases hp : 0 < A.radial g
  · rw [spin_cartan_height A g hp (bisectorEulerSection_unitary _).2
      (bisectorEulerSection_unitary _).2, he, he]
    have hn := Real.exp_monotone (show -(A.radial g) ≤ A.radial g by linarith)
    constructor <;> linarith only [hn, Real.exp_pos (-(A.radial g))]
  · have hr : A.radial g = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg g)
    have hu : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 := by
      by_contra hn
      exact hp ((A.radial_pos g).2 hn)
    norm_num [hr, frobenius_eq_two_of_unitary g hu]

private theorem decode_smul (t : ℝ) (X : BisectorMatrix) :
    decodeSpin (t • X) = t • decodeSpin X := by
  funext i
  fin_cases i <;>
    norm_num [decodeSpin, Matrix.smul_apply, Complex.smul_re, Complex.smul_im,
      Pi.smul_apply, smul_eq_mul] <;> ring

private theorem height_smul (t : ℝ) (x : RealQuad) :
    realHeight (t • x) = t * realHeight x := by
  simp only [realHeight, Pi.smul_apply, smul_eq_mul]
  ring

private theorem reflect_smul (t : ℝ) (x : RealQuad) :
    realReflect 0 (t • x) = t • realReflect 0 x :=
  map_smul (realOrbitLinear [0]) t x

private theorem frobenius_le_height :
    ∃ C : ℝ, 0 < C ∧ ∀ z : State,
      bisectorFrobeniusSq z.1.val ≤ C * realHeight (point z) := by
  let X := chamberInteriorPoint
  let a := (X 0 0).re
  let D := 2 + 2 * Complex.normSq (X 0 1) + a^2
  let t := (Real.sqrt 8)⁻¹
  have hX : bisectorHyperbolicPoint X := chamberInteriorPoint_hyperbolic
  have ha : 0 < a := hX.2.1
  have hD : 0 < D := by
    change 0 < 2 + 2 * Complex.normSq (X 0 1) + a^2
    linarith only [Complex.normSq_nonneg (X 0 1), sq_nonneg a]
  have ht : 0 < t := by unfold t; positivity
  refine ⟨6 * t * D / a, by positivity, ?_⟩
  rintro ⟨g, b⟩
  let Y := bisectorHyperbolicAction g.val (encodeSpin (fun _ => 1))
  let tr := ((bisectorHyperbolicAction g.val X) 0 0).re +
    ((bisectorHyperbolicAction g.val X) 1 1).re
  have hY : bisectorHyperbolicAction g.val X = t • Y := by
    change bisectorHyperbolicAction g.val chamberInteriorPoint = _
    rw [chamberInteriorPoint_eq_scaled]
    exact map_smul (spinActionLinear g.val) t (encodeSpin (fun _ => 1))
  have hs : chamberScore (decodeSpin (bisectorHyperbolicAction g.val X)) ≤
      t * realHeight (point (g, b)) := by
    rw [hY, decode_smul]
    cases b
    · simp [point, Y, height_smul, chamberScore]
    · simp [point, Y, height_smul, reflect_smul, chamberScore]
  have htr : tr ≤ 6 * (t * realHeight (point (g, b))) :=
    (trace_chamberScore _ (bisectorHyperbolicAction_point g.val hX)).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hF : a * bisectorFrobeniusSq g.val ≤ D * tr := by
    have h0 := bisectorRowForm_coercive hX (g.val 0 0) (g.val 0 1)
    have h1 := bisectorRowForm_coercive hX (g.val 1 0) (g.val 1 1)
    simpa only [bisectorFrobeniusSq, Fin.sum_univ_two, tr, bisectorHyperbolicAction_diagonal,
      mul_add] using add_le_add h0 h1
  calc
    bisectorFrobeniusSq g.val ≤ D * tr / a :=
      (le_div_iff₀ ha).2 ((mul_comm _ _).le.trans hF)
    _ ≤ D * (6 * (t * realHeight (point (g, b)))) / a :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htr hD.le) ha.le
    _ = (6 * t * D / a) * realHeight (point (g, b)) := by ring

private theorem height_le_frobenius (z : State) :
    realHeight (point z) ≤ (60 * spinSize (fun _ => 1)) * bisectorFrobeniusSq z.1.val := by
  rcases z with ⟨⟨g, hg⟩, b⟩
  rw [spin_level_one] at hg
  obtain ⟨k, hk, rfl⟩ := hg
  let a : bkAppendixGroup := ⟨k, hk⟩
  let Y := bisectorHyperbolicAction (bkAppendixSpinEmbedding k) (encodeSpin (fun _ => 1))
  let B := 6 * spinSize (fun _ => 1) * bisectorFrobeniusSq (bkAppendixSpinEmbedding k)
  have he : decodeSpin Y =
      fun i => (orbit (fun _ => 1) (spinWord a) i : ℝ) := by
    rw [show decodeSpin Y = realOrbit (fun _ => 1) (spinWord a) from by
      dsimp only [Y]
      rw [decodeSpin_action a _ (encodeSpin_hermitian _), decodeSpin_encodeSpin]]
    simpa only [Int.cast_one] using spinChamber_realOrbit_intCast (fun _ => 1) (spinWord a)
  have hp (i : Fin 4) : |decodeSpin Y i| ≤ B := by
    rw [he]
    exact spin_output_height k _ (spinWord_spec a).2 (fun _ => 1) i
  have hb : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hc (i : Fin 4) := abs_le.mp (hp i)
  cases b
  · change realHeight (decodeSpin Y) ≤ _
    unfold realHeight
    linarith only [hb, hc 0, hc 1, hc 2, hc 3]
  · change realHeight (realReflect 0 (decodeSpin Y)) ≤ _
    rw [realHeight_reflect]
    unfold realFace realHeight
    linarith only [hc 0, hc 1, hc 2, hc 3]

theorem height_compare (A : BisectorCartan) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : State,
      Real.exp (A.radial z.1.val) ≤ C * realHeight (point z) ∧
        realHeight (point z) ≤ C * Real.exp (A.radial z.1.val) := by
  obtain ⟨D, hD, hlow⟩ := frobenius_le_height
  let S := spinSize (fun _ => 1)
  have hS : 0 ≤ S := by
    unfold S spinSize
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨max D (120 * S), hD.trans_le (le_max_left _ _), ?_⟩
  intro z
  have h := radial_frobenius A z.1.val
  have hp : 0 < realHeight (point z) :=
    pos_of_mul_pos_right ((Real.exp_pos _).trans_le (h.1.trans (hlow z))) hD.le
  constructor
  · exact h.1.trans ((hlow z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le))
  · calc
      realHeight (point z) ≤ (60 * S) * bisectorFrobeniusSq z.1.val := height_le_frobenius z
      _ ≤ (60 * S) * (2 * Real.exp (A.radial z.1.val)) :=
        mul_le_mul_of_nonneg_left h.2 (by positivity)
      _ = (120 * S) * Real.exp (A.radial z.1.val) := by ring
      _ ≤ max D (120 * S) * Real.exp (A.radial z.1.val) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Kontorovich.ApollonianLocalGlobal.Growth
