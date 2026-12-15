module

public import Kontorovich.ApollonianLocalGlobal.H3HalfGroup
public import Kontorovich.ApollonianLocalGlobal.H3Chart
public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The negative half of the doubled chamber translates into the undoubled chamber. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix

/-- On Descartes coordinates, the half translation reflects across wall zero
and then interchanges the first two coordinates. -/
theorem bkH3HalfTranslation_decode {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    decodeSpin (h3Chart (bkH3Act bkH3HalfTranslation z)) =
      (realReflect 0 (decodeSpin (h3Chart z))) ∘ Equiv.swap (0 : Fin 4) 1 := by
  let x := decodeSpin (h3Chart z)
  have he : encodeSpin x = h3Chart z :=
    encodeSpin_decodeSpin _ (h3Chart_point hz).1
  rw [h3Chart_action _ hz, ← he, decodeSpin_encodeSpin]
  change decodeSpin (bkH3HalfTranslation.val * encodeSpin x * bkH3HalfTranslation.valᴴ) =
    realReflect 0 x ∘ Equiv.swap (0 : Fin 4) 1
  rw [bkH3HalfTranslation_matrix]
  funext i
  fin_cases i <;>
    norm_num [decodeSpin, encodeSpin, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      realReflect, realHeight, Function.comp_apply, Equiv.swap_apply_def] <;> ring

/-- Every point of the second closed half lands in the closed undoubled chamber. -/
theorem bkH3HalfTranslation_faces {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hd : ∀ i : Fin 4, i ≠ 0 →
      0 ≤ realFace (decodeSpin (h3Chart z)) i ∧
      0 ≤ realFace (decodeSpin (h3Chart z)) i + 2 * realFace (decodeSpin (h3Chart z)) 0)
    (h0 : realFace (decodeSpin (h3Chart z)) 0 ≤ 0) :
    ∀ i : Fin 4, 0 ≤ realFace (decodeSpin (h3Chart (bkH3Act bkH3HalfTranslation z))) i := by
  have hs (y : RealQuad) (i : Fin 4) :
      realFace (y ∘ Equiv.swap (0 : Fin 4) 1) i = realFace y (Equiv.swap (0 : Fin 4) 1 i) := by
    norm_num [realFace, realHeight, Function.comp_apply, Equiv.swap_apply_def]
    ring
  intro i
  rw [bkH3HalfTranslation_decode hz, hs]
  by_cases hi : Equiv.swap (0 : Fin 4) 1 i = 0
  · rw [hi, realReflect_face_self]
    exact neg_nonneg.mpr h0
  · rw [realReflect_face_of_ne _ hi]
    exact (hd _ hi).2

/-- In upper half-space coordinates the half translation adds two to the real part. -/
theorem bkH3HalfTranslation_act_eq (z : BKH3Coordinates) :
    bkH3Act bkH3HalfTranslation z = (z.1 + 2, z.2) := by
  have he (i j : Fin 2) :
      bkH3HalfTranslation i j = (!![1, 2; 0, 1] : BisectorMatrix) i j :=
    congrArg (fun M => M i j) bkH3HalfTranslation_matrix
  norm_num [bkH3Act, he]

end Kontorovich.ApollonianLocalGlobal
