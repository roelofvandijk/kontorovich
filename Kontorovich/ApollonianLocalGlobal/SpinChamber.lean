module

public import Kontorovich.ApollonianLocalGlobal.RealChamber
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry
public import Kontorovich.ApollonianLocalGlobal.SpinVector
import Mathlib.LinearAlgebra.Matrix.Notation

/-! BK §4. Real Descartes coordinates for the Hermitian model. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix
open scoped Matrix

def decodeSpin (X : BisectorMatrix) : RealQuad :=
  let d := (X 0 1).im / 2
  let c := (X 1 1).re - d
  let b := (X 0 0).re / 4 - d
  ![b+c+d-(X 0 1).re, b, c, d]

def encodeSpin (x : RealQuad) : BisectorMatrix :=
  let t := -x 0 + x 1 + x 2 + x 3
  !![⟨4*(x 1+x 3),0⟩, ⟨t,2*x 3⟩;
     ⟨t,-2*x 3⟩, ⟨x 2+x 3,0⟩]

theorem decodeSpin_encodeSpin (x : RealQuad) : decodeSpin (encodeSpin x) = x := by
  funext i
  fin_cases i <;> norm_num [decodeSpin, encodeSpin]

theorem encodeSpin_hermitian (x : RealQuad) : (encodeSpin x)ᴴ = encodeSpin x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [encodeSpin, Matrix.conjTranspose_apply]

theorem encodeSpin_decodeSpin (X : BisectorMatrix) (hX : Xᴴ = X) :
    encodeSpin (decodeSpin X) = X := by
  have he (i j : Fin 2) : star (X j i) = X i j :=
    congrArg (fun M : BisectorMatrix => M i j) hX
  have h00 := congrArg Complex.im (he 0 0)
  have h11 := congrArg Complex.im (he 1 1)
  have h10re := congrArg Complex.re (he 1 0)
  have h10im := congrArg Complex.im (he 1 0)
  simp at h00 h11 h10re h10im
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [encodeSpin, decodeSpin] <;> linarith

private theorem decodeSpin_inj {X Y : BisectorMatrix} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (h : decodeSpin X = decodeSpin Y) : X = Y := by
  rw [← encodeSpin_decodeSpin X hX, ← encodeSpin_decodeSpin Y hY, h]

theorem encodeSpin_det (x : RealQuad) :
    (encodeSpin x).det = (-(2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) -
      realHeight x ^ 2) : ℝ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;> norm_num [encodeSpin, realHeight, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im] <;> ring

theorem encodeSpin_intCast (v : Quad) :
    encodeSpin (fun i => (v i : ℝ)) = (spinForm v).map GaussianInt.toComplex := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [encodeSpin, spinForm, GaussianInt.toComplex_def₂, Matrix.map_apply]

private theorem spinAction_complex (g : BKGaussianSL2) (X : SpinHermitianMatrix) :
    bisectorHyperbolicAction (bkAppendixSpinEmbedding g) (X.map GaussianInt.toComplex) =
      (spinAct g X).map GaussianInt.toComplex := by
  have hs (z : GaussianInt) : GaussianInt.toComplex (star z) = star (GaussianInt.toComplex z) := by
    rw [GaussianInt.toComplex_def₂, GaussianInt.toComplex_def₂]
    · simp; rfl
  change ((g.val.map GaussianInt.toComplex) * X.map GaussianInt.toComplex) *
    (g.val.map GaussianInt.toComplex)ᴴ = _
  apply Matrix.ext
  intro i j
  simp only [spinAct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    map_sum, map_mul, hs]

theorem spinChamber_realOrbit_intCast (v : Quad) (w : List (Fin 4)) :
    realOrbit (fun i => (v i : ℝ)) w = fun i => (orbit v w i : ℝ) := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    have h : realReflect i (fun j => (v j : ℝ)) = fun j => (reflect i v j : ℝ) := by
      funext j
      by_cases hj : j = i <;> simp [realReflect, realHeight, reflect, total, hj]
    change realOrbit (realReflect i (fun j => (v j : ℝ))) w = _
    rw [h, ih]
    rfl

def encodeSpinLinear : RealQuad →ₗ[ℝ] BisectorMatrix := by
  refine { toFun := encodeSpin, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [encodeSpin, Matrix.add_apply, Pi.add_apply, Complex.add_re, Complex.add_im] <;> ring
  · intro a x
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [encodeSpin, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.mul_re, Complex.mul_im] <;> ring

def spinActionLinear (g : BisectorSL2) : BisectorMatrix →ₗ[ℝ] BisectorMatrix := by
  refine { toFun := bisectorHyperbolicAction g, map_add' := ?_, map_smul' := ?_ }
  · intro X Y
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  · intro a X
    simp [bisectorHyperbolicAction]

def realOrbitLinear (w : List (Fin 4)) : RealQuad →ₗ[ℝ] RealQuad := by
  refine { toFun := fun x => realOrbit x w, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    induction w generalizing x y with
    | nil => rfl
    | cons i w ih =>
      change realOrbit (realReflect i (x+y)) w =
        realOrbit (realReflect i x) w + realOrbit (realReflect i y) w
      rw [show realReflect i (x+y) = realReflect i x + realReflect i y by
        funext j
        by_cases hj : j = i <;> simp [realReflect, realHeight, hj, Pi.add_apply]; ring]
      exact ih _ _
  · intro a x
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      change realOrbit (realReflect i (a • x)) w = a • realOrbit (realReflect i x) w
      rw [show realReflect i (a • x) = a • realReflect i x by
        funext j
        by_cases hj : j = i <;>
          simp [realReflect, realHeight, hj, Pi.smul_apply, smul_eq_mul]; ring]
      exact ih _

private theorem encodeSpin_action (g : bkAppendixGroup) (x : RealQuad) :
    bisectorHyperbolicAction (bkAppendixSpinEmbedding g.val) (encodeSpin x) =
      encodeSpin (realOrbit x (spinWord g)) := by
  let L := (spinActionLinear (bkAppendixSpinEmbedding g.val)).comp encodeSpinLinear
  let R := encodeSpinLinear.comp (realOrbitLinear (spinWord g))
  change L x = R x
  let e (i : Fin 4) : Quad := Pi.single i 1
  let E (i : Fin 4) : RealQuad := fun j => (e i j : ℝ)
  have he (i : Fin 4) : L (E i) = R (E i) := by
    change bisectorHyperbolicAction (bkAppendixSpinEmbedding g.val) (encodeSpin (E i)) =
      encodeSpin (realOrbit (E i) (spinWord g))
    rw [show E i = (fun j => (e i j : ℝ)) from rfl, encodeSpin_intCast,
      spinAction_complex, (spinWord_spec g).2, spinChamber_realOrbit_intCast, encodeSpin_intCast]
  have hx : (∑ i : Fin 4, x i • E i) = x := by
    funext j
    fin_cases j <;> simp [E, e, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum, map_smul, he]

theorem decodeSpin_action (g : bkAppendixGroup) (X : BisectorMatrix) (hX : Xᴴ = X) :
    decodeSpin (bisectorHyperbolicAction (bkAppendixSpinEmbedding g.val) X) =
      realOrbit (decodeSpin X) (spinWord g) := by
  rw [← decodeSpin_encodeSpin (realOrbit _ _), ← encodeSpin_action,
    encodeSpin_decodeSpin X hX]

end Kontorovich.ApollonianLocalGlobal
