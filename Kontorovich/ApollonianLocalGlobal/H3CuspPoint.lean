module
public import Kontorovich.ApollonianLocalGlobal.H3EndChart
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic.Linarith

/-! Sullivan §5, cusp at infinity. Rank one expands the transverse
coordinate with height. Rank two keeps both horizontal coordinates fixed. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def h3CuspPoint (r : ℝ) (z : BKH3Coordinates) : BKH3Coordinates :=
  (z.1.re • (1 : ℂ) + (Real.exp ((2-r) * z.2) * z.1.im) • Complex.I, Real.exp z.2)

private def hor (b : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight 1 + (b • Complex.imCLM).smulRight Complex.I

private theorem hor_det (b : ℝ) : (hor b).det = b := by
  change (hor b).toLinearMap.det = b
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [hor, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

private def flip (b : ℂ) : BKH3Coordinates →L[ℝ] BKH3Coordinates :=
  ((ContinuousLinearMap.fst ℝ ℂ ℝ) +
    (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight b).prod (-(ContinuousLinearMap.snd ℝ ℂ ℝ))

private theorem flip_det (b : ℂ) : |(flip b).det| = 1 := by
  have he : (flip b).comp (flip b) = ContinuousLinearMap.id ℝ BKH3Coordinates := by
    apply ContinuousLinearMap.ext
    intro x
    change (x.1 + x.2 • b + (-x.2) • b, - - x.2) = x
    simp
  have h : (flip b).det * (flip b).det = 1 := by
    rw [← LinearMap.det_comp]
    exact (congrArg ContinuousLinearMap.det he).trans LinearMap.det_id
  have hs : |(flip b).det| * |(flip b).det| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (flip b).det]

theorem h3_cusp_det (r : ℝ) (z : BKH3Coordinates) :
    |(fderiv ℝ (h3CuspPoint r) z).det| = Real.exp ((2-r)*z.2) * Real.exp z.2 := by
  let a := 2-r
  let b := Real.exp (a*z.2)
  let y := Real.exp z.2
  let T := ContinuousLinearMap.snd ℝ ℂ ℝ
  let X := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let Y := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let A := (hor b).prodMap (ContinuousLinearMap.mul ℝ ℝ (-y))
  let R := flip ((a * z.1.im) • Complex.I)
  have he : HasFDerivAt (fun w : BKH3Coordinates => Real.exp (a*w.2)) (b • (a • T)) z :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt z (a • T).hasFDerivAt
  have ht : HasFDerivAt (fun w : BKH3Coordinates => Real.exp w.2) (y • T) z :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt z T.hasFDerivAt
  have hh := ((X.hasFDerivAt.smul_const (1 : ℂ)).add
    ((he.mul Y.hasFDerivAt).smul_const Complex.I)).prodMk ht
  have hd : HasFDerivAt (h3CuspPoint r) (A.comp R) z := by
    convert hh using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · apply Complex.ext <;> simp [A,R,hor,flip,T,X,Y,a,b]
      <;> ring
    · simp [A,R,flip,T,y]
  rw [hd.fderiv]
  change |(A.toLinearMap.comp R.toLinearMap).det| = _
  rw [LinearMap.det_comp, abs_mul, show |R.toLinearMap.det| = 1 from flip_det _, mul_one]
  unfold A
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, LinearMap.det_ring]
  change |(hor b).det * (-y * 1)| = b * y
  rw [hor_det, mul_one, abs_mul, abs_neg, abs_of_pos (show 0 < b from Real.exp_pos _),
    abs_of_pos (show 0 < y from Real.exp_pos _)]

end Kontorovich.ApollonianLocalGlobal
