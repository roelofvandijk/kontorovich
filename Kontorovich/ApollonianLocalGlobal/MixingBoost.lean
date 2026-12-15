module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import all Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three noncompact one-parameter subgroups of the spin group for BK (4.7). -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

universe u

local instance (priority := low) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The noncompact generators obtained by replacing `sin t` by `-I * sinh t`
and `cos t` by `cosh t` in the compact curves. -/
@[expose] public def bkBoostMatrix (i : Fin 3) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := Real.cosh t
  let s : ℂ := Real.sinh t
  if i = 0 then !![c + s, 0; 0, c - s]
  else if i = 1 then !![c, -Complex.I * s; Complex.I * s, c]
  else !![c, s; s, c]

public theorem bkBoostMatrix_det (i : Fin 3) (t : ℝ) : (bkBoostMatrix i t).det = 1 := by
  have hc := Real.cosh_sq_sub_sinh_sq t
  fin_cases i <;> apply Complex.ext <;>
    norm_num [bkBoostMatrix, Matrix.det_fin_two_of, -Complex.ofReal_cosh,
      -Complex.ofReal_sinh, -Complex.cosh_add_sinh, -Complex.cosh_sub_sinh] <;>
    first | rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] | nlinarith

@[expose] public def bkBoost (i : Fin 3) (t : ℝ) : BKSpinGroup :=
  Matrix.SpecialLinearGroup.mk (bkBoostMatrix i t) (bkBoostMatrix_det i t)

@[expose] public def bkBoostDerivative {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (i : Fin 3) (v : V) : V :=
  deriv (fun t : ℝ => ρ.operator (bkBoost i t) v) 0

public theorem bkBoost_zero (i : Fin 3) : bkBoost i 0 = 1 := by
  apply Subtype.ext
  change bkBoostMatrix i 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [bkBoostMatrix]

public theorem bkBoost_add (i : Fin 3) (s t : ℝ) :
    bkBoost i (s + t) = bkBoost i s * bkBoost i t := by
  apply Subtype.ext
  change bkBoostMatrix i (s + t) = bkBoostMatrix i s * bkBoostMatrix i t
  ext a b
  apply Complex.ext <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [bkBoostMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cosh_add, Real.sinh_add, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      -Complex.cosh_add_sinh, -Complex.cosh_sub_sinh, -Real.cosh_add_sinh,
      -Real.sinh_add_cosh] <;> ring
  rw [← Real.cosh_sub_sinh s, ← Real.cosh_sub_sinh t]
  ring

public theorem bkBoost_zero_matrix (t : ℝ) :
    (bkBoost 0 t : Matrix (Fin 2) (Fin 2) ℂ) = !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)] := by
  change bkBoostMatrix 0 t = _
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [bkBoostMatrix, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      ← Complex.ofReal_add, ← Complex.ofReal_sub]

@[expose] public def bkBoostGen (i : Fin 3) : Fin 2 → Fin 2 → ℂ :=
  if i = 0 then !![1, 0; 0, -1]
  else if i = 1 then !![0, -Complex.I; Complex.I, 0] else !![0, 1; 1, 0]

public theorem bkBoost_entries_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun t : ℝ => bkSpinEntries (bkBoost i t)) (bkBoostGen i) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ)) 0 0 := by
    simpa [Function.comp_def, -Complex.ofReal_cosh] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cosh 0)
  have hs : HasDerivAt (fun t : ℝ => (Real.sinh t : ℂ)) 1 0 := by
    simpa [Function.comp_def, -Complex.ofReal_sinh] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sinh 0)
  rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
  change HasDerivAt (fun t => bkBoostMatrix i t a b) (bkBoostGen i a b) 0
  fin_cases i
  · have hplus : HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ) + (Real.sinh t : ℂ)) 1 0 :=
      by ((convert (by simpa only [zero_add] using hc.add hs) using 1))
    have hminus : HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ) - (Real.sinh t : ℂ)) (-1) 0 :=
      by ((convert (by simpa only [zero_sub] using hc.sub hs) using 1))
    fin_cases a <;> fin_cases b <;>
      simp [bkBoostMatrix, bkBoostGen, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
        -Complex.cosh_add_sinh, -Complex.cosh_sub_sinh] <;>
      first | exact hplus | exact hminus | exact hasDerivAt_const 0 0
  · fin_cases a <;> fin_cases b <;>
      simp [bkBoostMatrix, bkBoostGen, -Complex.ofReal_cosh, -Complex.ofReal_sinh] <;>
      first | exact hc | simpa using hs.const_mul (-Complex.I) | simpa using hs.const_mul Complex.I
  · fin_cases a <;> fin_cases b <;>
      simp [bkBoostMatrix, bkBoostGen, -Complex.ofReal_cosh, -Complex.ofReal_sinh] <;>
      first | exact hc | exact hs

end Kontorovich.ApollonianLocalGlobal
