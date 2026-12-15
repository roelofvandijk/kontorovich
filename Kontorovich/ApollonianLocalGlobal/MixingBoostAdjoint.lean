module

public import Kontorovich.ApollonianLocalGlobal.MixingBoostDeriv
import all Kontorovich.ApollonianLocalGlobal.MixingBoostDeriv
import all Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The diagonal boost mixes each transverse compact generator with one boost. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff InnerProductSpace Matrix
universe u

local instance (priority := low) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private def bkBoostCompactGen (i : Fin 3) : BoostEntries :=
  if i = 0 then !![Complex.I, 0; 0, -Complex.I]
  else if i = 1 then !![0, 1; -1, 0] else !![0, Complex.I; Complex.I, 0]

private theorem bkBoost_compact_entries_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun t : ℝ => bkSpinEntries (bkKCurve i t)) (bkBoostCompactGen i) 0 := by
  have hc : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_cos 0)
  have hs : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Real.hasDerivAt_sin 0)
  rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [bkSpinEntries, bkKCurve, bkKMatrix, bkBoostCompactGen,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · convert hc.add (hs.const_mul Complex.I) using 1; ring
  · exact hasDerivAt_const 0 0
  · exact hasDerivAt_const 0 0
  · convert hc.sub (hs.const_mul Complex.I) using 1; ring
  · exact hc
  · exact hs
  · convert hs.neg using 1
  · exact hc
  · exact hc
  · simpa using hs.const_mul Complex.I
  · simpa using hs.const_mul Complex.I
  · exact hc

public theorem bkBoost_neg (i : Fin 3) (t : ℝ) : bkBoost i (-t) = (bkBoost i t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← bkBoost_add, neg_add_cancel, bkBoost_zero])

private def bkBoostConjEntries (a : BKSpinGroup) : BoostEntries →L[ℝ] BoostEntries :=
  (bkBoostEntriesRight (bkSpinEntries a⁻¹)).comp (bkBoostEntriesLeft (bkSpinEntries a))

private theorem bkBoost_conj_entries (t : ℝ) :
    bkBoostConjEntries (bkBoost 0 t) (bkBoostCompactGen 0) = bkBoostCompactGen 0 ∧
    bkBoostConjEntries (bkBoost 0 t) (bkBoostCompactGen 1) =
      Real.cosh (2*t) • bkBoostCompactGen 1 + Real.sinh (2*t) • bkBoostGen 2 ∧
    bkBoostConjEntries (bkBoost 0 t) (bkBoostCompactGen 2) =
      Real.cosh (2*t) • bkBoostCompactGen 2 - Real.sinh (2*t) • bkBoostGen 1 := by
  have he (r : ℝ) : bkSpinEntries (bkBoost 0 r) = !![(Real.exp r : ℂ), 0; 0, (Real.exp (-r) : ℂ)] :=
    bkBoost_zero_matrix r
  have hp : Real.exp (2*t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  have hn : Real.exp (-(2*t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [show -(2*t) = -t + -t by ring, Real.exp_add]
  have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have happly (X : BoostEntries) :
      bkBoostConjEntries (bkBoost 0 t) X =
        bkBoostEntriesMul (bkBoostEntriesMul (bkSpinEntries (bkBoost 0 t)) X)
          (bkSpinEntries (bkBoost 0 (-t))) := by
    rw [bkBoost_neg]
    rfl
  have hsmul (r : ℝ) (X : BoostEntries) (x y : Fin 2) :
      (r • X) x y = (r : ℂ) * X x y := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [happly, he, he] <;> funext x y
  · apply Complex.ext <;> fin_cases x <;> fin_cases y <;>
      simp [bkBoostEntriesMul, bkBoostCompactGen, Fin.sum_univ_two, -Complex.ofReal_exp] <;>
      nlinarith
  · simp only [Pi.add_apply, hsmul]
    apply Complex.ext <;> fin_cases x <;> fin_cases y <;>
      simp [bkBoostEntriesMul, bkBoostCompactGen, bkBoostGen, Fin.sum_univ_two,
        -Complex.ofReal_exp, Real.cosh_eq, Real.sinh_eq, hp, hn] <;> nlinarith
  · simp only [Pi.sub_apply, hsmul]
    apply Complex.ext <;> fin_cases x <;> fin_cases y <;>
      simp [bkBoostEntriesMul, bkBoostCompactGen, bkBoostGen, Fin.sum_univ_two,
        -Complex.ofReal_exp, Real.cosh_eq, Real.sinh_eq, hp, hn] <;> nlinarith

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem bkBoost_action_generator_CLM (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (a : BKSpinGroup) :
    ∃ L : BoostEntries →L[ℝ] V,
      (∀ i, L (bkBoostConjEntries a (bkBoostCompactGen i)) = ρ.operator a (bkKDerivative ρ i v)) ∧
      (∀ i, L (bkBoostCompactGen i) = bkKDerivative ρ i (ρ.operator a v)) ∧
      (∀ i, L (bkBoostGen i) = bkBoostDerivative ρ i (ρ.operator a v)) := by
  let w := ρ.operator a v
  obtain ⟨U,F,hU,h1,hF,hFeq⟩ := bkSmoothVector_boost_translate ρ hv a 1
  let L := fderiv ℝ F (bkSpinEntries 1)
  have hc (i : Fin 3) : bkSpinEntries (bkKCurve i 0) ∈ U := by simpa [bkKCurve_zero] using h1
  have hb (i : Fin 3) : bkSpinEntries (bkBoost i 0) ∈ U := by simpa [bkBoost_zero] using h1
  refine ⟨L,?_,?_,?_⟩
  · intro i
    have d := (bkBoostConjEntries a).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (bkBoost_compact_entries_hasDerivAt_zero i)
    have hCurve : (⇑(bkBoostConjEntries a) ∘ fun r => bkSpinEntries (bkKCurve i r)) =
        fun r => bkSpinEntries (a * bkKCurve i r * a⁻¹) := by
      funext r
      rw [bkBoostEntriesMul_spin (a * bkKCurve i r), bkBoostEntriesMul_spin a]
      rfl
    rw [hCurve] at d
    have hC : bkSpinEntries (a * bkKCurve i 0 * a⁻¹) ∈ U := by
      simpa [bkKCurve_zero] using h1
    have d1 := bkBoost_orbit_hasDerivAt_of_extension ρ hU hC hF hFeq d
    rw [bkKCurve_zero, mul_one, mul_inv_cancel] at d1
    let T := (ρ.operator a).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have d2 := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (bkSmoothVector_kOrbit_differentiableAt ρ hv i).hasDerivAt
    have hRep : (⇑T ∘ fun r => ρ.operator (bkKCurve i r) v) =
        fun r => ρ.operator (a * bkKCurve i r * a⁻¹) w := by
      funext r
      change ρ.operator a (ρ.operator (bkKCurve i r) v) =
        ρ.operator (a * bkKCurve i r * a⁻¹) (ρ.operator a v)
      rw [← ρ.map_mul, ← ρ.map_mul, mul_assoc (a * bkKCurve i r) a⁻¹ a,
        inv_mul_cancel, mul_one]
    rw [hRep] at d2
    exact d1.unique d2
  · intro i
    have d := bkBoost_orbit_hasDerivAt_of_extension ρ hU (hc i) hF hFeq
      (bkBoost_compact_entries_hasDerivAt_zero i)
    rw [bkKCurve_zero] at d
    exact d.deriv.symm
  · intro i
    have d := bkBoost_orbit_hasDerivAt_of_extension ρ hU (hb i) hF hFeq
      (bkBoost_entries_hasDerivAt_zero i)
    rw [bkBoost_zero] at d
    exact d.deriv.symm

public theorem bkBoost_adjoint_kDerivative_zero (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (t : ℝ) :
    ρ.operator (bkBoost 0 t) (bkKDerivative ρ 0 v) =
      bkKDerivative ρ 0 (ρ.operator (bkBoost 0 t) v) := by
  obtain ⟨L,hL,hK,_⟩ := bkBoost_action_generator_CLM ρ hv (bkBoost 0 t)
  rw [← hL, (bkBoost_conj_entries t).1, hK]

public theorem bkBoost_adjoint_kDerivative_one (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (t : ℝ) :
    ρ.operator (bkBoost 0 t) (bkKDerivative ρ 1 v) =
      (Real.cosh (2*t) : ℂ) • bkKDerivative ρ 1 (ρ.operator (bkBoost 0 t) v) +
      (Real.sinh (2*t) : ℂ) • bkBoostDerivative ρ 2 (ρ.operator (bkBoost 0 t) v) := by
  obtain ⟨L,hL,hK,hB⟩ := bkBoost_action_generator_CLM ρ hv (bkBoost 0 t)
  rw [← hL, (bkBoost_conj_entries t).2.1, map_add, map_smul, map_smul, hK, hB]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]

public theorem bkBoost_adjoint_kDerivative_two (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (t : ℝ) :
    ρ.operator (bkBoost 0 t) (bkKDerivative ρ 2 v) =
      (Real.cosh (2*t) : ℂ) • bkKDerivative ρ 2 (ρ.operator (bkBoost 0 t) v) -
      (Real.sinh (2*t) : ℂ) • bkBoostDerivative ρ 1 (ρ.operator (bkBoost 0 t) v) := by
  obtain ⟨L,hL,hK,hB⟩ := bkBoost_action_generator_CLM ρ hv (bkBoost 0 t)
  rw [← hL, (bkBoost_conj_entries t).2.2, map_sub, map_smul, map_smul, hK, hB]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]

public theorem bkBoost_sinh_operator_boostDerivative_one (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (t : ℝ) :
    (Real.sinh (2*t) : ℂ) • ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 1 v) =
      bkKDerivative ρ 2 (ρ.operator (bkBoost 0 t) v) -
      (Real.cosh (2*t) : ℂ) • ρ.operator (bkBoost 0 t) (bkKDerivative ρ 2 v) := by
  have h := congrArg (ρ.operator (bkBoost 0 t))
    (bkBoost_adjoint_kDerivative_two ρ (bkSmoothVector_boost_translate ρ hv (bkBoost 0 t)) (-t))
  have hs : 2 * -t = -(2*t) := by ring
  simp only [bkBoost_neg, ← ρ.map_mul, mul_inv_cancel, inv_mul_cancel, ρ.map_one, hs,
    Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at h
  rw [map_add, map_smul, map_smul] at h
  rw [h]
  abel

public theorem bkBoost_sinh_operator_boostDerivative_two (ρ : BKUnitaryAction V) {v : V}
    (hv : bkSmoothVector ρ v) (t : ℝ) :
    (Real.sinh (2*t) : ℂ) • ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 2 v) =
      (Real.cosh (2*t) : ℂ) • ρ.operator (bkBoost 0 t) (bkKDerivative ρ 1 v) -
      bkKDerivative ρ 1 (ρ.operator (bkBoost 0 t) v) := by
  have h := congrArg (ρ.operator (bkBoost 0 t))
    (bkBoost_adjoint_kDerivative_one ρ (bkSmoothVector_boost_translate ρ hv (bkBoost 0 t)) (-t))
  have hs : 2 * -t = -(2*t) := by ring
  simp only [bkBoost_neg, ← ρ.map_mul, mul_inv_cancel, inv_mul_cancel, ρ.map_one, hs,
    Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at h
  rw [map_sub, map_smul, map_smul] at h
  rw [h]
  abel

end Kontorovich.ApollonianLocalGlobal
