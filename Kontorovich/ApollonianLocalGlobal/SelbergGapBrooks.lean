module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapLubotzky
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Kontorovich.ApollonianLocalGlobal.EffectiveSmooth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.Modular
import Mathlib.Tactic

/-!
# Brooks Smooth Test-Function Lift for Principal Congruence Quotients of `SL(2, ℤ)`

Reduces the discrete spectral gap hypothesis of `selberg_brooks_congruence_gap_of_sl2_gap`
to a uniform variational Selberg spectral gap `HasCongruenceSpectralGap N c_sel`
(`λ₁(Γ(N) \ ℍ) ≥ c_sel > 0`, `4 ∣ N`) via Brooks's smooth test-function lift (`1986`).
-/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter Topology
open scoped BigOperators Classical ContDiff MatrixGroups

noncomputable section

/-! ### 1. Hyperbolic area and the variational spectral gap -/

/-- The upper half-plane in real coordinates `(x, y)` with `y > 0`. -/
def upperHalfPlaneSet : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- The standard open fundamental domain of `PSL(2, ℤ)` in real coordinates. -/
def modularD0 : Set (ℝ × ℝ) :=
  {p | -1 / 2 < p.1 ∧ p.1 < 1 / 2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2}

/-- Squared modulus `|c z + d|²` of the Möbius denominator for `g ∈ SL(2, ℤ)` at `p = (x, y)`. -/
def mobiusDenom (g : SL(2, ℤ)) (p : ℝ × ℝ) : ℝ :=
  ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * p.2) ^ 2

/-- Möbius action of `SL(2, ℤ)` on `upperHalfPlaneSet` in real coordinates `(x, y)`. -/
def mobiusAct (g : SL(2, ℤ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((((g 0 0 : ℝ) * p.1 + (g 0 1 : ℝ)) * ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ)) +
      (g 0 0 : ℝ) * (g 1 0 : ℝ) * p.2 ^ 2) / mobiusDenom g p,
    p.2 / mobiusDenom g p)

/-- Squared hyperbolic gradient norm `y² ((∂_x v)² + (∂_y v)²)` at `p = (x, y)`. -/
def hypGradSq (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 * ((fderiv ℝ v p (1, 0)) ^ 2 + (fderiv ℝ v p (0, 1)) ^ 2)

/-- A chosen lift of an element of `(sl2CongruenceReduction N).range` to `SL(2, ℤ)`. -/
def congruenceLift (N : ℕ) (q : (sl2CongruenceReduction N).range) : SL(2, ℤ) :=
  q.2.choose

/-- Hyperbolic integral `∫_{𝒟⁰} F(x, y) dx dy / y²` over `modularD0`. -/
def hypIntegralD0 (F : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in modularD0, F p / p.2 ^ 2

/-- Canonical hyperbolic integral of a `Γ(N)`-invariant function over `Γ(N) \ ℍ`,
defined by summing over `Q_N = (sl2CongruenceReduction N).range` and dividing by `2`
to account for `±I`. -/
def congruenceIntegral (N : ℕ) [NeZero N] (F : ℝ × ℝ → ℝ) : ℝ :=
  (∑ q : (sl2CongruenceReduction N).range,
    hypIntegralD0 (fun p => F (mobiusAct (congruenceLift N q) p))) / 2

/-- Variational Selberg spectral gap `λ₁(Γ(N) \ ℍ) ≥ c_sel` on smooth `Γ(N)`-invariant
functions on `ℍ` that vanish high in every cusp and have mean zero on `Γ(N) \ ℍ`. -/
def HasCongruenceSpectralGap (N : ℕ) [NeZero N] (c_sel : ℝ) : Prop :=
  ∀ v : ℝ × ℝ → ℝ,
    ContDiffOn ℝ ∞ v upperHalfPlaneSet →
    (∀ γ ∈ (sl2CongruenceReduction N).ker, ∀ p ∈ upperHalfPlaneSet,
      v (mobiusAct γ p) = v p) →
    (∃ R : ℝ, 0 < R ∧ ∀ g : SL(2, ℤ), ∀ p : ℝ × ℝ, R ≤ p.2 → v (mobiusAct g p) = 0) →
    congruenceIntegral N v = 0 →
    c_sel * congruenceIntegral N (fun p => v p ^ 2) ≤
      congruenceIntegral N (hypGradSq v)

/-! ### 2. `SL(2, ℤ)` Möbius Action and Conformal Invariance -/

private def negId : SL(2, ℤ) := ModularGroup.S ^ 2

private lemma negId_apply (i j : Fin 2) : negId i j = if i = j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [negId, pow_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma negId_mul_self : negId * negId = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negId_apply]

private lemma negId_inv : negId⁻¹ = negId := inv_eq_of_mul_eq_one_right negId_mul_self

private lemma negId_comm (g : SL(2, ℤ)) : negId * g = g * negId := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negId_apply]

private lemma negId_ne_one : negId ≠ 1 := fun h => by
  have := congrArg (fun m : SL(2, ℤ) => m 0 0) h; simp [negId_apply] at this

private lemma isOpen_uhp : IsOpen upperHalfPlaneSet := isOpen_lt continuous_const continuous_snd

private lemma isOpen_modularD0 : IsOpen modularD0 :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        isOpen_uhp))

private lemma modularD0_im_gt {p : ℝ × ℝ} (hp : p ∈ modularD0) : 17 / 20 < p.2 := by
  have : p.1 ^ 2 < 1 / 4 := by nlinarith [hp.1, hp.2.1]
  nlinarith [hp.2.2.1, hp.2.2.2]

private lemma mobiusDenom_pos (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    0 < mobiusDenom g p := by
  unfold mobiusDenom
  by_cases hc : g 1 0 = 0
  · have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
    simp [hc, hd]
  · have : (g 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have : 0 < p.2 := hp; positivity

private lemma mobiusAct_mem_uhp (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    mobiusAct g p ∈ upperHalfPlaneSet := div_pos hp (mobiusDenom_pos g hp)

private lemma mobiusAct_negId (p : ℝ × ℝ) : mobiusAct negId p = p := by
  ext <;> simp [mobiusAct, mobiusDenom, negId_apply]

private lemma mobiusAct_one (p : ℝ × ℝ) : mobiusAct 1 p = p := by
  ext <;> simp [mobiusAct, mobiusDenom]

private lemma mobiusAct_T_zpow (k : ℤ) (p : ℝ × ℝ) :
    mobiusAct (ModularGroup.T ^ k) p = (p.1 + (k : ℝ), p.2) := by
  ext <;> simp [mobiusAct, mobiusDenom, ModularGroup.coe_T_zpow]

private lemma mobiusDenom_normSq (g : SL(2, ℤ)) (p : ℝ × ℝ) :
    Complex.normSq ((g 1 0 : ℂ) * Complex.equivRealProdCLM.symm p + (g 1 1 : ℂ)) =
      mobiusDenom g p := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.add_im, Complex.mul_im, Complex.equivRealProdCLM_symm_apply,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mobiusDenom]
  ring

private lemma mobiusAct_toComplex (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    Complex.equivRealProdCLM.symm (mobiusAct g p) =
      ((g 0 0 : ℂ) * Complex.equivRealProdCLM.symm p + (g 0 1 : ℂ)) /
        ((g 1 0 : ℂ) * Complex.equivRealProdCLM.symm p + (g 1 1 : ℂ)) := by
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  have hdet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by exact_mod_cast hdetZ
  have hden := mobiusDenom_normSq g p
  rw [div_eq_mul_inv]; apply Complex.ext
  · simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, hden]
    simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mobiusAct]; ring
  · simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, hden]
    simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mobiusAct]
    have h0 : mobiusDenom g p ≠ 0 := (mobiusDenom_pos g hp).ne'
    field_simp [h0]; linear_combination -p.2 * hdet

private lemma mobiusAct_mul (g h : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    mobiusAct (g * h) p = mobiusAct g (mobiusAct h p) := by
  apply Complex.equivRealProdCLM.symm.injective
  have hhp := mobiusAct_mem_uhp h hp
  rw [mobiusAct_toComplex (g * h) hp, mobiusAct_toComplex g hhp, mobiusAct_toComplex h hp]
  have hnz : ∀ (m : SL(2, ℤ)) {q : ℝ × ℝ}, q ∈ upperHalfPlaneSet →
      (m 1 0 : ℂ) * Complex.equivRealProdCLM.symm q + (m 1 1 : ℂ) ≠ 0 := fun m q hq h0 => by
    have := mobiusDenom_pos m hq; rw [← mobiusDenom_normSq m q, h0, map_zero] at this
    exact lt_irrefl 0 this
  have h1 := hnz h hp
  have h2 : (g 1 0 : ℂ) * (((h 0 0 : ℂ) * Complex.equivRealProdCLM.symm p + (h 0 1 : ℂ)) /
      ((h 1 0 : ℂ) * Complex.equivRealProdCLM.symm p + (h 1 1 : ℂ))) + (g 1 1 : ℂ) ≠ 0 := by
    rw [← mobiusAct_toComplex h hp]; exact hnz g hhp
  have h3 := hnz (g * h) hp
  set z : ℂ := Complex.equivRealProdCLM.symm p
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at h3 ⊢
  field_simp [h1, h2, h3]
  ring

private lemma mobiusAct_inv_mul (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    mobiusAct g⁻¹ (mobiusAct g p) = p := by
  rw [← mobiusAct_mul g⁻¹ g hp, inv_mul_cancel, mobiusAct_one]

private lemma mobiusAct_negId_mul (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    mobiusAct (negId * g) p = mobiusAct g p := by
  rw [mobiusAct_mul negId g hp, mobiusAct_negId]

private lemma mobiusAct_im_le_inv (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlaneSet) : (mobiusAct g p).2 ≤ 1 / p.2 := by
  have hy : 0 < p.2 := hp
  have hc2 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    nlinarith [sq_abs (g 1 0 : ℝ)]
  have hden : p.2 ^ 2 ≤ mobiusDenom g p := by
    unfold mobiusDenom
    nlinarith [sq_nonneg ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ)), sq_nonneg p.2]
  calc (mobiusAct g p).2 = p.2 / mobiusDenom g p := rfl
    _ ≤ p.2 / p.2 ^ 2 := div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hden
    _ = 1 / p.2 := by field_simp [hy.ne']

private lemma sl2_c_zero_cases (g : SL(2, ℤ)) (hc : g 1 0 = 0) :
    ∃ k : ℤ, g = ModularGroup.T ^ k ∨ g = negId * ModularGroup.T ^ k := by
  have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine ⟨g 0 1, Or.inl ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, h11, hc]
  · refine ⟨-(g 0 1), Or.inr ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        negId_apply, ModularGroup.coe_T_zpow, h00, h11, hc]

private lemma contDiffOn_mobiusAct (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (mobiusAct g) upperHalfPlaneSet := by
  have hden : ContDiff ℝ ∞ (mobiusDenom g) := by unfold mobiusDenom; fun_prop
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      ((g 0 0 : ℝ) * p.1 + (g 0 1 : ℝ)) * ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ)) +
        (g 0 0 : ℝ) * (g 1 0 : ℝ) * p.2 ^ 2) := by fun_prop
  exact (hnum.contDiffOn.div hden.contDiffOn fun _ hp => (mobiusDenom_pos g hp).ne').prodMk
    (contDiff_snd.contDiffOn.div hden.contDiffOn fun _ hp => (mobiusDenom_pos g hp).ne')

private lemma hasFDerivAt_mobiusAct (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    HasFDerivAt (mobiusAct g)
      (Complex.equivRealProdCLM.toContinuousLinearMap.comp
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ
          (1 / ((g 1 0 : ℂ) * Complex.equivRealProdCLM.symm p + (g 1 1 : ℂ)) ^ 2) 1).comp
          Complex.equivRealProdCLM.symm.toContinuousLinearMap)) p := by
  set z : ℂ := Complex.equivRealProdCLM.symm p
  set α : ℂ := 1 / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by exact_mod_cast hdetZ
  have hcz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := fun h0 => by
    have := mobiusDenom_pos g hp; rw [← mobiusDenom_normSq g p, h0, map_zero] at this
    exact lt_irrefl 0 this
  let M : ℂ → ℂ := fun w => ((g 0 0 : ℂ) * w + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * w + (g 1 1 : ℂ))
  have hM : HasDerivAt M α z := by
    have h1 : HasDerivAt (fun w : ℂ => (g 0 0 : ℂ) * w + (g 0 1 : ℂ)) (g 0 0 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w + (g 1 1 : ℂ)) (g 1 0 : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
    convert h1.div h2 hcz using 1; dsimp [α]; congr 1; linear_combination -hdet
  have hMf : HasFDerivAt M (ContinuousLinearMap.mulLeftRight ℝ ℂ α 1) z := by
    convert (hM.hasFDerivAt).restrictScalars ℝ using 1
    ext w; simp [ContinuousLinearMap.mulLeftRight_apply, mul_comm]
  have hcomp := Complex.equivRealProdCLM.hasFDerivAt.comp p
    (hMf.comp p Complex.equivRealProdCLM.symm.hasFDerivAt)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_uhp.mem_nhds hp] with q hq
  dsimp [Function.comp, M]; rw [← mobiusAct_toComplex g hq]; simp

private lemma hypGradSq_comp_mobius (g : SL(2, ℤ)) (v : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) (hv : DifferentiableAt ℝ v (mobiusAct g p)) :
    hypGradSq v (mobiusAct g p) = hypGradSq (fun w => v (mobiusAct g w)) p := by
  set α : ℂ := 1 / ((g 1 0 : ℂ) * Complex.equivRealProdCLM.symm p + (g 1 1 : ℂ)) ^ 2
  have hfd : fderiv ℝ (fun w => v (mobiusAct g w)) p =
      (fderiv ℝ v (mobiusAct g p)).comp
        (Complex.equivRealProdCLM.toContinuousLinearMap.comp
          ((ContinuousLinearMap.mulLeftRight ℝ ℂ α 1).comp
            Complex.equivRealProdCLM.symm.toContinuousLinearMap)) :=
    (hv.hasFDerivAt.comp p (hasFDerivAt_mobiusAct g hp)).fderiv
  have h10 : fderiv ℝ (fun w => v (mobiusAct g w)) p (1, 0) =
      α.re * fderiv ℝ v (mobiusAct g p) (1, 0) + α.im * fderiv ℝ v (mobiusAct g p) (0, 1) := by
    rw [hfd]
    have hs : Complex.equivRealProdCLM.symm ((1, 0) : ℝ × ℝ) = 1 := Complex.ext rfl rfl
    have hv1 : Complex.equivRealProdCLM α =
        α.re • ((1, 0) : ℝ × ℝ) + α.im • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.mulLeftRight_apply, hs, mul_one, hv1, map_add, map_smul, smul_eq_mul]
  have h01 : fderiv ℝ (fun w => v (mobiusAct g w)) p (0, 1) =
      (-α.im) * fderiv ℝ v (mobiusAct g p) (1, 0) + α.re * fderiv ℝ v (mobiusAct g p) (0, 1) := by
    rw [hfd]
    have hs : Complex.equivRealProdCLM.symm ((0, 1) : ℝ × ℝ) = Complex.I := Complex.ext rfl rfl
    have hv2 : Complex.equivRealProdCLM (α * Complex.I) =
        (-α.im) • ((1, 0) : ℝ × ℝ) + α.re • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.mulLeftRight_apply, hs, mul_one, hv2, map_add, map_smul, smul_eq_mul]
  have hnorm : α.re ^ 2 + α.im ^ 2 = 1 / (mobiusDenom g p) ^ 2 := by
    have : Complex.normSq α = α.re ^ 2 + α.im ^ 2 := by simp [Complex.normSq_apply, sq]
    rw [← this]; simp [α, mobiusDenom_normSq g p]
  unfold hypGradSq; rw [h10, h01]
  change (p.2 / mobiusDenom g p) ^ 2 * _ = _
  have hsq : ∀ dx dy : ℝ, (α.re * dx + α.im * dy) ^ 2 + (-α.im * dx + α.re * dy) ^ 2 =
      (α.re ^ 2 + α.im ^ 2) * (dx ^ 2 + dy ^ 2) := fun _ _ => by ring
  rw [hsq, hnorm]; ring

/-! ### 3. Smooth 1D Bumps, Partition of Unity `w₀`, `W₀`, `pBump`, and `PhiCut` -/

private def smoothStep (a b x : ℝ) : ℝ := Real.smoothTransition ((x - a) / (b - a))

private lemma contDiff_smoothStep (a b : ℝ) : ContDiff ℝ ∞ (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma smoothStep_mem_Icc (a b x : ℝ) : 0 ≤ smoothStep a b x ∧ smoothStep a b x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma smoothStep_eq_zero {a b x : ℝ} (hab : a < b) (hx : x ≤ a) : smoothStep a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le)

private lemma smoothStep_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) : smoothStep a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

private def eta0 (x : ℝ) : ℝ :=
  smoothStep (-3 / 4) (-1 / 4) x * (1 - smoothStep (1 / 4) (3 / 4) x)

private lemma contDiff_eta0 : ContDiff ℝ ∞ eta0 :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

private lemma eta0_mem_Icc (x : ℝ) : 0 ≤ eta0 x ∧ eta0 x ≤ 1 := by
  have h1 := smoothStep_mem_Icc (-3 / 4) (-1 / 4) x
  have h2 := smoothStep_mem_Icc (1 / 4) (3 / 4) x
  unfold eta0; exact ⟨by nlinarith, by nlinarith⟩

private lemma eta0_eq_zero_of_abs_ge {x : ℝ} (hx : 3 / 4 ≤ |x|) : eta0 x = 0 := by
  rcases le_abs.mp hx with h | h
  · have h1 := smoothStep_eq_one (by norm_num : (1 / 4 : ℝ) < 3 / 4) h
    rw [eta0, h1]; ring
  · have h1 := smoothStep_eq_zero (by norm_num : (-3 / 4 : ℝ) < -1 / 4) (by linarith : x ≤ -3 / 4)
    rw [eta0, h1]; ring

private lemma eta0_add_shift_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    eta0 x + eta0 (x - 1) = 1 := by
  rcases le_or_gt x (1 / 4) with h1 | h1
  · have hA := smoothStep_eq_one (by norm_num : (-3 / 4 : ℝ) < -1 / 4) (by linarith : -1 / 4 ≤ x)
    have hB := smoothStep_eq_zero (by norm_num : (1 / 4 : ℝ) < 3 / 4) h1
    have hC := eta0_eq_zero_of_abs_ge (by rw [abs_of_nonpos (by linarith)]; linarith : 3 / 4 ≤ |x - 1|)
    rw [hC, eta0, hA, hB]; ring
  · rcases le_or_gt x (3 / 4) with h2 | h2
    · have hA := smoothStep_eq_one (by norm_num : (-3 / 4 : ℝ) < -1 / 4) (by linarith : -1 / 4 ≤ x)
      have hB := smoothStep_eq_zero (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by linarith : x - 1 ≤ 1 / 4)
      have harg : (x - 1 - -3 / 4) / (-1 / 4 - -3 / 4) = (x - 1 / 4) / (3 / 4 - 1 / 4) := by ring
      rw [eta0, eta0, hA, hB]; unfold smoothStep; rw [harg]; ring
    · have hA := eta0_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith : 3 / 4 ≤ |x|)
      have hB := smoothStep_eq_one (by norm_num : (-3 / 4 : ℝ) < -1 / 4) (by linarith : -1 / 4 ≤ x - 1)
      have hC := smoothStep_eq_zero (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by linarith : x - 1 ≤ 1 / 4)
      rw [hA, eta0, hB, hC]; ring

private lemma eta0_tsum_int (x : ℝ) : (∑' k : ℤ, eta0 (x - (k : ℝ))) = 1 := by
  let n : ℤ := ⌊x⌋
  have hmem : ∀ k : ℤ, k ∉ ({n, n + 1} : Finset ℤ) → eta0 (x - (k : ℝ)) = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hfl := Int.floor_le x; have hlt := Int.lt_floor_add_one x
    apply eta0_eq_zero_of_abs_ge
    rcases lt_or_gt_of_ne hk.1 with h | h
    · have : (k : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ n - 1)
      rw [abs_of_pos (by linarith)]; linarith
    · have : (n : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  rw [tsum_eq_sum hmem, Finset.sum_pair (by omega : n ≠ n + 1)]
  have h1 := eta0_add_shift_one (sub_nonneg.mpr (Int.floor_le x))
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x))
  rw [show x - ((n + 1 : ℤ) : ℝ) = x - (n : ℝ) - 1 by push_cast; ring]
  exact h1

private lemma eta0_three_sum {x : ℝ} (hx1 : -3 / 4 < x) (hx2 : x < 3 / 4) :
    eta0 (x + 1) + eta0 x + eta0 (x - 1) = 1 := by
  have hmem : ∀ k : ℤ, k ∉ ({-1, 0, 1} : Finset ℤ) → eta0 (x - (k : ℝ)) = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    apply eta0_eq_zero_of_abs_ge
    by_cases hle : k ≤ -2
    · have : (k : ℝ) ≤ -2 := by exact_mod_cast hle
      rw [abs_of_pos (by linarith)]; linarith
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      rw [abs_of_nonpos (by linarith)]; linarith
  have hts := eta0_tsum_int x; rw [tsum_eq_sum hmem] at hts
  rw [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)] at hts
  simpa [sub_neg_eq_add, sub_zero, add_assoc] using hts

private def w0 (p : ℝ × ℝ) : ℝ :=
  (smoothStep (-3 / 4) (-1 / 2) p.1 * (1 - smoothStep (1 / 2) (3 / 4) p.1)) *
    (smoothStep (13 / 20) (17 / 20) p.2 * (1 - smoothStep (5 / 2) 3 p.2)) +
    eta0 p.1 * smoothStep 2 (5 / 2) p.2

private lemma contDiff_w0 : ContDiff ℝ ∞ w0 := by
  unfold w0
  exact (((contDiff_smoothStep _ _).comp contDiff_fst).mul
    (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_fst))).mul
    (((contDiff_smoothStep _ _).comp contDiff_snd).mul
      (contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd))) |>.add
    ((contDiff_eta0.comp contDiff_fst).mul ((contDiff_smoothStep _ _).comp contDiff_snd))

private lemma w0_nonneg (p : ℝ × ℝ) : 0 ≤ w0 p := by
  unfold w0
  exact add_nonneg
    (mul_nonneg
      (mul_nonneg (smoothStep_mem_Icc _ _ p.1).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ p.1).2))
      (mul_nonneg (smoothStep_mem_Icc _ _ p.2).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ p.2).2)))
    (mul_nonneg (eta0_mem_Icc p.1).1 (smoothStep_mem_Icc _ _ p.2).1)

private lemma w0_support_bounds {p : ℝ × ℝ} (hp : w0 p ≠ 0) :
    |p.1| < 3 / 4 ∧ 13 / 20 < p.2 := by
  refine ⟨by_contra fun h => hp ?_, by_contra fun h => hp ?_⟩
  · have habs : 3 / 4 ≤ |p.1| := not_lt.mp h
    have he := eta0_eq_zero_of_abs_ge habs
    rcases le_abs.mp habs with h1 | h1
    · have hs := smoothStep_eq_one (by norm_num : (1 / 2 : ℝ) < 3 / 4) h1
      unfold w0; rw [hs, he]; ring
    · have hs := smoothStep_eq_zero (by norm_num : (-3 / 4 : ℝ) < -1 / 2) (by linarith : p.1 ≤ -3 / 4)
      unfold w0; rw [hs, he]; ring
  · have hle : p.2 ≤ 13 / 20 := not_lt.mp h
    have hs1 := smoothStep_eq_zero (by norm_num : (13 / 20 : ℝ) < 17 / 20) hle
    have hs2 := smoothStep_eq_zero (by norm_num : (2 : ℝ) < 5 / 2) (by linarith : p.2 ≤ 2)
    simp [w0, hs1, hs2]

private lemma w0_ge_one_on_core {p : ℝ × ℝ} (hx : |p.1| ≤ 1 / 2)
    (hy1 : 17 / 20 ≤ p.2) (hy2 : p.2 ≤ 5 / 2) : 1 ≤ w0 p := by
  rw [abs_le] at hx; unfold w0
  rw [smoothStep_eq_one (by norm_num : (-3 / 4 : ℝ) < -1 / 2) (by linarith [hx.1] : -1 / 2 ≤ p.1),
    smoothStep_eq_zero (by norm_num : (1 / 2 : ℝ) < 3 / 4) hx.2,
    smoothStep_eq_one (by norm_num : (13 / 20 : ℝ) < 17 / 20) hy1,
    smoothStep_eq_zero (by norm_num : (5 / 2 : ℝ) < 3) hy2]
  linarith [mul_nonneg (eta0_mem_Icc p.1).1 (smoothStep_mem_Icc 2 (5 / 2) p.2).1]

private lemma w0_eq_eta0_of_ge_three {p : ℝ × ℝ} (hy : 3 ≤ p.2) : w0 p = eta0 p.1 := by
  have h1 := smoothStep_eq_one (by norm_num : (5 / 2 : ℝ) < 3) hy
  have h2 := smoothStep_eq_one (by norm_num : (2 : ℝ) < 5 / 2) (by linarith : 5 / 2 ≤ p.2)
  simp [w0, h1, h2]

/-! ### 4. Uniform Local Finiteness, `W₀`, `pBump`, and `PhiCut` -/

private lemma sl2BoxSet_finite (M : ℕ) :
    ({g : SL(2, ℤ) | ∀ i j : Fin 2, |g⁻¹ i j| ≤ (M : ℤ)}).Finite := by
  let f : SL(2, ℤ) → (Fin 2 → Fin 2 → ℤ) := fun g i j => g⁻¹ i j
  have hf : Function.Injective f := fun g₁ g₂ h =>
    inv_injective (by ext i j; exact congrFun (congrFun h i) j)
  refine ((Set.Finite.pi fun _ : Fin 2 => Set.Finite.pi fun _ : Fin 2 =>
    Set.finite_Icc (-(M : ℤ)) (M : ℤ)).preimage hf.injOn).subset fun g hg i _ j _ =>
      abs_le.mp (hg i j)

private def sl2Box (M : ℕ) : Finset SL(2, ℤ) := (sl2BoxSet_finite M).toFinset

private lemma sl2_cd_bound {Rx yLo yHi : ℝ} (hyLo : 0 < yLo)
    {p : ℝ × ℝ} (hpx : |p.1| ≤ Rx) (hpy1 : yLo ≤ p.2) (hpy2 : p.2 ≤ yHi)
    {h : SL(2, ℤ)} (hy' : 13 / 20 < (mobiusAct h p).2) :
    |(h 1 0 : ℝ)| ≤ 2 * yHi / yLo ^ 2 + 1 ∧
      |(h 1 1 : ℝ)| ≤ 2 * yHi + (2 * yHi / yLo ^ 2 + 1) * Rx + 1 := by
  have hp : p ∈ upperHalfPlaneSet := hyLo.trans_le hpy1
  have hden_pos := mobiusDenom_pos h hp
  have hden_lt : mobiusDenom h p < 2 * yHi := by
    have := (lt_div_iff₀ hden_pos).mp hy'; linarith
  set c : ℝ := (h 1 0 : ℝ); set d : ℝ := (h 1 1 : ℝ)
  have hc2 : c ^ 2 ≤ 2 * yHi / yLo ^ 2 := by
    refine (le_div_iff₀ (sq_pos_of_pos hyLo)).mpr ?_
    have hcy : (c * p.2) ^ 2 ≤ mobiusDenom h p := by unfold mobiusDenom; linarith [sq_nonneg (c * p.1 + d)]
    calc c ^ 2 * yLo ^ 2 ≤ c ^ 2 * p.2 ^ 2 := by gcongr
      _ = (c * p.2) ^ 2 := by ring
      _ ≤ 2 * yHi := hcy.trans hden_lt.le
  have hc_le : |c| ≤ 2 * yHi / yLo ^ 2 + 1 := by nlinarith [sq_abs c, abs_nonneg c]
  have hcx1 : |c * p.1 + d| ≤ 2 * yHi + 1 := by
    have hcx : (c * p.1 + d) ^ 2 ≤ 2 * yHi := by
      unfold mobiusDenom at hden_lt; linarith [sq_nonneg (c * p.2)]
    nlinarith [sq_abs (c * p.1 + d), abs_nonneg (c * p.1 + d)]
  have hyHi0 : 0 ≤ yHi := by linarith
  have htri : |d| ≤ |c * p.1 + d| + |c| * |p.1| := by
    calc |d| = |(c * p.1 + d) - c * p.1| := by ring_nf
      _ ≤ |c * p.1 + d| + |c * p.1| := abs_sub _ _
      _ = |c * p.1 + d| + |c| * |p.1| := by rw [abs_mul]
  have hmul : |c| * |p.1| ≤ (2 * yHi / yLo ^ 2 + 1) * Rx :=
    mul_le_mul hc_le hpx (abs_nonneg _) (by positivity)
  exact ⟨hc_le, by linarith⟩

private lemma sl2_ab_bound {Rx yLo C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D) (hyLo : 0 < yLo)
    {p : ℝ × ℝ} (hpx : |p.1| ≤ Rx) (hpy1 : yLo ≤ p.2)
    {h : SL(2, ℤ)} (hc_le : |(h 1 0 : ℝ)| ≤ C) (hd_le : |(h 1 1 : ℝ)| ≤ D)
    (hx' : |(mobiusAct h p).1| < 3 / 4) :
    |(h 0 0 : ℝ)| ≤ C + 1 / yLo + 1 ∧
      |(h 0 1 : ℝ)| ≤ max (Rx + 1) ((C + 1 / yLo + 1) * D + 1) := by
  set a : ℝ := (h 0 0 : ℝ); set b : ℝ := (h 0 1 : ℝ); set c : ℝ := (h 1 0 : ℝ); set d : ℝ := (h 1 1 : ℝ)
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.property
  have hdet : a * d - b * c = 1 := by dsimp [a, b, c, d]; exact_mod_cast hdetZ
  have hden_pos := mobiusDenom_pos h (hyLo.trans_le hpy1)
  by_cases hc0 : h 1 0 = 0
  · have hcR : c = 0 := by simp [c, hc0]
    have hdet' : h 0 0 * h 1 1 = 1 := by rw [hc0, mul_zero, sub_zero] at hdetZ; exact hdetZ
    have ha1 : |a| = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet' with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp [a, h0]
    have hd1 : |d| = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet' with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [d, h1]
    have hx_eq : (mobiusAct h p).1 = p.1 + b * d := by
      have hdsq : d ^ 2 = 1 := by rw [← sq_abs, hd1]; norm_num
      unfold mobiusAct mobiusDenom
      change ((a * p.1 + b) * (c * p.1 + d) + a * c * p.2 ^ 2) /
          ((c * p.1 + d) ^ 2 + (c * p.2) ^ 2) = p.1 + b * d
      have had : a * d = 1 := by rw [hcR, mul_zero, sub_zero] at hdet; exact hdet
      rw [hcR]; simp only [zero_mul, zero_add, mul_zero, add_zero, hdsq, zero_pow two_ne_zero, div_one]
      linear_combination p.1 * had
    have hb_le : |b| ≤ Rx + 1 := by
      have : |b * d| ≤ |p.1 + b * d| + |p.1| := by
        calc |b * d| = |(p.1 + b * d) - p.1| := by ring_nf
          _ ≤ |p.1 + b * d| + |p.1| := abs_sub _ _
      rw [abs_mul, hd1, mul_one, ← hx_eq] at this; linarith
    refine ⟨?_, hb_le.trans (le_max_left _ _)⟩
    rw [ha1]; have : 0 < 1 / yLo := by positivity
    linarith
  · have hc1 : (1 : ℝ) ≤ |c| := by dsimp [c]; exact_mod_cast Int.one_le_abs hc0
    have hident : c * (mobiusAct h p).1 = a - (c * p.1 + d) / mobiusDenom h p := by
      have hnum : c * ((a * p.1 + b) * (c * p.1 + d) + a * c * p.2 ^ 2) =
          a * ((c * p.1 + d) ^ 2 + (c * p.2) ^ 2) - (c * p.1 + d) := by
        linear_combination -(c * p.1 + d) * hdet
      have hden_eq : mobiusDenom h p = (c * p.1 + d) ^ 2 + (c * p.2) ^ 2 := rfl
      change c * (((a * p.1 + b) * (c * p.1 + d) + a * c * p.2 ^ 2) / mobiusDenom h p) = _
      rw [mul_div_assoc', hnum, sub_div, ← hden_eq, mul_div_cancel_right₀ _ hden_pos.ne']
    have hterm : |(c * p.1 + d) / mobiusDenom h p| ≤ 1 / yLo := by
      rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hyLo]
      have hamgm : 2 * |c * p.1 + d| * (|c| * p.2) ≤ mobiusDenom h p := by
        unfold mobiusDenom; change _ ≤ (c * p.1 + d) ^ 2 + (c * p.2) ^ 2
        have hsq2 : (|c| * p.2) ^ 2 = (c * p.2) ^ 2 := by rw [mul_pow, sq_abs]; ring
        nlinarith [sq_nonneg (|c * p.1 + d| - |c| * p.2), sq_abs (c * p.1 + d), hsq2]
      have hcy : yLo ≤ |c| * p.2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hcy (abs_nonneg (c * p.1 + d))
      nlinarith [abs_nonneg (c * p.1 + d)]
    have ha_le : |a| ≤ C + 1 / yLo + 1 := by
      have h1 : |a| ≤ |c| * |(mobiusAct h p).1| + |(c * p.1 + d) / mobiusDenom h p| := by
        rw [show a = c * (mobiusAct h p).1 + (c * p.1 + d) / mobiusDenom h p by linarith]
        exact (abs_add_le _ _).trans (by rw [abs_mul])
      have h2 : |c| * |(mobiusAct h p).1| ≤ C * (3 / 4) :=
        mul_le_mul hc_le hx'.le (abs_nonneg _) hC
      linarith
    have hb_le : |b| ≤ (C + 1 / yLo + 1) * D + 1 := by
      have hbc : |b| ≤ |a| * |d| + 1 := by
        have h1 : |b| ≤ |b * c| := by rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) hc1
        have h2 : |b * c| ≤ |a| * |d| + 1 := by
          rw [show b * c = a * d - 1 by linarith]
          exact (abs_sub _ _).trans (by rw [abs_mul, abs_one])
        linarith
      have had := mul_le_mul ha_le hd_le (abs_nonneg _) (by positivity)
      linarith
    exact ⟨ha_le, hb_le.trans (le_max_right _ _)⟩

private lemma sl2_entry_bound_of_support {Rx yLo yHi : ℝ} (hRx : 0 ≤ Rx)
    (hyLo : 0 < yLo) (hyHi : yLo ≤ yHi) :
    ∃ M : ℕ, ∀ p : ℝ × ℝ, |p.1| ≤ Rx → yLo ≤ p.2 → p.2 ≤ yHi →
      ∀ γ : SL(2, ℤ), |(mobiusAct γ⁻¹ p).1| < 3 / 4 → 13 / 20 < (mobiusAct γ⁻¹ p).2 →
        γ ∈ sl2Box M := by
  set C := 2 * yHi / yLo ^ 2 + 1
  set D := 2 * yHi + C * Rx + 1
  set A := C + 1 / yLo + 1
  set B := max (Rx + 1) (A * D + 1)
  obtain ⟨M, hM⟩ := exists_nat_ge (max (max C D) (max A B))
  refine ⟨M, fun p hpx hpy1 hpy2 γ hx' hy' => ?_⟩
  rw [sl2Box, Set.Finite.mem_toFinset]
  have hyHi0 : 0 < yHi := hyLo.trans_le hyHi
  obtain ⟨hc, hd⟩ := sl2_cd_bound hyLo hpx hpy1 hpy2 hy'
  obtain ⟨ha, hb⟩ := sl2_ab_bound (by positivity) (by positivity) hyLo hpx hpy1 hc hd hx'
  intro i j
  have hcast : (|(γ⁻¹) i j| : ℝ) ≤ (M : ℝ) := by
    fin_cases i <;> fin_cases j
    · exact ha.trans ((le_max_left A B).trans ((le_max_right _ _).trans hM))
    · exact hb.trans ((le_max_right A B).trans ((le_max_right _ _).trans hM))
    · exact hc.trans ((le_max_left C D).trans ((le_max_left _ _).trans hM))
    · exact hd.trans ((le_max_right C D).trans ((le_max_left _ _).trans hM))
  exact_mod_cast hcast

private lemma exists_nhds_finset_support {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ upperHalfPlaneSet) :
    ∃ (U : Set (ℝ × ℝ)) (F : Finset SL(2, ℤ)),
      IsOpen U ∧ p₀ ∈ U ∧ U ⊆ upperHalfPlaneSet ∧
      ∀ p ∈ U, ∀ γ : SL(2, ℤ), γ ∉ F →
        ¬(|(mobiusAct γ⁻¹ p).1| < 3 / 4 ∧ 13 / 20 < (mobiusAct γ⁻¹ p).2) := by
  have hy₀ : 0 < p₀.2 := hp₀
  obtain ⟨M, hM⟩ := sl2_entry_bound_of_support (Rx := |p₀.1| + 1) (yLo := p₀.2 / 2)
    (yHi := 2 * p₀.2) (by positivity) (by positivity) (by linarith)
  refine ⟨Ioo (p₀.1 - 1) (p₀.1 + 1) ×ˢ Ioo (p₀.2 / 2) (2 * p₀.2), sl2Box M,
    isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun p hp => by show 0 < p.2; linarith [hp.2.1], fun p hp γ hγ hsupp => hγ (hM p ?_ hp.2.1.le hp.2.2.le γ hsupp.1 hsupp.2)⟩
  rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, neg_abs_le p₀.1, le_abs_self p₀.1]

private def coreFinset : Finset SL(2, ℤ) := sl2Box 381

private lemma coreFinset_spec {p : ℝ × ℝ} (hx : |p.1| ≤ 1 / 2) (hy1 : 4 / 5 ≤ p.2) (hy2 : p.2 ≤ 5)
    {γ : SL(2, ℤ)} (hγ : γ ∉ coreFinset) :
    ¬(|(mobiusAct γ⁻¹ p).1| < 3 / 4 ∧ 13 / 20 < (mobiusAct γ⁻¹ p).2) := fun hsupp => by
  apply hγ
  rw [coreFinset, sl2Box, Set.Finite.mem_toFinset]
  obtain ⟨hc, hd⟩ := sl2_cd_bound (by norm_num : (0 : ℝ) < 4 / 5) hx hy1 hy2 hsupp.2
  obtain ⟨ha, hb⟩ := sl2_ab_bound (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4 / 5)
    hx hy1 hc hd hsupp.1
  intro i j
  have hcast : (|(γ⁻¹) i j| : ℝ) ≤ (381 : ℕ) := by
    fin_cases i <;> fin_cases j <;> norm_num at ha hb hc hd ⊢ <;> linarith
  exact_mod_cast hcast

private lemma summable_int_of_shift_support (x : ℝ) (G : ℤ → ℝ)
    (hvan : ∀ k : ℤ, 3 / 4 ≤ |x + (k : ℝ)| → G k = 0) : Summable G := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(⌈|x| + 2⌉ : ℤ)) ⌈|x| + 2⌉) fun k hk => ?_
  by_contra hne
  have hlt : |x + (k : ℝ)| < 3 / 4 := by_contra fun h => hne (hvan k (not_lt.mp h))
  have h1 : |(k : ℝ)| ≤ |x| + 1 := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) (-x)
    simp only [sub_neg_eq_add, abs_neg] at this
    rw [add_comm (k : ℝ) x] at this; linarith
  have h2 : |(k : ℝ)| ≤ (⌈|x| + 2⌉ : ℝ) := h1.trans (by linarith [Int.le_ceil (|x| + 2)])
  exact hk (Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast h2)))

private lemma tsum_sl2_c_zero_even (G : SL(2, ℤ) → ℝ)
    (heven : ∀ h, G (negId * h) = G h)
    (hvan : ∀ h : SL(2, ℤ), h⁻¹ 1 0 ≠ 0 → G h = 0)
    (hsumm : Summable fun k : ℤ => G (ModularGroup.T ^ (-k))) :
    (∑' h : SL(2, ℤ), G h) = 2 * ∑' k : ℤ, G (ModularGroup.T ^ (-k)) := by
  let e : Bool × ℤ → SL(2, ℤ) := fun bk =>
    if bk.1 then ModularGroup.T ^ (-bk.2) else negId * ModularGroup.T ^ (-bk.2)
  have he_inj : Function.Injective e := by
    rintro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ h
    cases b₁ <;> cases b₂
    · have h01 := congrArg (fun m : SL(2, ℤ) => m 0 1) h
      simp [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negId_apply,
        ModularGroup.coe_T_zpow] at h01
      congr
    · exfalso; have h00 := congrArg (fun m : SL(2, ℤ) => m 0 0) h
      simp [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negId_apply,
        ModularGroup.coe_T_zpow] at h00
    · exfalso; have h00 := congrArg (fun m : SL(2, ℤ) => m 0 0) h
      simp [e, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negId_apply,
        ModularGroup.coe_T_zpow] at h00
    · have h01 := congrArg (fun m : SL(2, ℤ) => m 0 1) h
      simp [e, ModularGroup.coe_T_zpow] at h01; congr
  have hsupp : Function.support G ⊆ Set.range e := fun h hh => by
    obtain ⟨k, hk | hk⟩ := sl2_c_zero_cases h⁻¹ (by_contra fun hc => hh (hvan h hc))
    · refine ⟨(true, k), ?_⟩
      simpa [e, zpow_neg] using (congrArg Inv.inv hk).symm
    · refine ⟨(false, k), ?_⟩
      have hinv := congrArg Inv.inv hk
      rw [inv_inv, mul_inv_rev, negId_inv, ← negId_comm] at hinv
      simpa [e, zpow_neg] using hinv.symm
  rw [← he_inj.tsum_eq hsupp]
  have hval : (fun bk : Bool × ℤ => G (e bk)) = fun bk => G (ModularGroup.T ^ (-bk.2)) := by
    ext ⟨b, k⟩; cases b <;> simp [e, heven]
  rw [hval]
  have hprod : Summable (fun bk : Bool × ℤ => G (ModularGroup.T ^ (-bk.2))) :=
    (Equiv.summable_iff (Equiv.boolProdEquivSum ℤ).symm).mp (Summable.sum _ hsumm hsumm)
  rw [hprod.tsum_prod]; simp [two_mul]

private def W0 (p : ℝ × ℝ) : ℝ := ∑' γ : SL(2, ℤ), w0 (mobiusAct γ⁻¹ p)
private def pBump (p : ℝ × ℝ) : ℝ := w0 p / W0 p

private lemma W0_inv (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    W0 (mobiusAct g p) = W0 p := by
  unfold W0; rw [← (Equiv.mulLeft g).tsum_eq]
  exact tsum_congr fun γ => by
    change w0 (mobiusAct (g * γ)⁻¹ (mobiusAct g p)) = w0 (mobiusAct γ⁻¹ p)
    rw [mul_inv_rev, mobiusAct_mul γ⁻¹ g⁻¹ (mobiusAct_mem_uhp g hp), mobiusAct_inv_mul g hp]

private lemma W0_pos {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) : 0 < W0 p := by
  let z : UpperHalfPlane := ⟨Complex.equivRealProdCLM.symm p, hp⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  let w : ℝ × ℝ := mobiusAct g p
  have hw_uhp : 0 < w.2 := mobiusAct_mem_uhp g hp
  have hw_eq : ((g • z : UpperHalfPlane) : ℂ) = Complex.equivRealProdCLM.symm w := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, mobiusAct_toComplex g hp]
    simp [z]
  have hre : |w.1| ≤ 1 / 2 := by
    have h2 := hg.2
    change |((g • z : UpperHalfPlane) : ℂ).re| ≤ 1 / 2 at h2
    rw [hw_eq] at h2; simpa using h2
  have him : 17 / 20 ≤ w.2 := by
    have h1 := hg.1
    rw [hw_eq, Complex.normSq_apply] at h1
    have hnorm : 1 ≤ w.1 ^ 2 + w.2 ^ 2 := by
      simpa [sq] using h1
    have hsq : w.1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hre]
    nlinarith [hw_uhp]
  rw [← W0_inv g hp]
  obtain ⟨U, F, _, hwU, _, hF⟩ := exists_nhds_finset_support hw_uhp
  have hF0 : ∀ γ, γ ∉ F → w0 (mobiusAct γ⁻¹ w) = 0 := fun γ hγ =>
    by_contra fun hne => hF w hwU γ hγ (w0_support_bounds hne)
  rw [W0, tsum_eq_sum hF0]
  have hmem_pos : ∀ γ, 0 < w0 (mobiusAct γ⁻¹ w) → 0 < ∑ h ∈ F, w0 (mobiusAct h⁻¹ w) := fun γ hγ =>
    lt_of_lt_of_le hγ (Finset.single_le_sum (f := fun h : SL(2, ℤ) => w0 (mobiusAct h⁻¹ w))
      (fun _ _ => w0_nonneg _) (by_contra fun hnot => by linarith [hF0 γ hnot]))
  rcases le_or_gt w.2 (5 / 2) with hy | hy
  · exact hmem_pos 1 (by rw [inv_one, mobiusAct_one]; linarith [w0_ge_one_on_core hre him hy])
  · let n : ℤ := ⌊w.1⌋
    have hsum : eta0 (w.1 - (n : ℝ)) + eta0 (w.1 - ((n + 1 : ℤ) : ℝ)) = 1 := by
      have h1 := eta0_add_shift_one (sub_nonneg.mpr (Int.floor_le w.1))
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one w.1))
      rw [show w.1 - ((n + 1 : ℤ) : ℝ) = w.1 - (n : ℝ) - 1 by push_cast; ring]
      exact h1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < eta0 (w.1 - (k : ℝ)) := by
      by_cases h0 : 0 < eta0 (w.1 - (n : ℝ))
      · exact ⟨n, h0⟩
      · exact ⟨n + 1, by linarith [(eta0_mem_Icc (w.1 - (n : ℝ))).1]⟩
    refine hmem_pos (ModularGroup.T ^ k) ?_
    rw [← zpow_neg, mobiusAct_T_zpow]; unfold w0
    have hsub : w.1 + ((-k : ℤ) : ℝ) = w.1 - (k : ℝ) := by push_cast; ring
    rw [hsub, smoothStep_eq_one (by norm_num : (2 : ℝ) < 5 / 2) hy.le, mul_one]
    have hchi : 0 ≤ (smoothStep (-3 / 4) (-1 / 2) (w.1 - (k : ℝ)) *
        (1 - smoothStep (1 / 2) (3 / 4) (w.1 - (k : ℝ)))) *
        (smoothStep (13 / 20) (17 / 20) w.2 * (1 - smoothStep (5 / 2) 3 w.2)) :=
      mul_nonneg
        (mul_nonneg (smoothStep_mem_Icc _ _ _).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ _).2))
        (mul_nonneg (smoothStep_mem_Icc _ _ _).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ _).2))
    linarith

private lemma contDiffOn_W0 : ContDiffOn ℝ ∞ W0 upperHalfPlaneSet := by
  intro p₀ hp₀
  obtain ⟨U, F, hUo, hp₀U, hUsub, hF⟩ := exists_nhds_finset_support hp₀
  have hsum : ContDiffOn ℝ ∞ (fun p => ∑ γ ∈ F, w0 (mobiusAct γ⁻¹ p)) U :=
    ContDiffOn.sum fun γ _ => contDiff_w0.comp_contDiffOn ((contDiffOn_mobiusAct γ⁻¹).mono hUsub)
  have heq : EqOn W0 (fun p => ∑ γ ∈ F, w0 (mobiusAct γ⁻¹ p)) U := fun p hp =>
    tsum_eq_sum fun γ hγ => by_contra fun hne => hF p hp γ hγ (w0_support_bounds hne)
  exact ((hsum.congr heq).contDiffAt (hUo.mem_nhds hp₀U)).contDiffWithinAt

private lemma contDiffOn_pBump : ContDiffOn ℝ ∞ pBump upperHalfPlaneSet :=
  contDiff_w0.contDiffOn.div contDiffOn_W0 fun _ hp => (W0_pos hp).ne'

private lemma pBump_sum_one {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    (∑' γ : SL(2, ℤ), pBump (mobiusAct γ⁻¹ p)) = 1 := by
  have heq : (fun γ : SL(2, ℤ) => pBump (mobiusAct γ⁻¹ p)) =
      fun γ => w0 (mobiusAct γ⁻¹ p) / W0 p := by ext γ; simp [pBump, W0_inv γ⁻¹ hp]
  rw [heq, tsum_div_const]; exact div_self (W0_pos hp).ne'

private def boxB : Set (ℝ × ℝ) := Ioo (-1 / 8 : ℝ) (1 / 8) ×ˢ Ioo (8 / 5 : ℝ) (12 / 5)

private lemma boxB_subset_modularD0 : boxB ⊆ modularD0 := fun p hp =>
  ⟨by linarith [hp.1.1], by linarith [hp.1.2], by nlinarith [hp.2.1, sq_nonneg p.1],
    by linarith [hp.2.1]⟩

private lemma boxB_only_pm_one {p : ℝ × ℝ} (hp : p ∈ boxB) {γ : SL(2, ℤ)}
    (hγ : γ ≠ 1) (hγn : γ ≠ negId) : w0 (mobiusAct γ⁻¹ p) = 0 := by
  by_contra hne
  have hsupp := w0_support_bounds hne
  have hp_uhp : p ∈ upperHalfPlaneSet := by show 0 < p.2; linarith [hp.2.1]
  by_cases hc : γ⁻¹ 1 0 = 0
  · obtain ⟨k, hk | hk⟩ := sl2_c_zero_cases γ⁻¹ hc
    · have hk0 : k ≠ 0 := fun h0 => by subst h0; exact hγ (by simpa using inv_eq_one.mp hk)
      have hre : (mobiusAct γ⁻¹ p).1 = p.1 + (k : ℝ) := by rw [hk, mobiusAct_T_zpow]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-p.1)
      simp only [sub_neg_eq_add, abs_neg] at this
      rw [add_comm (k : ℝ) p.1] at this
      rw [hre] at hsupp; linarith [abs_lt.mpr ⟨by linarith [hp.1.1], hp.1.2⟩, hsupp.1]
    · have hk0 : k ≠ 0 := fun h0 => by
        subst h0; rw [zpow_zero, mul_one] at hk
        exact hγn (by simpa [negId_inv] using congrArg Inv.inv hk)
      have hre : (mobiusAct γ⁻¹ p).1 = p.1 + (k : ℝ) := by
        rw [hk, mobiusAct_negId_mul _ hp_uhp, mobiusAct_T_zpow]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-p.1)
      simp only [sub_neg_eq_add, abs_neg] at this
      rw [add_comm (k : ℝ) p.1] at this
      rw [hre] at hsupp; linarith [abs_lt.mpr ⟨by linarith [hp.1.1], hp.1.2⟩, hsupp.1]
  · have him := mobiusAct_im_le_inv γ⁻¹ hc hp_uhp
    have : 1 / p.2 < 5 / 8 := (div_lt_div_iff₀ hp_uhp (by norm_num)).mpr (by linarith [hp.2.1])
    linarith [hsupp.2]

private lemma pBump_on_boxB {p : ℝ × ℝ} (hp : p ∈ boxB) : pBump p = 1 / 2 := by
  have hW : W0 p = 2 * w0 p := by
    rw [W0, tsum_eq_sum (s := ({1, negId} : Finset SL(2, ℤ))) fun γ hγ => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
      exact boxB_only_pm_one hp hγ.1 hγ.2]
    rw [Finset.sum_pair negId_ne_one.symm, inv_one, negId_inv, mobiusAct_one, mobiusAct_negId]; ring
  have hw_pos : 0 < w0 p := by
    linarith [w0_ge_one_on_core (p := p) (abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (by linarith [hp.2.1]) (by linarith [hp.2.2])]
  unfold pBump; rw [hW]; field_simp [hw_pos.ne']

private lemma W0_eq_two_of_ge_three {p : ℝ × ℝ} (hy : 3 ≤ p.2) : W0 p = 2 := by
  have hp : p ∈ upperHalfPlaneSet := by show 0 < p.2; linarith
  have hvan : ∀ γ : SL(2, ℤ), γ⁻¹ 1 0 ≠ 0 → w0 (mobiusAct γ⁻¹ p) = 0 := fun γ hc =>
    by_contra fun hne => by
      have h1 : 1 / p.2 ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hy
      linarith [mobiusAct_im_le_inv γ⁻¹ hc hp, (w0_support_bounds hne).2]
  have heven : ∀ h : SL(2, ℤ), w0 (mobiusAct (negId * h)⁻¹ p) = w0 (mobiusAct h⁻¹ p) := fun h => by
    rw [mul_inv_rev, negId_inv, mobiusAct_mul h⁻¹ negId hp, mobiusAct_negId]
  have hterm : ∀ k : ℤ, w0 (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) = eta0 (p.1 + (k : ℝ)) := fun k => by
    rw [← zpow_neg, neg_neg, mobiusAct_T_zpow, w0_eq_eta0_of_ge_three (p := (p.1 + (k : ℝ), p.2)) hy]
  have hsumm : Summable fun k : ℤ => w0 (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) :=
    summable_int_of_shift_support p.1 _ fun k hk => by rw [hterm, eta0_eq_zero_of_abs_ge hk]
  rw [W0, tsum_sl2_c_zero_even _ heven hvan hsumm]
  simp_rw [hterm]
  have hneg : (∑' k : ℤ, eta0 (p.1 + (k : ℝ))) = ∑' k : ℤ, eta0 (p.1 - (k : ℝ)) := by
    simpa [sub_neg_eq_add] using (Equiv.neg ℤ).tsum_eq (fun k : ℤ => eta0 (p.1 - (k : ℝ)))
  rw [hneg, eta0_tsum_int, mul_one]

private lemma pBump_eq_half_eta0 {p : ℝ × ℝ} (hy : 3 ≤ p.2) : pBump p = eta0 p.1 / 2 := by
  simp [pBump, w0_eq_eta0_of_ge_three hy, W0_eq_two_of_ge_three hy]

private def phiCut (L y : ℝ) : ℝ := 1 - Real.smoothTransition ((y - 4) / L)
private def cuspTail (L : ℝ) (p : ℝ × ℝ) : ℝ := Real.smoothTransition ((p.2 - 4) / L) * eta0 p.1
private def PhiCut (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - (∑' γ : SL(2, ℤ), cuspTail L (mobiusAct γ⁻¹ p)) / 2

private lemma contDiff_phiCut (L : ℝ) : ContDiff ℝ ∞ (phiCut L) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

private lemma phiCut_eq_one {L y : ℝ} (hL : 0 < L) (hy : y ≤ 4) : phiCut L y = 1 := by
  have h0 : Real.smoothTransition ((y - 4) / L) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  simp [phiCut, h0]

private lemma phiCut_eq_zero {L y : ℝ} (hL : 0 < L) (hy : 4 + L ≤ y) : phiCut L y = 0 := by
  have h1 : Real.smoothTransition ((y - 4) / L) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hL).mpr (by linarith))
  simp [phiCut, h1]

private lemma cuspTail_support_bounds {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} (hp : cuspTail L p ≠ 0) :
    |p.1| < 3 / 4 ∧ 13 / 20 < p.2 := by
  have hpos : 0 < (p.2 - 4) / L :=
    not_le.mp (mt Real.smoothTransition.zero_of_nonpos (left_ne_zero_of_mul hp))
  exact ⟨by_contra fun h => right_ne_zero_of_mul hp (eta0_eq_zero_of_abs_ge (not_lt.mp h)),
    by linarith [(div_pos_iff_of_pos_right hL).mp hpos]⟩

private lemma contDiffOn_PhiCut {L : ℝ} (hL : 0 < L) :
    ContDiffOn ℝ ∞ (PhiCut L) upperHalfPlaneSet := by
  have hct : ContDiff ℝ ∞ (cuspTail L) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub contDiff_const).div_const L)).mul (contDiff_eta0.comp contDiff_fst)
  refine contDiff_const.contDiffOn.sub ((?_ : ContDiffOn ℝ ∞
    (fun p => ∑' γ : SL(2, ℤ), cuspTail L (mobiusAct γ⁻¹ p)) upperHalfPlaneSet).div_const 2)
  intro p₀ hp₀
  obtain ⟨U, F, hUo, hp₀U, hUsub, hF⟩ := exists_nhds_finset_support hp₀
  have hsum : ContDiffOn ℝ ∞ (fun p => ∑ γ ∈ F, cuspTail L (mobiusAct γ⁻¹ p)) U :=
    ContDiffOn.sum fun γ _ => hct.comp_contDiffOn ((contDiffOn_mobiusAct γ⁻¹).mono hUsub)
  have heq : EqOn (fun p => ∑' γ : SL(2, ℤ), cuspTail L (mobiusAct γ⁻¹ p))
      (fun p => ∑ γ ∈ F, cuspTail L (mobiusAct γ⁻¹ p)) U := fun p hp =>
    tsum_eq_sum fun γ hγ => by_contra fun hne => hF p hp γ hγ (cuspTail_support_bounds hL hne)
  exact ((hsum.congr heq).contDiffAt (hUo.mem_nhds hp₀U)).contDiffWithinAt

private lemma PhiCut_inv (L : ℝ) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    PhiCut L (mobiusAct g p) = PhiCut L p := by
  unfold PhiCut; congr 2; rw [← (Equiv.mulLeft g).tsum_eq]
  exact tsum_congr fun γ => by
    change cuspTail L (mobiusAct (g * γ)⁻¹ (mobiusAct g p)) = cuspTail L (mobiusAct γ⁻¹ p)
    rw [mul_inv_rev, mobiusAct_mul γ⁻¹ g⁻¹ (mobiusAct_mem_uhp g hp), mobiusAct_inv_mul g hp]

private lemma PhiCut_eq_phiCut {L : ℝ} (hL : 0 < L) {p : ℝ × ℝ} (hy : 1 / 4 ≤ p.2) :
    PhiCut L p = phiCut L p.2 := by
  have hp : p ∈ upperHalfPlaneSet := by show 0 < p.2; linarith
  have hvan : ∀ γ : SL(2, ℤ), γ⁻¹ 1 0 ≠ 0 → cuspTail L (mobiusAct γ⁻¹ p) = 0 := fun γ hc => by
    have h4 : 1 / p.2 ≤ 4 := (div_le_iff₀ hp).mpr (by linarith)
    have hst : Real.smoothTransition (((mobiusAct γ⁻¹ p).2 - 4) / L) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [mobiusAct_im_le_inv γ⁻¹ hc hp]) hL.le)
    simp [cuspTail, hst]
  have heven : ∀ h : SL(2, ℤ), cuspTail L (mobiusAct (negId * h)⁻¹ p) =
      cuspTail L (mobiusAct h⁻¹ p) := fun h => by
    rw [mul_inv_rev, negId_inv, mobiusAct_mul h⁻¹ negId hp, mobiusAct_negId]
  have hterm : ∀ k : ℤ, cuspTail L (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) =
      Real.smoothTransition ((p.2 - 4) / L) * eta0 (p.1 + (k : ℝ)) := fun k => by
    rw [← zpow_neg, neg_neg, mobiusAct_T_zpow]; rfl
  have hsumm : Summable fun k : ℤ => cuspTail L (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) :=
    summable_int_of_shift_support p.1 _ fun k hk => by rw [hterm, eta0_eq_zero_of_abs_ge hk, mul_zero]
  unfold PhiCut phiCut
  rw [tsum_sl2_c_zero_even _ heven hvan hsumm]
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hneg : (∑' k : ℤ, eta0 (p.1 + (k : ℝ))) = ∑' k : ℤ, eta0 (p.1 - (k : ℝ)) := by
    simpa [sub_neg_eq_add] using (Equiv.neg ℤ).tsum_eq (fun k : ℤ => eta0 (p.1 - (k : ℝ)))
  rw [hneg, eta0_tsum_int]; ring

/-! ### 5. Brooks Test Function: Mean-Zero and `L²` Lower Bound -/

private def brooksRaw (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' γ : SL(2, ℤ),
    f (((sl2CongruenceReduction N).rangeRestrict γ)⁻¹) * pBump (mobiusAct γ⁻¹ p)

private def brooksTest (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ) (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  PhiCut L p * brooksRaw N f p

private lemma contDiffOn_brooksTest {N : ℕ} (f : (sl2CongruenceReduction N).range → ℝ)
    {L : ℝ} (hL : 0 < L) : ContDiffOn ℝ ∞ (brooksTest N f L) upperHalfPlaneSet := by
  refine (contDiffOn_PhiCut hL).mul fun p₀ hp₀ => ?_
  obtain ⟨U, F, hUo, hp₀U, hUsub, hF⟩ := exists_nhds_finset_support hp₀
  have hsum : ContDiffOn ℝ ∞ (fun p => ∑ γ ∈ F,
      f (((sl2CongruenceReduction N).rangeRestrict γ)⁻¹) * pBump (mobiusAct γ⁻¹ p)) U :=
    ContDiffOn.sum fun γ _ => contDiffOn_const.mul
      (contDiffOn_pBump.comp ((contDiffOn_mobiusAct γ⁻¹).mono hUsub)
        fun p hp => mobiusAct_mem_uhp γ⁻¹ (hUsub hp))
  have heq : EqOn (brooksRaw N f) (fun p => ∑ γ ∈ F,
      f (((sl2CongruenceReduction N).rangeRestrict γ)⁻¹) * pBump (mobiusAct γ⁻¹ p)) U :=
    fun p hp => tsum_eq_sum fun γ hγ => by
      have hw : w0 (mobiusAct γ⁻¹ p) = 0 := by_contra fun hne => hF p hp γ hγ (w0_support_bounds hne)
      simp [pBump, hw]
  exact ((hsum.congr heq).contDiffAt (hUo.mem_nhds hp₀U)).contDiffWithinAt

private lemma brooksTest_comp_mobius (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    (L : ℝ) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    brooksTest N f L (mobiusAct g p) =
      PhiCut L p * ∑' h : SL(2, ℤ),
        f (((sl2CongruenceReduction N).rangeRestrict h)⁻¹ *
            ((sl2CongruenceReduction N).rangeRestrict g)⁻¹) *
          pBump (mobiusAct h⁻¹ p) := by
  unfold brooksTest brooksRaw
  rw [PhiCut_inv L g hp, ← (Equiv.mulLeft g).tsum_eq]
  congr 1; exact tsum_congr fun h => by
    change f (((sl2CongruenceReduction N).rangeRestrict (g * h))⁻¹) *
        pBump (mobiusAct (g * h)⁻¹ (mobiusAct g p)) = _
    rw [map_mul, mul_inv_rev, mul_inv_rev,
      mobiusAct_mul h⁻¹ g⁻¹ (mobiusAct_mem_uhp g hp), mobiusAct_inv_mul g hp]

private lemma brooksTest_gamma_inv (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ) (L : ℝ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ (sl2CongruenceReduction N).ker)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    brooksTest N f L (mobiusAct γ p) = brooksTest N f L p := by
  rw [brooksTest_comp_mobius N f L γ hp]
  have h1 : (sl2CongruenceReduction N).rangeRestrict γ = 1 :=
    Subtype.ext (by simpa [MonoidHom.mem_ker] using hγ)
  simp [brooksTest, brooksRaw, h1]

private lemma brooksTest_vanish_cusp (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    {L : ℝ} (hL : 0 < L) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : 4 + L ≤ p.2) :
    brooksTest N f L (mobiusAct g p) = 0 := by
  rw [brooksTest_comp_mobius N f L g (by show 0 < p.2; linarith), PhiCut_eq_phiCut hL (by linarith),
    phiCut_eq_zero hL hp, zero_mul]

private lemma congruenceLift_spec (N : ℕ) (q : (sl2CongruenceReduction N).range) :
    (sl2CongruenceReduction N).rangeRestrict (congruenceLift N q) = q :=
  Subtype.ext q.2.choose_spec

private lemma integrableOn_modularD0_of_continuousOn_vanish (F : ℝ × ℝ → ℝ) (R : ℝ)
    (hcont : ContinuousOn F upperHalfPlaneSet) (hvan : ∀ p ∈ modularD0, R < p.2 → F p = 0) :
    IntegrableOn (fun p => F p / p.2 ^ 2) modularD0 := by
  let K : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) (max R 1)
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKsub : K ⊆ upperHalfPlaneSet := fun p hp => by show 0 < p.2; linarith [hp.2.1]
  have hint1 : IntegrableOn (fun p => F p / p.2 ^ 2) (modularD0 ∩ K) :=
    (((hcont.mono hKsub).div (continuous_snd.pow 2).continuousOn
      fun p hp => pow_ne_zero 2 (hKsub hp).ne').integrableOn_compact hKc).mono_set inter_subset_right
  have hint2 : IntegrableOn (fun p => F p / p.2 ^ 2) (modularD0 \ K) := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) (modularD0 \ K)).congr_fun
      (fun p hp => ?_) (isOpen_modularD0.measurableSet.diff hKc.measurableSet)
    have hgt : R < p.2 := by_contra fun hle => hp.2
      ⟨⟨hp.1.1.le, hp.1.2.1.le⟩, ⟨(modularD0_im_gt hp.1).le, (not_lt.mp hle).trans (le_max_left R 1)⟩⟩
    simp [hvan p hp.1 hgt]
  rw [← inter_union_sdiff modularD0 K]; exact hint1.union hint2

private lemma brooksTest_mean_zero (N : ℕ) [NeZero N]
    (f : (sl2CongruenceReduction N).range → ℝ) (hf : (∑ q, f q) = 0) {L : ℝ} (hL : 0 < L) :
    congruenceIntegral N (brooksTest N f L) = 0 := by
  unfold congruenceIntegral hypIntegralD0
  have hint : ∀ q : (sl2CongruenceReduction N).range,
      IntegrableOn (fun p => brooksTest N f L (mobiusAct (congruenceLift N q) p) / p.2 ^ 2)
        modularD0 := fun q =>
    integrableOn_modularD0_of_continuousOn_vanish _ (4 + L)
      ((contDiffOn_brooksTest f hL).continuousOn.comp
        (contDiffOn_mobiusAct _).continuousOn fun p hp => mobiusAct_mem_uhp _ hp)
      (fun _ _ hp => brooksTest_vanish_cusp N f hL _ hp.le)
  rw [← integral_finsetSum _ fun q _ => hint q]
  suffices ∀ p ∈ modularD0, (∑ q : (sl2CongruenceReduction N).range,
      brooksTest N f L (mobiusAct (congruenceLift N q) p)) = 0 by
    rw [setIntegral_eq_zero_of_forall_eq_zero fun p hp => by rw [← Finset.sum_div, this p hp, zero_div],
      zero_div]
  intro p hp
  obtain ⟨U, F, _, hpU, _, hF⟩ := exists_nhds_finset_support hp.2.2.2
  have hstep : ∀ q : (sl2CongruenceReduction N).range,
      brooksTest N f L (mobiusAct (congruenceLift N q) p) =
        PhiCut L p * ∑ h ∈ F, f (((sl2CongruenceReduction N).rangeRestrict h)⁻¹ * q⁻¹) *
          pBump (mobiusAct h⁻¹ p) := fun q => by
    rw [brooksTest_comp_mobius N f L _ hp.2.2.2, congruenceLift_spec N q]
    congr 1; exact tsum_eq_sum fun h hh => by
      have hw : w0 (mobiusAct h⁻¹ p) = 0 := by_contra fun hne => hF p hpU h hh (w0_support_bounds hne)
      simp [pBump, hw]
  simp_rw [hstep, ← Finset.mul_sum]; rw [Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun h _ => ?_)
  rw [← Finset.sum_mul]
  have hre : (∑ q : (sl2CongruenceReduction N).range,
      f (((sl2CongruenceReduction N).rangeRestrict h)⁻¹ * q⁻¹)) = ∑ q, f q :=
    Equiv.sum_comp ((Equiv.inv (sl2CongruenceReduction N).range).trans
      (Equiv.mulLeft ((sl2CongruenceReduction N).rangeRestrict h)⁻¹)) f
  rw [hre, hf, zero_mul]

private lemma brooksTest_eq_on_boxB (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    (heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q)
    {L : ℝ} (hL : 0 < L) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ boxB) :
    brooksTest N f L (mobiusAct g p) = f (((sl2CongruenceReduction N).rangeRestrict g)⁻¹) := by
  rw [brooksTest_comp_mobius N f L g (by show 0 < p.2; linarith [hp.2.1]),
    PhiCut_eq_phiCut hL (by linarith [hp.2.1]), phiCut_eq_one hL (by linarith [hp.2.2]), one_mul]
  rw [tsum_eq_sum (s := ({1, negId} : Finset SL(2, ℤ))) fun h hh => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    simp [pBump, boxB_only_pm_one hp hh.1 hh.2]]
  rw [Finset.sum_pair negId_ne_one.symm, inv_one, negId_inv, mobiusAct_one, mobiusAct_negId,
    pBump_on_boxB hp, map_one, inv_one, one_mul,
    show ((sl2CongruenceReduction N).rangeRestrict negId)⁻¹ =
      (sl2CongruenceReduction N).rangeRestrict negId by rw [← map_inv, negId_inv], heven]
  ring

private lemma boxB_hypVol_ge : (5 / 144 : ℝ) ≤ ∫ p in boxB, (1 : ℝ) / p.2 ^ 2 := by
  have hvol : volume boxB = ENNReal.ofReal (1 / 5 : ℝ) := by
    unfold boxB; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hint_inv : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) / p.2 ^ 2) boxB :=
    ((continuousOn_const.div (continuous_snd.pow 2).continuousOn fun p hp =>
      pow_ne_zero 2 (by linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 / 8 : ℝ) (1 / 8) ×ˢ Icc (8 / 5 : ℝ) (12 / 5)))).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hle : ∫ _ in boxB, (25 / 144 : ℝ) ≤ ∫ p in boxB, (1 : ℝ) / p.2 ^ 2 :=
    setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)) hint_inv
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp =>
        (div_le_div_iff₀ (by norm_num) (by nlinarith [hp.2.1])).mpr (by nlinarith [hp.2.1, hp.2.2])
  have hconst : ∫ _ in boxB, (25 / 144 : ℝ) = 5 / 144 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  linarith

private lemma brooksTest_l2_lower (N : ℕ) [NeZero N]
    (f : (sl2CongruenceReduction N).range → ℝ)
    (heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q)
    {L : ℝ} (hL : 0 < L) :
    (5 / 288 : ℝ) * (∑ q, f q ^ 2) ≤ congruenceIntegral N (fun p => brooksTest N f L p ^ 2) := by
  unfold congruenceIntegral hypIntegralD0
  have hq_ge : ∀ q : (sl2CongruenceReduction N).range,
      (5 / 144 : ℝ) * f q⁻¹ ^ 2 ≤
        ∫ p in modularD0, brooksTest N f L (mobiusAct (congruenceLift N q) p) ^ 2 / p.2 ^ 2 := fun q => by
    have hintD0 := integrableOn_modularD0_of_continuousOn_vanish
      (fun p => brooksTest N f L (mobiusAct (congruenceLift N q) p) ^ 2) (4 + L)
      (((contDiffOn_brooksTest f hL).continuousOn.comp
        (contDiffOn_mobiusAct _).continuousOn fun p hp => mobiusAct_mem_uhp _ hp).pow 2)
      (fun _ _ hp => by rw [brooksTest_vanish_cusp N f hL _ hp.le, zero_pow two_ne_zero])
    have hmB : MeasurableSet boxB := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hB : ∫ p in boxB, brooksTest N f L (mobiusAct (congruenceLift N q) p) ^ 2 / p.2 ^ 2 =
        f q⁻¹ ^ 2 * ∫ p in boxB, (1 : ℝ) / p.2 ^ 2 := by
      rw [setIntegral_congr_fun (g := fun p : ℝ × ℝ => f q⁻¹ ^ 2 * ((1 : ℝ) / p.2 ^ 2)) hmB
        fun p hp => by rw [brooksTest_eq_on_boxB N f heven hL _ hp, congruenceLift_spec N q]; ring,
        integral_const_mul]
    calc (5 / 144 : ℝ) * f q⁻¹ ^ 2 = f q⁻¹ ^ 2 * (5 / 144 : ℝ) := by ring
      _ ≤ f q⁻¹ ^ 2 * ∫ p in boxB, (1 : ℝ) / p.2 ^ 2 :=
            mul_le_mul_of_nonneg_left boxB_hypVol_ge (sq_nonneg _)
      _ = ∫ p in boxB, brooksTest N f L (mobiusAct (congruenceLift N q) p) ^ 2 / p.2 ^ 2 := hB.symm
      _ ≤ ∫ p in modularD0, brooksTest N f L (mobiusAct (congruenceLift N q) p) ^ 2 / p.2 ^ 2 :=
            setIntegral_mono_set hintD0
              (Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
              boxB_subset_modularD0.eventuallySubset
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hq_ge q
  have hinv : (∑ q : (sl2CongruenceReduction N).range, f q⁻¹ ^ 2) = ∑ q, f q ^ 2 :=
    Equiv.sum_comp (Equiv.inv (sl2CongruenceReduction N).range) (fun q => f q ^ 2)
  rw [← Finset.mul_sum, hinv] at hsum
  linarith

/-! ### 6. Dirichlet Energy Upper Bound on `D_core` and `D_cusp` -/

private def eucGradSq (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (fderiv ℝ v p (1, 0)) ^ 2 + (fderiv ℝ v p (0, 1)) ^ 2

private lemma continuousOn_eucGradSq {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ ∞ v upperHalfPlaneSet) :
    ContinuousOn (eucGradSq v) upperHalfPlaneSet := by
  have hf := hv.continuousOn_fderiv_of_isOpen isOpen_uhp (by simp)
  exact (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hf).pow 2).add
    (((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hf).pow 2)

private lemma sl2_gen_sum_le_eight_dirichlet (N : ℕ) [NeZero N]
    (f : (sl2CongruenceReduction N).range → ℝ) :
    (∑ s ∈ sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict,
      ∑ q, (f (s * q) - f q) ^ 2) ≤
      8 * dirichletEnergy (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) f := by
  set S_N := sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict
  have hpos : 0 < (S_N.card : ℝ) := by
    have : S_N.Nonempty := ⟨(sl2CongruenceReduction N).rangeRestrict ModularGroup.S,
      Finset.mem_image_of_mem _ (by simp [sl2StandardGen])⟩
    exact_mod_cast this.card_pos
  have hle : (S_N.card : ℝ) ≤ 4 := by
    have h2 : sl2StandardGen.card ≤ 4 := by
      unfold sl2StandardGen
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    exact_mod_cast Finset.card_image_le.trans h2
  have hnn : 0 ≤ ∑ s ∈ S_N, ∑ q, (f (s * q) - f q) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold dirichletEnergy
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

private lemma displacementSq_word_le (N : ℕ) [NeZero N]
    (f : (sl2CongruenceReduction N).range → ℝ)
    (l : List SL(2, ℤ)) (hl : ∀ s ∈ l, s ∈ sl2StandardGen) :
    (∑ q : (sl2CongruenceReduction N).range,
      (f ((sl2CongruenceReduction N).rangeRestrict l.prod * q) - f q) ^ 2) ≤
      (l.length : ℝ) ^ 2 * (8 * dirichletEnergy
        (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) f) := by
  set π := (sl2CongruenceReduction N).rangeRestrict
  set S_N := sl2StandardGen.image π
  have hpoint : ∀ q, (f (π l.prod * q) - f q) ^ 2 ≤ (l.length : ℝ) * ∑ i : Fin l.length,
      (f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q)) ^ 2 := fun q => by
    have htele : f (π l.prod * q) - f q = ∑ i : Fin l.length,
        (f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (π (l.drop k).prod * q) - f (π (l.drop (k + 1)).prod * q))]
      have hsub := Finset.sum_range_sub' (fun k => f (π (l.drop k).prod * q)) l.length
      simpa [List.drop_zero, List.drop_length] using hsub.symm
    rw [htele]
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length)))
        (f := fun i : Fin l.length => f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q))
  have h1 : (∑ q, (f (π l.prod * q) - f q) ^ 2) ≤
      (l.length : ℝ) * ∑ i : Fin l.length, ∑ q,
        (f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q)) ^ 2 := by
    rw [← Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun q _ => hpoint q
  have hstep : ∀ i : Fin l.length,
      (∑ q, (f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q)) ^ 2) ≤
        8 * dirichletEnergy S_N f := fun i => by
    have hre : (∑ q, (f (π (l.drop i.1).prod * q) - f (π (l.drop (i.1 + 1)).prod * q)) ^ 2) =
        ∑ q, (f (π l[i.1] * q) - f q) ^ 2 := by
      simp_rw [List.drop_eq_getElem_cons i.2, List.prod_cons, map_mul, mul_assoc]
      exact Equiv.sum_comp (Equiv.mulLeft (π (l.drop (i.1 + 1)).prod))
        (fun x => (f (π l[i.1] * x) - f x) ^ 2)
    rw [hre]
    exact (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_image_of_mem π (hl l[i.1] (List.getElem_mem i.2)))).trans
      (sl2_gen_sum_le_eight_dirichlet N f)
  calc (∑ q, (f (π l.prod * q) - f q) ^ 2)
      ≤ (l.length : ℝ) * ∑ _i : Fin l.length, (8 * dirichletEnergy S_N f) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep i) (Nat.cast_nonneg _))
    _ = (l.length : ℝ) ^ 2 * (8 * dirichletEnergy S_N f) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma core_pointwise_grad (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    {L : ℝ} (hL : 0 < L) (q : (sl2CongruenceReduction N).range)
    {p : ℝ × ℝ} (hp : p ∈ modularD0 ∩ {p | p.2 < 4}) :
    eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p ≤
      (∑ h ∈ coreFinset, eucGradSq (fun w => pBump (mobiusAct h⁻¹ w)) p) *
        (∑ h ∈ coreFinset,
          (f ((sl2CongruenceReduction N).rangeRestrict h⁻¹ * q⁻¹) - f q⁻¹) ^ 2) := by
  set π := (sl2CongruenceReduction N).rangeRestrict
  let vq : ℝ × ℝ → ℝ := fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)
  have hD_open : IsOpen (modularD0 ∩ {p | p.2 < 4}) :=
    isOpen_modularD0.inter (isOpen_lt continuous_snd continuous_const)
  have hloc : vq =ᶠ[𝓝 p] fun w => f q⁻¹ + ∑ h ∈ coreFinset,
      (f (π h⁻¹ * q⁻¹) - f q⁻¹) * pBump (mobiusAct h⁻¹ w) := by
    filter_upwards [hD_open.mem_nhds hp] with w hw
    have hF0 : ∀ h : SL(2, ℤ), h ∉ coreFinset → pBump (mobiusAct h⁻¹ w) = 0 := fun h hh => by
      have hw2 : w.2 < 4 := hw.2
      have : w0 (mobiusAct h⁻¹ w) = 0 := by_contra fun hne =>
        coreFinset_spec (abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2.1.le⟩)
          (by linarith [modularD0_im_gt hw.1]) (by linarith) hh (w0_support_bounds hne)
      simp [pBump, this]
    have hsum1 : ∑ h ∈ coreFinset, pBump (mobiusAct h⁻¹ w) = 1 := by
      rw [← pBump_sum_one hw.1.2.2.2, tsum_eq_sum hF0]
    have hw2 : w.2 < 4 := hw.2
    dsimp [vq]
    rw [brooksTest_comp_mobius N f L _ hw.1.2.2.2, congruenceLift_spec N q,
      PhiCut_eq_phiCut hL (by linarith [modularD0_im_gt hw.1]),
      phiCut_eq_one hL hw2.le, one_mul, tsum_eq_sum (s := coreFinset) fun h hh => by simp [hF0 h hh]]
    simp_rw [← map_inv]
    have hsub : ∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) * pBump (mobiusAct h⁻¹ w) =
        (∑ h ∈ coreFinset, f (π h⁻¹ * q⁻¹) * pBump (mobiusAct h⁻¹ w)) -
          f q⁻¹ * ∑ h ∈ coreFinset, pBump (mobiusAct h⁻¹ w) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub, hsum1, mul_one]; ring
  have hdiff : ∀ h ∈ coreFinset, DifferentiableAt ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p := fun h _ =>
    ((contDiffOn_pBump.comp (contDiffOn_mobiusAct h⁻¹) fun w hw => mobiusAct_mem_uhp h⁻¹ hw).contDiffAt
      (isOpen_uhp.mem_nhds hp.1.2.2.2)).differentiableAt (by simp)
  have hfd : fderiv ℝ vq p = ∑ h ∈ coreFinset,
      (f (π h⁻¹ * q⁻¹) - f q⁻¹) • fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p := by
    have hsum : HasFDerivAt (fun w => ∑ h ∈ coreFinset,
        (f (π h⁻¹ * q⁻¹) - f q⁻¹) * pBump (mobiusAct h⁻¹ w))
        (∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) • fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p) p :=
      HasFDerivAt.fun_sum fun h hh => (hdiff h hh).hasFDerivAt.const_mul _
    rw [hloc.fderiv_eq]
    have hadd0 := (hasFDerivAt_const (f q⁻¹) p).fun_add hsum
    simpa [zero_add] using hadd0.fderiv
  have hcs : ∀ u : ℝ × ℝ, (fderiv ℝ vq p u) ^ 2 ≤
      (∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) ^ 2) *
        (∑ h ∈ coreFinset, (fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p u) ^ 2) := fun u => by
    rw [hfd, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_mul_sq_le_sq_mul_sq coreFinset _ _
  have hadd : (∑ h ∈ coreFinset, eucGradSq (fun w => pBump (mobiusAct h⁻¹ w)) p) =
      (∑ h ∈ coreFinset, (fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p (1, 0)) ^ 2) +
      (∑ h ∈ coreFinset, (fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p (0, 1)) ^ 2) :=
    Finset.sum_add_distrib
  rw [hadd, mul_comm, mul_add]
  unfold eucGradSq; dsimp [vq, π] at hcs ⊢
  exact add_le_add (hcs (1, 0)) (hcs (0, 1))

private lemma brooksTest_cusp_formula (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    (heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q)
    {L : ℝ} (hL : 0 < L) (q : (sl2CongruenceReduction N).range)
    {p : ℝ × ℝ} (hx1 : -1 / 2 < p.1) (hx2 : p.1 < 1 / 2) (hy : 3 < p.2) :
    brooksTest N f L (mobiusAct (congruenceLift N q) p) =
      phiCut L p.2 *
        (f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T * q⁻¹) * eta0 (p.1 + 1) +
          f q⁻¹ * eta0 p.1 +
          f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T⁻¹ * q⁻¹) * eta0 (p.1 - 1)) := by
  set π := (sl2CongruenceReduction N).rangeRestrict
  have hp_uhp : p ∈ upperHalfPlaneSet := by show 0 < p.2; linarith
  rw [brooksTest_comp_mobius N f L _ hp_uhp, congruenceLift_spec N q, PhiCut_eq_phiCut hL (by linarith)]
  congr 1
  simp_rw [← map_inv]
  have hvan : ∀ h : SL(2, ℤ), h⁻¹ 1 0 ≠ 0 → f (π h⁻¹ * q⁻¹) * pBump (mobiusAct h⁻¹ p) = 0 := fun h hc => by
    have hw : w0 (mobiusAct h⁻¹ p) = 0 := by_contra fun hne => by
      have : 1 / p.2 < 1 / 3 := div_lt_div_of_pos_left zero_lt_one (by norm_num) hy
      linarith [mobiusAct_im_le_inv h⁻¹ hc hp_uhp, (w0_support_bounds hne).2]
    simp [pBump, hw]
  have hev : ∀ h : SL(2, ℤ),
      f (π (negId * h)⁻¹ * q⁻¹) * pBump (mobiusAct (negId * h)⁻¹ p) =
        f (π h⁻¹ * q⁻¹) * pBump (mobiusAct h⁻¹ p) := fun h => by
    rw [mul_inv_rev, negId_inv, map_mul, mul_assoc, mobiusAct_mul h⁻¹ negId hp_uhp, mobiusAct_negId]
    have hcomm : π h⁻¹ * (π negId * q⁻¹) = π negId * (π h⁻¹ * q⁻¹) := by
      rw [← mul_assoc, ← map_mul, ← negId_comm, map_mul, mul_assoc]
    rw [hcomm, heven]
  have hterm : ∀ k : ℤ, f (π (ModularGroup.T ^ (-k))⁻¹ * q⁻¹) *
      pBump (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) =
      f (π (ModularGroup.T ^ k) * q⁻¹) * (eta0 (p.1 + (k : ℝ)) / 2) := fun k => by
    rw [← zpow_neg, neg_neg, mobiusAct_T_zpow, pBump_eq_half_eta0 (p := (p.1 + (k : ℝ), p.2)) hy.le]
  have hsumm : Summable fun k : ℤ => f (π (ModularGroup.T ^ (-k))⁻¹ * q⁻¹) *
      pBump (mobiusAct (ModularGroup.T ^ (-k))⁻¹ p) :=
    summable_int_of_shift_support p.1 _ fun k hk => by rw [hterm, eta0_eq_zero_of_abs_ge hk]; ring
  rw [tsum_sl2_c_zero_even _ hev hvan hsumm]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := ({1, 0, -1} : Finset ℤ)) fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have : 3 / 4 ≤ |p.1 + (k : ℝ)| := by
      have hk2 : (2 : ℝ) ≤ |(k : ℝ)| := by
        have hk2Z : (2 : ℤ) ≤ |k| := by rw [le_abs]; omega
        exact_mod_cast hk2Z
      have := abs_sub_abs_le_abs_sub (k : ℝ) (-p.1)
      simp only [sub_neg_eq_add, abs_neg] at this
      rw [add_comm (k : ℝ) p.1] at this
      linarith [abs_lt.mpr ⟨by linarith, hx2⟩]
    rw [eta0_eq_zero_of_abs_ge this]; ring]
  rw [Finset.sum_insert (by decide : (1 : ℤ) ∉ ({0, -1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
  simp only [zpow_one, zpow_zero, zpow_neg_one, map_one, one_mul, Int.cast_one, Int.cast_zero,
    Int.cast_neg, add_zero, ← sub_eq_add_neg]; ring

private lemma deriv_phiCut_sq_le {L M_st : ℝ} (_hL : 0 < L)
    (hMst : ∀ t, |deriv Real.smoothTransition t| ≤ M_st) (y : ℝ) :
    deriv (phiCut L) y ^ 2 ≤ M_st ^ 2 / L ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ => (t - 4) / L) (1 / L) y := by
    simpa using ((hasDerivAt_id y).sub_const 4).div_const L
  have hdiff : DifferentiableAt ℝ Real.smoothTransition ((y - 4) / L) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _
  have hcomp : deriv (fun t : ℝ => Real.smoothTransition ((t - 4) / L)) y =
      deriv Real.smoothTransition ((y - 4) / L) * (1 / L) := by
    change deriv (Real.smoothTransition ∘ fun t : ℝ => (t - 4) / L) y = _
    rw [deriv_comp y hdiff h1.differentiableAt, h1.deriv]
  have h2 : deriv (phiCut L) y = -(deriv Real.smoothTransition ((y - 4) / L) * (1 / L)) := by
    change deriv (fun t : ℝ => 1 - Real.smoothTransition ((t - 4) / L)) y = _
    rw [deriv_const_sub, hcomp]
  rw [h2, neg_sq, mul_pow, one_div, inv_pow, ← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg L)
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (deriv Real.smoothTransition ((y - 4) / L)), hMst ((y - 4) / L)])
    (hMst _)

private lemma cusp_pointwise_grad (N : ℕ) (f : (sl2CongruenceReduction N).range → ℝ)
    (heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q)
    {L M_eta M_st : ℝ} (hL : 0 < L)
    (hMeta : ∀ x, |deriv eta0 x| ≤ M_eta) (hMst : ∀ t, |deriv Real.smoothTransition t| ≤ M_st)
    (q : (sl2CongruenceReduction N).range) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L)) :
    eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p ≤
      2 * M_eta ^ 2 * ((f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 +
        (f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2) +
      (3 * M_st ^ 2 / L ^ 2) *
        (f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 +
          f ((sl2CongruenceReduction N).rangeRestrict ModularGroup.T⁻¹ * q⁻¹) ^ 2) := by
  set π := (sl2CongruenceReduction N).rangeRestrict
  let vq : ℝ × ℝ → ℝ := fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)
  let Aq : ℝ → ℝ := fun x => f (π ModularGroup.T * q⁻¹) * eta0 (x + 1) + f q⁻¹ * eta0 x +
    f (π ModularGroup.T⁻¹ * q⁻¹) * eta0 (x - 1)
  have hloc : vq =ᶠ[𝓝 p] fun w => phiCut L w.2 * Aq w.1 := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with w hw
    exact brooksTest_cusp_formula N f heven hL q hw.1.1 hw.1.2 (by linarith [hw.2.1])
  have hAq_diff : DifferentiableAt ℝ Aq p.1 :=
    ((((contDiff_eta0.differentiable (by simp)).comp (differentiable_id.add_const 1)).const_mul _).add
      ((contDiff_eta0.differentiable (by simp)).const_mul _)).add
      (((contDiff_eta0.differentiable (by simp)).comp (differentiable_id.sub_const 1)).const_mul _) |>.differentiableAt
  have hprod : HasFDerivAt (fun w : ℝ × ℝ => phiCut L w.2 * Aq w.1)
      (phiCut L p.2 • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Aq p.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        Aq p.1 • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (phiCut L) p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
    have h1 : HasFDerivAt (fun w : ℝ × ℝ => phiCut L w.2)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (phiCut L) p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((contDiff_phiCut L).differentiable (by simp) p.2).hasDerivAt.hasFDerivAt.comp p
        (hasFDerivAt_snd (p := p))
    have h2 : HasFDerivAt (fun w : ℝ × ℝ => Aq w.1)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv Aq p.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      hAq_diff.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_fst (p := p))
    exact h1.fun_mul h2
  have hfd10 : fderiv ℝ vq p (1, 0) = phiCut L p.2 * deriv Aq p.1 := by
    rw [hloc.fderiv_eq, hprod.fderiv]; simp
  have hfd01 : fderiv ℝ vq p (0, 1) = deriv (phiCut L) p.2 * Aq p.1 := by
    rw [hloc.fderiv_eq, hprod.fderiv]; simp [mul_comm]
  have hdAq : deriv Aq p.1 =
      (f (π ModularGroup.T * q⁻¹) - f q⁻¹) * deriv eta0 (p.1 + 1) +
      (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) * deriv eta0 (p.1 - 1) := by
    have hAq_loc : Aq =ᶠ[𝓝 p.1] fun x => f q⁻¹ +
        (f (π ModularGroup.T * q⁻¹) - f q⁻¹) * eta0 (x + 1) +
        (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) * eta0 (x - 1) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.1] with x hx
      have h3 : eta0 (x + 1) + eta0 x + eta0 (x - 1) = 1 :=
        eta0_three_sum (by linarith [hx.1]) (by linarith [hx.2])
      dsimp [Aq]; linear_combination f q⁻¹ * h3
    rw [hAq_loc.deriv_eq]
    have h1 : HasDerivAt (fun x : ℝ => eta0 (x + 1)) (deriv eta0 (p.1 + 1)) p.1 :=
      HasDerivAt.comp_add_const p.1 1 (contDiff_eta0.differentiable (by simp) (p.1 + 1)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => eta0 (x - 1)) (deriv eta0 (p.1 - 1)) p.1 :=
      HasDerivAt.comp_sub_const p.1 1 (contDiff_eta0.differentiable (by simp) (p.1 - 1)).hasDerivAt
    have h3 := ((hasDerivAt_const p.1 (f q⁻¹)).fun_add (h1.const_mul (f (π ModularGroup.T * q⁻¹) - f q⁻¹))).fun_add
      (h2.const_mul (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹))
    simpa using h3.deriv
  have hdp2 := deriv_phiCut_sq_le hL hMst p.2
  have hphi2 : phiCut L p.2 ^ 2 ≤ 1 := by
    unfold phiCut
    nlinarith [Real.smoothTransition.nonneg ((p.2 - 4) / L), Real.smoothTransition.le_one ((p.2 - 4) / L)]
  have hd1 : deriv eta0 (p.1 + 1) ^ 2 ≤ M_eta ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (deriv eta0 (p.1 + 1)), hMeta (p.1 + 1)]) (hMeta _)
  have hd2 : deriv eta0 (p.1 - 1) ^ 2 ≤ M_eta ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (deriv eta0 (p.1 - 1)), hMeta (p.1 - 1)]) (hMeta _)
  have ht1 : (fderiv ℝ vq p (1, 0)) ^ 2 ≤ 2 * M_eta ^ 2 *
      ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 + (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2) := by
    rw [hfd10, mul_pow]
    have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
    have hmid : (deriv Aq p.1) ^ 2 ≤ 2 * M_eta ^ 2 *
        ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 + (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2) := by
      rw [hdAq]; refine (hsq _ _).trans ?_; rw [mul_pow, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left hd1 (sq_nonneg (f (π ModularGroup.T * q⁻¹) - f q⁻¹))
      have h2 := mul_le_mul_of_nonneg_left hd2 (sq_nonneg (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹))
      linarith
    exact (mul_le_of_le_one_left (sq_nonneg _) hphi2).trans hmid
  have ht2 : (fderiv ℝ vq p (0, 1)) ^ 2 ≤ (3 * M_st ^ 2 / L ^ 2) *
      (f (π ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 + f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2) := by
    rw [hfd01, mul_pow]
    have hAq2 : Aq p.1 ^ 2 ≤ 3 * (f (π ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 + f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2) := by
      have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have he2 : ∀ x, eta0 x ^ 2 ≤ 1 := fun x => by nlinarith [(eta0_mem_Icc x).1, (eta0_mem_Icc x).2]
      refine (h3 _ _ _).trans ?_; rw [mul_pow, mul_pow, mul_pow]
      have ha1 := mul_le_of_le_one_right (sq_nonneg (f (π ModularGroup.T * q⁻¹))) (he2 (p.1 + 1))
      have ha2 := mul_le_of_le_one_right (sq_nonneg (f q⁻¹)) (he2 p.1)
      have ha3 := mul_le_of_le_one_right (sq_nonneg (f (π ModularGroup.T⁻¹ * q⁻¹))) (he2 (p.1 - 1))
      linarith
    calc deriv (phiCut L) p.2 ^ 2 * Aq p.1 ^ 2
        ≤ (M_st ^ 2 / L ^ 2) *
            (3 * (f (π ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 + f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2)) :=
          mul_le_mul hdp2 hAq2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  unfold eucGradSq; dsimp [vq, π] at ht1 ht2 ⊢; linarith

private lemma integral_modularD0_split (F : ℝ × ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    (hint : IntegrableOn F modularD0)
    (hfar : ∀ p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (4 + L), F p = 0) :
    ∫ p in modularD0, F p =
      (∫ p in modularD0 ∩ {p | p.2 < 4}, F p) +
        (∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L), F p) := by
  let S1 : Set (ℝ × ℝ) := modularD0 ∩ {p | p.2 < 4}
  let S2 : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L)
  let S3 : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (4 + L)
  have hsub2 : S2 ⊆ modularD0 := fun p hp =>
    ⟨hp.1.1, hp.1.2, by nlinarith [hp.2.1, sq_nonneg p.1], by linarith [hp.2.1]⟩
  have hsub3 : S3 ⊆ modularD0 := fun p hp => by
    have hy : 4 + L < p.2 := hp.2
    exact ⟨hp.1.1, hp.1.2, by nlinarith [hy, hL, sq_nonneg p.1], by linarith [hy, hL]⟩
  have hline : ∀ c : ℝ, volume {p : ℝ × ℝ | p.2 = c} = 0 := fun c => by
    rw [show {p : ℝ × ℝ | p.2 = c} = univ ×ˢ ({c} : Set ℝ) by ext ⟨_, _⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae : modularD0 =ᵐ[volume] (S1 ∪ S2) ∪ S3 := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (t := {p : ℝ × ℝ | p.2 = 4} ∪ {p : ℝ × ℝ | p.2 = 4 + L}) ?_
        (measure_union_null (hline 4) (hline (4 + L))),
      measure_mono_null (t := ∅) ?_ measure_empty⟩
    · intro p ⟨hm, hnot⟩
      simp only [mem_union, not_or] at hnot
      rcases lt_trichotomy p.2 4 with h | h | h
      · exact False.elim (hnot.1.1 ⟨hm, h⟩)
      · exact Or.inl h
      · rcases lt_trichotomy p.2 (4 + L) with h2 | h2 | h2
        · exact False.elim (hnot.1.2 ⟨⟨hm.1, hm.2.1⟩, ⟨h, h2⟩⟩)
        · exact Or.inr h2
        · exact False.elim (hnot.2 ⟨⟨hm.1, hm.2.1⟩, h2⟩)
    · intro p ⟨h123, hm⟩
      exfalso
      rcases h123 with (h | h) | h
      · exact hm h.1
      · exact hm (hsub2 h)
      · exact hm (hsub3 h)
  have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun p h1 h2 => by
    have h1' : p.2 < 4 := h1.2; have h2' : 4 < p.2 := h2.2.1; linarith
  have hd123 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun p h12 h3 => by
    have h3' : 4 + L < p.2 := h3.2
    rcases h12 with h1 | h2
    · have h1' : p.2 < 4 := h1.2; linarith
    · have h2' : p.2 < 4 + L := h2.2.2; linarith
  rw [setIntegral_congr_set hae,
    setIntegral_union hd123 (isOpen_Ioo.prod isOpen_Ioi).measurableSet
      (hint.mono_set (union_subset inter_subset_left hsub2)) (hint.mono_set hsub3),
    setIntegral_union hd12 (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      (hint.mono_set inter_subset_left) (hint.mono_set hsub2),
    setIntegral_eq_zero_of_forall_eq_zero hfar, add_zero]

/-! ### 7. Even/Odd Decomposition and Main Reduction Theorem -/

private lemma dirichletEnergy_even_odd_split {G : Type*} [Group G] [Fintype G]
    (S : Finset G) (z : G) (hz2 : z * z = 1) (hz_comm : ∀ x, z * x = x * z) (f : G → ℝ) :
    let fe : G → ℝ := fun x => (f x + f (z * x)) / 2
    let fo : G → ℝ := fun x => (f x - f (z * x)) / 2
    (∀ x, fe (z * x) = fe x) ∧ (∀ x, fo (z * x) = -fo x) ∧
    (∑ x, f x ^ 2) = (∑ x, fe x ^ 2) + (∑ x, fo x ^ 2) ∧
    dirichletEnergy S f = dirichletEnergy S fe + dirichletEnergy S fo := by
  intro fe fo
  have hfe : ∀ x, fe (z * x) = fe x := fun x => by dsimp [fe]; rw [← mul_assoc, hz2, one_mul]; ring
  have hfo : ∀ x, fo (z * x) = -fo x := fun x => by dsimp [fo]; rw [← mul_assoc, hz2, one_mul]; ring
  have hsq : ∀ (a b : G → ℝ), (∀ x, a (z * x) = a x) → (∀ x, b (z * x) = -b x) →
      (∑ x, (a x + b x) ^ 2) = (∑ x, a x ^ 2) + (∑ x, b x ^ 2) := fun a b ha hb => by
    have horth : (∑ x, a x * b x) = 0 := by
      have h1 : (∑ x, a (z * x) * b (z * x)) = ∑ x, a x * b x :=
        Equiv.sum_comp (Equiv.mulLeft z) (fun x => a x * b x)
      have h2 : (∑ x, a (z * x) * b (z * x)) = -∑ x, a x * b x := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => by rw [ha x, hb x]; ring
      linarith
    have hexp : (∑ x, (a x + b x) ^ 2) = (∑ x, a x ^ 2) + 2 * (∑ x, a x * b x) + (∑ x, b x ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  refine ⟨hfe, hfo, ?_, ?_⟩
  · rw [show (fun x => f x ^ 2) = fun x => (fe x + fo x) ^ 2 by ext x; dsimp [fe, fo]; ring]
    exact hsq fe fo hfe hfo
  · unfold dirichletEnergy; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show (fun x => (f (s * x) - f x) ^ 2) =
      fun x => ((fe (s * x) - fe x) + (fo (s * x) - fo x)) ^ 2 by ext x; dsimp [fe, fo]; ring]
    exact hsq _ _ (fun x => by rw [← mul_assoc, ← hz_comm s, mul_assoc, hfe, hfe])
      (fun x => by rw [← mul_assoc, ← hz_comm s, mul_assoc, hfo, hfo]; ring)

private lemma dirichletEnergy_odd_gap (N : ℕ) [NeZero N]
    (fo : (sl2CongruenceReduction N).range → ℝ)
    (hodd : ∀ q, fo ((sl2CongruenceReduction N).rangeRestrict negId * q) = -fo q) :
    (1 / 8 : ℝ) * (∑ q, fo q ^ 2) ≤
      dirichletEnergy (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) fo := by
  set π := (sl2CongruenceReduction N).rangeRestrict
  set S_N := sl2StandardGen.image π
  set sQ := π ModularGroup.S
  have hsQ_sq : sQ * sQ = π negId := by rw [← map_mul, ← pow_two]; rfl
  have hsum : 4 * (∑ q, fo q ^ 2) ≤ 4 * ∑ q, (fo (sQ * q) - fo q) ^ 2 := by
    have h1 := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => (by
      have h2 : fo (sQ * (sQ * q)) = -fo q := by rw [← mul_assoc, hsQ_sq, hodd]
      rw [h2]; nlinarith [sq_nonneg (fo (sQ * q) - fo q - (-fo q - fo (sQ * q)))] :
      4 * fo q ^ 2 ≤ 2 * (fo (sQ * q) - fo q) ^ 2 + 2 * (fo (sQ * (sQ * q)) - fo (sQ * q)) ^ 2)
    have hre : (∑ q, (fo (sQ * (sQ * q)) - fo (sQ * q)) ^ 2) = ∑ q, (fo (sQ * q) - fo q) ^ 2 :=
      Equiv.sum_comp (Equiv.mulLeft sQ) (fun x => (fo (sQ * x) - fo x) ^ 2)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hre] at h1
    linarith
  have hsingle := (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_image_of_mem π (by simp [sl2StandardGen] : ModularGroup.S ∈ sl2StandardGen))).trans
    (sl2_gen_sum_le_eight_dirichlet N fo)
  linarith

/-! ### 8. Explicit Rational Brooks Gap Constant for `SL(2, ℤ)` -/

private lemma abs_deriv_smoothStep_le {a b : ℝ} (hab : a < b) (x : ℝ) :
    |deriv (smoothStep a b) x| ≤ 8 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlin : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have hcomp : HasDerivAt (smoothStep a b)
      (deriv Real.smoothTransition ((x - a) / (b - a)) * (1 / (b - a))) x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp x hlin
  rw [hcomp.deriv, abs_mul, abs_of_pos (div_pos one_pos hba)]
  calc |deriv Real.smoothTransition ((x - a) / (b - a))| * (1 / (b - a))
      ≤ 8 * (1 / (b - a)) := mul_le_mul_of_nonneg_right (abs_deriv_smoothTransition_le _) (by positivity)
    _ = 8 / (b - a) := by ring

private lemma abs_deriv_eta0_le (x : ℝ) : |deriv eta0 x| ≤ 32 := by
  have hd1 := ((contDiff_smoothStep (-3 / 4) (-1 / 4)).differentiable (by simp) x).hasDerivAt
  have hd2 : HasDerivAt (fun y : ℝ => 1 - smoothStep (1 / 4) (3 / 4) y)
      (-deriv (smoothStep (1 / 4) (3 / 4)) x) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
      (((contDiff_smoothStep (1 / 4) (3 / 4)).differentiable (by simp) x).hasDerivAt)
  have hmul : HasDerivAt eta0
      (deriv (smoothStep (-3 / 4) (-1 / 4)) x * (1 - smoothStep (1 / 4) (3 / 4) x) +
       smoothStep (-3 / 4) (-1 / 4) x * -deriv (smoothStep (1 / 4) (3 / 4)) x) x :=
    hd1.fun_mul hd2
  have h1 := smoothStep_mem_Icc (-3 / 4) (-1 / 4) x
  have h2 := smoothStep_mem_Icc (1 / 4) (3 / 4) x
  have hder1 : |deriv (smoothStep (-3 / 4) (-1 / 4)) x| ≤ 16 := by
    have := abs_deriv_smoothStep_le (by norm_num : (-3 / 4 : ℝ) < -1 / 4) x; linarith
  have hder2 : |deriv (smoothStep (1 / 4) (3 / 4)) x| ≤ 16 := by
    have := abs_deriv_smoothStep_le (by norm_num : (1 / 4 : ℝ) < 3 / 4) x; linarith
  rw [hmul.deriv]
  calc |deriv (smoothStep (-3 / 4) (-1 / 4)) x * (1 - smoothStep (1 / 4) (3 / 4) x) +
          smoothStep (-3 / 4) (-1 / 4) x * -deriv (smoothStep (1 / 4) (3 / 4)) x|
      ≤ |deriv (smoothStep (-3 / 4) (-1 / 4)) x * (1 - smoothStep (1 / 4) (3 / 4) x)| +
        |smoothStep (-3 / 4) (-1 / 4) x * -deriv (smoothStep (1 / 4) (3 / 4)) x| := abs_add_le _ _
    _ = |deriv (smoothStep (-3 / 4) (-1 / 4)) x| * (1 - smoothStep (1 / 4) (3 / 4) x) +
        smoothStep (-3 / 4) (-1 / 4) x * |deriv (smoothStep (1 / 4) (3 / 4)) x| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr h2.2), abs_of_nonneg h1.1]
    _ ≤ 16 * 1 + 1 * 16 := by nlinarith
    _ = 32 := by norm_num

private lemma eucGradSq_w0_le (p : ℝ × ℝ) : eucGradSq w0 p ≤ 14400 := by
  let f1 : ℝ → ℝ := fun x => smoothStep (-3 / 4) (-1 / 2) x * (1 - smoothStep (1 / 2) (3 / 4) x)
  let f2 : ℝ → ℝ := fun y => smoothStep (13 / 20) (17 / 20) y * (1 - smoothStep (5 / 2) 3 y)
  let f3 : ℝ → ℝ := fun y => smoothStep 2 (5 / 2) y
  have hf1_bd (x : ℝ) : 0 ≤ f1 x ∧ f1 x ≤ 1 := by
    have h1 := smoothStep_mem_Icc (-3 / 4) (-1 / 2) x
    have h2 := smoothStep_mem_Icc (1 / 2) (3 / 4) x
    exact ⟨mul_nonneg h1.1 (by linarith), by dsimp [f1]; nlinarith⟩
  have hf2_bd (y : ℝ) : 0 ≤ f2 y ∧ f2 y ≤ 1 := by
    have h1 := smoothStep_mem_Icc (13 / 20) (17 / 20) y
    have h2 := smoothStep_mem_Icc (5 / 2) 3 y
    exact ⟨mul_nonneg h1.1 (by linarith), by dsimp [f2]; nlinarith⟩
  have hf3_bd (y : ℝ) : 0 ≤ f3 y ∧ f3 y ≤ 1 := smoothStep_mem_Icc 2 (5 / 2) y
  have hf1_d (x : ℝ) : |deriv f1 x| ≤ 64 := by
    have hd1 := ((contDiff_smoothStep (-3 / 4) (-1 / 2)).differentiable (by simp) x).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => 1 - smoothStep (1 / 2) (3 / 4) t)
        (-deriv (smoothStep (1 / 2) (3 / 4)) x) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
        (((contDiff_smoothStep (1 / 2) (3 / 4)).differentiable (by simp) x).hasDerivAt)
    have h1 := smoothStep_mem_Icc (-3 / 4) (-1 / 2) x
    have h2 := smoothStep_mem_Icc (1 / 2) (3 / 4) x
    have hder1 : |deriv (smoothStep (-3 / 4) (-1 / 2)) x| ≤ 32 := by
      have := abs_deriv_smoothStep_le (by norm_num : (-3 / 4 : ℝ) < -1 / 2) x; linarith
    have hder2 : |deriv (smoothStep (1 / 2) (3 / 4)) x| ≤ 32 := by
      have := abs_deriv_smoothStep_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) x; linarith
    rw [(hd1.fun_mul hd2).deriv]
    have htri := abs_add_le
      (deriv (smoothStep (-3 / 4) (-1 / 2)) x * (1 - smoothStep (1 / 2) (3 / 4) x))
      (smoothStep (-3 / 4) (-1 / 2) x * -deriv (smoothStep (1 / 2) (3 / 4)) x)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr h2.2), abs_of_nonneg h1.1] at htri
    nlinarith
  have hf2_d (y : ℝ) : |deriv f2 y| ≤ 56 := by
    have hd1 := ((contDiff_smoothStep (13 / 20) (17 / 20)).differentiable (by simp) y).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => 1 - smoothStep (5 / 2) 3 t)
        (-deriv (smoothStep (5 / 2) 3) y) y := by
      simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub
        (((contDiff_smoothStep (5 / 2) 3).differentiable (by simp) y).hasDerivAt)
    have h1 := smoothStep_mem_Icc (13 / 20) (17 / 20) y
    have h2 := smoothStep_mem_Icc (5 / 2) 3 y
    have hder1 : |deriv (smoothStep (13 / 20) (17 / 20)) y| ≤ 40 := by
      have := abs_deriv_smoothStep_le (by norm_num : (13 / 20 : ℝ) < 17 / 20) y; linarith
    have hder2 : |deriv (smoothStep (5 / 2) 3) y| ≤ 16 := by
      have := abs_deriv_smoothStep_le (by norm_num : (5 / 2 : ℝ) < 3) y; linarith
    rw [(hd1.fun_mul hd2).deriv]
    have htri := abs_add_le
      (deriv (smoothStep (13 / 20) (17 / 20)) y * (1 - smoothStep (5 / 2) 3 y))
      (smoothStep (13 / 20) (17 / 20) y * -deriv (smoothStep (5 / 2) 3) y)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr h2.2), abs_of_nonneg h1.1] at htri
    nlinarith
  have hf3_d (y : ℝ) : |deriv f3 y| ≤ 16 := by
    have := abs_deriv_smoothStep_le (by norm_num : (2 : ℝ) < 5 / 2) y; linarith
  have hcd1 : ContDiff ℝ ∞ f1 :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  have hcd2 : ContDiff ℝ ∞ f2 :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  have hcd3 : ContDiff ℝ ∞ f3 := contDiff_smoothStep _ _
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => f1 q.1)
      (deriv f1 p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hcd1.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => f2 q.2)
      (deriv f2 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hcd2.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => eta0 q.1)
      (deriv eta0 p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (contDiff_eta0.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  have h4 : HasFDerivAt (fun q : ℝ × ℝ => f3 q.2)
      (deriv f3 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hcd3.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have hfd_w0 : HasFDerivAt w0
      (f1 p.1 • (deriv f2 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
       f2 p.2 • (deriv f1 p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
       (eta0 p.1 • (deriv f3 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        f3 p.2 • (deriv eta0 p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    (h1.fun_mul h2).fun_add (h3.fun_mul h4)
  have h10 : fderiv ℝ w0 p (1, 0) = f2 p.2 * deriv f1 p.1 + f3 p.2 * deriv eta0 p.1 := by
    rw [hfd_w0.fderiv]; simp [smul_eq_mul]
  have h01 : fderiv ℝ w0 p (0, 1) = f1 p.1 * deriv f2 p.2 + eta0 p.1 * deriv f3 p.2 := by
    rw [hfd_w0.fderiv]; simp [smul_eq_mul]
  have hdx : |fderiv ℝ w0 p (1, 0)| ≤ 96 := by
    rw [h10]
    have h2' := hf2_bd p.2; have h3' := hf3_bd p.2
    have h1' := hf1_d p.1; have he' := abs_deriv_eta0_le p.1
    have hf2a : |f2 p.2| ≤ 1 := abs_le.mpr ⟨by linarith, h2'.2⟩
    have hf3a : |f3 p.2| ≤ 1 := abs_le.mpr ⟨by linarith, h3'.2⟩
    have htri : |f2 p.2 * deriv f1 p.1 + f3 p.2 * deriv eta0 p.1| ≤
        |f2 p.2| * |deriv f1 p.1| + |f3 p.2| * |deriv eta0 p.1| := by
      simpa [abs_mul] using abs_add_le (f2 p.2 * deriv f1 p.1) (f3 p.2 * deriv eta0 p.1)
    nlinarith [abs_nonneg (f2 p.2), abs_nonneg (f3 p.2), abs_nonneg (deriv f1 p.1), abs_nonneg (deriv eta0 p.1)]
  have hdy : |fderiv ℝ w0 p (0, 1)| ≤ 72 := by
    rw [h01]
    have h1' := hf1_bd p.1; have he' := eta0_mem_Icc p.1
    have h2' := hf2_d p.2; have h3' := hf3_d p.2
    have hf1a : |f1 p.1| ≤ 1 := abs_le.mpr ⟨by linarith, h1'.2⟩
    have hea : |eta0 p.1| ≤ 1 := abs_le.mpr ⟨by linarith, he'.2⟩
    have htri : |f1 p.1 * deriv f2 p.2 + eta0 p.1 * deriv f3 p.2| ≤
        |f1 p.1| * |deriv f2 p.2| + |eta0 p.1| * |deriv f3 p.2| := by
      simpa [abs_mul] using abs_add_le (f1 p.1 * deriv f2 p.2) (eta0 p.1 * deriv f3 p.2)
    nlinarith [abs_nonneg (f1 p.1), abs_nonneg (eta0 p.1), abs_nonneg (deriv f2 p.2), abs_nonneg (deriv f3 p.2)]
  unfold eucGradSq
  have hsq1 : (fderiv ℝ w0 p (1, 0)) ^ 2 ≤ 96 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (fderiv ℝ w0 p (1, 0))]
  have hsq2 : (fderiv ℝ w0 p (0, 1)) ^ 2 ≤ 72 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (fderiv ℝ w0 p (0, 1))]
  nlinarith

private lemma W0_ge_one {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) : 1 ≤ W0 p := by
  let z : UpperHalfPlane := ⟨Complex.equivRealProdCLM.symm p, hp⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  let w : ℝ × ℝ := mobiusAct g p
  have hw_uhp : 0 < w.2 := mobiusAct_mem_uhp g hp
  have hw_eq : ((g • z : UpperHalfPlane) : ℂ) = Complex.equivRealProdCLM.symm w := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, mobiusAct_toComplex g hp]
    simp [z]
  have hre : |w.1| ≤ 1 / 2 := by
    have h2 := hg.2
    change |((g • z : UpperHalfPlane) : ℂ).re| ≤ 1 / 2 at h2
    rw [hw_eq] at h2; simpa using h2
  have him : 17 / 20 ≤ w.2 := by
    have h1 := hg.1
    rw [hw_eq, Complex.normSq_apply] at h1
    have hnorm : 1 ≤ w.1 ^ 2 + w.2 ^ 2 := by simpa [sq] using h1
    have hsq : w.1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hre]
    nlinarith [hw_uhp]
  rw [← W0_inv g hp]
  obtain ⟨U, F, _, hwU, _, hF⟩ := exists_nhds_finset_support hw_uhp
  have hF0 : ∀ γ, γ ∉ F → w0 (mobiusAct γ⁻¹ w) = 0 := fun γ hγ =>
    by_contra fun hne => hF w hwU γ hγ (w0_support_bounds hne)
  rcases le_or_gt w.2 (5 / 2) with hy | hy
  · rw [W0, tsum_eq_sum hF0]
    have h1 : 1 ≤ w0 (mobiusAct (1 : SL(2, ℤ))⁻¹ w) := by
      rw [inv_one, mobiusAct_one]; exact w0_ge_one_on_core hre him hy
    have hmem : (1 : SL(2, ℤ)) ∈ F := by_contra fun hnot => by linarith [hF0 1 hnot]
    exact h1.trans (Finset.single_le_sum (f := fun h : SL(2, ℤ) => w0 (mobiusAct h⁻¹ w))
      (fun _ _ => w0_nonneg _) hmem)
  · let n : ℤ := ⌊w.1⌋
    let F' : Finset SL(2, ℤ) := F ∪ {ModularGroup.T ^ n, ModularGroup.T ^ (n + 1)}
    have hF'0 : ∀ γ, γ ∉ F' → w0 (mobiusAct γ⁻¹ w) = 0 := fun γ hγ =>
      hF0 γ fun h => hγ (Finset.mem_union_left _ h)
    rw [W0, tsum_eq_sum hF'0]
    have hne : ModularGroup.T ^ n ≠ ModularGroup.T ^ (n + 1) := fun h => by
      have h01 := congrArg (fun m : SL(2, ℤ) => m 0 1) h
      simp [ModularGroup.coe_T_zpow] at h01
    have hsub : ({ModularGroup.T ^ n, ModularGroup.T ^ (n + 1)} : Finset SL(2, ℤ)) ⊆ F' :=
      Finset.subset_union_right
    have hsum_le : w0 (mobiusAct (ModularGroup.T ^ n)⁻¹ w) + w0 (mobiusAct (ModularGroup.T ^ (n + 1))⁻¹ w) ≤
        ∑ h ∈ F', w0 (mobiusAct h⁻¹ w) := by
      rw [← Finset.sum_pair (f := fun h : SL(2, ℤ) => w0 (mobiusAct h⁻¹ w)) hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => w0_nonneg _
    have hterm (k : ℤ) : eta0 (w.1 - (k : ℝ)) ≤ w0 (mobiusAct (ModularGroup.T ^ k)⁻¹ w) := by
      rw [← zpow_neg, mobiusAct_T_zpow]; unfold w0
      have hsub' : w.1 + ((-k : ℤ) : ℝ) = w.1 - (k : ℝ) := by push_cast; ring
      rw [hsub', smoothStep_eq_one (by norm_num : (2 : ℝ) < 5 / 2) hy.le, mul_one]
      have hchi : 0 ≤ (smoothStep (-3 / 4) (-1 / 2) (w.1 - (k : ℝ)) *
          (1 - smoothStep (1 / 2) (3 / 4) (w.1 - (k : ℝ)))) *
          (smoothStep (13 / 20) (17 / 20) w.2 * (1 - smoothStep (5 / 2) 3 w.2)) :=
        mul_nonneg
          (mul_nonneg (smoothStep_mem_Icc _ _ _).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ _).2))
          (mul_nonneg (smoothStep_mem_Icc _ _ _).1 (sub_nonneg.mpr (smoothStep_mem_Icc _ _ _).2))
      linarith
    have hsum_one : eta0 (w.1 - (n : ℝ)) + eta0 (w.1 - ((n + 1 : ℤ) : ℝ)) = 1 := by
      have h1 := eta0_add_shift_one (sub_nonneg.mpr (Int.floor_le w.1))
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one w.1))
      rw [show w.1 - ((n + 1 : ℤ) : ℝ) = w.1 - (n : ℝ) - 1 by push_cast; ring]
      exact h1
    linarith [hterm n, hterm (n + 1), hsum_one, hsum_le]

private lemma sl2Box_card_le (M : ℕ) : (sl2Box M).card ≤ (2 * M + 1) ^ 4 := by
  let S : Finset (Fin 2 → Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 => Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hinj : Set.InjOn (fun g : SL(2, ℤ) => fun i j => g⁻¹ i j) (sl2Box M) :=
    fun g₁ _ g₂ _ h => inv_injective (by ext i j; exact congrFun (congrFun h i) j)
  have hmaps : Set.MapsTo (fun g : SL(2, ℤ) => fun i j => g⁻¹ i j) (sl2Box M) S := by
    intro g hg
    rw [Finset.mem_coe, sl2Box, Set.Finite.mem_toFinset] at hg
    simp only [S, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i j; exact abs_le.mp (hg i j)
  have hcard := Finset.card_le_card_of_injOn (fun g : SL(2, ℤ) => fun i j => g⁻¹ i j) hmaps hinj
  have hS : S.card = (2 * M + 1) ^ 4 := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    have : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]; ring
  omega

private lemma sl2_col_reduce_word : ∀ (n : ℕ) (a c : ℤ),
    a.natAbs + c.natAbs = n → (∃ b d : ℤ, a * d - b * c = 1) →
    ∃ l : List SL(2, ℤ), (∀ s ∈ l, s ∈ sl2StandardGen) ∧ l.length ≤ 2 * n + 2 ∧
      (l.prod : SL(2, ℤ)) 0 0 * a + (l.prod : SL(2, ℤ)) 0 1 * c = 1 ∧
      (l.prod : SL(2, ℤ)) 1 0 * a + (l.prod : SL(2, ℤ)) 1 1 * c = 0 ∧
      ((l.prod : SL(2, ℤ)) 0 0).natAbs ≤ max c.natAbs 1 ∧
      ((l.prod : SL(2, ℤ)) 0 1).natAbs ≤ max a.natAbs 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a c hn ⟨b, d, hdet⟩
    by_cases hc0 : c = 0
    · subst hc0
      have ha1 : a = 1 ∨ a = -1 := by
        rw [mul_zero, sub_zero] at hdet
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      rcases ha1 with rfl | rfl
      · refine ⟨[], by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> simp
      · refine ⟨[ModularGroup.S, ModularGroup.S], by simp [sl2StandardGen], by simp, ?_, ?_, ?_, ?_⟩ <;>
          simp [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mul]
    · by_cases ha0 : a = 0
      · subst ha0
        have hc1 : c = 1 ∨ c = -1 := by
          rw [zero_mul, zero_sub] at hdet
          have hbc : (-b) * c = 1 := by linarith
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hbc with ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl h
          · exact Or.inr h
        rcases hc1 with rfl | rfl
        · refine ⟨[ModularGroup.S⁻¹], by simp [sl2StandardGen], by simp, ?_, ?_, ?_, ?_⟩ <;>
            simp [ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv]
        · refine ⟨[ModularGroup.S], by simp [sl2StandardGen], by simp, ?_, ?_, ?_, ?_⟩ <;>
            simp [ModularGroup.S]
      · by_cases heq_ac : a.natAbs = c.natAbs
        · have hac : a = c ∨ a = -c := Int.natAbs_eq_natAbs_iff.mp heq_ac
          have hc1 : c = 1 ∨ c = -1 := by
            have hdvd : c ∣ 1 := by
              rcases hac with rfl | rfl
              · exact ⟨d - b, by linarith⟩
              · exact ⟨-d - b, by linarith⟩
            exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
          rcases hc1 with rfl | rfl <;> rcases hac with rfl | rfl
          · refine ⟨[ModularGroup.S, ModularGroup.T, ModularGroup.S⁻¹], by simp [sl2StandardGen], ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil]; omega
            all_goals simp [ModularGroup.S, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mul,
              Matrix.SpecialLinearGroup.coe_inv]
          · refine ⟨[ModularGroup.S, ModularGroup.T⁻¹, ModularGroup.S], by simp [sl2StandardGen], ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil]; omega
            all_goals simp [ModularGroup.S, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mul,
              Matrix.SpecialLinearGroup.coe_inv]
          · refine ⟨[ModularGroup.S, ModularGroup.T, ModularGroup.S], by simp [sl2StandardGen], ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil]; omega
            all_goals simp [ModularGroup.S, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mul]
          · refine ⟨[ModularGroup.S, ModularGroup.T⁻¹, ModularGroup.S⁻¹], by simp [sl2StandardGen], ?_, ?_, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil]; omega
            all_goals simp [ModularGroup.S, ModularGroup.T, Matrix.SpecialLinearGroup.coe_mul,
              Matrix.SpecialLinearGroup.coe_inv]
        · by_cases hge : c.natAbs ≤ a.natAbs
          · let s : ℤ := if (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) then 1 else -1
            let a' : ℤ := a - s * c
            have hs_abs : (-s).natAbs = 1 := by dsimp [s]; split_ifs <;> decide
            have ha'_abs : a'.natAbs + c.natAbs = a.natAbs := by
              dsimp [a', s]; split_ifs <;> omega
            have ha'0 : a' ≠ 0 := by intro h0; rw [h0] at ha'_abs; simp at ha'_abs; exact heq_ac ha'_abs.symm
            have ha'_lt : a'.natAbs + c.natAbs < n := by omega
            have hdet' : a' * d - (b - s * d) * c = 1 := by dsimp [a']; linear_combination hdet
            obtain ⟨l', hl'm, hl'len, h0, h1, hw0, hw1⟩ := ih _ ha'_lt a' c rfl ⟨b - s * d, d, hdet'⟩
            let tgen : SL(2, ℤ) := if (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0) then ModularGroup.T⁻¹ else ModularGroup.T
            have htmem : tgen ∈ sl2StandardGen := by
              dsimp [tgen]; split_ifs <;> simp [sl2StandardGen]
            have htmat : (tgen : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -s; 0, 1] := by
              dsimp [tgen, s]; split_ifs <;>
                simp [ModularGroup.T, Matrix.SpecialLinearGroup.coe_inv]
            refine ⟨l' ++ [tgen], fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hg with h | h
              · exact hl'm g h
              · rw [List.mem_singleton.mp h]; exact htmem
            · simp only [List.length_append, List.length_singleton]; omega
            · have hprod : ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) = l'.prod.1 * !![1, -s; 0, 1] := by
                rw [List.prod_append, List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, htmat]
              change ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * a +
                ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * c = 1
              rw [hprod]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp [a'] at h0; linear_combination h0
            · have hprod : ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) = l'.prod.1 * !![1, -s; 0, 1] := by
                rw [List.prod_append, List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, htmat]
              change ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * a +
                ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * c = 0
              rw [hprod]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp [a'] at h1; linear_combination h1
            · have hprod : ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) = l'.prod.1 * !![1, -s; 0, 1] := by
                rw [List.prod_append, List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, htmat]
              have h00 : ((l' ++ [tgen]).prod : SL(2, ℤ)) 0 0 = l'.prod 0 0 := by
                rw [hprod]; simp [Matrix.mul_apply, Fin.sum_univ_two]
              rw [h00]; exact hw0
            · have hprod : ((l' ++ [tgen]).prod : Matrix (Fin 2) (Fin 2) ℤ) = l'.prod.1 * !![1, -s; 0, 1] := by
                rw [List.prod_append, List.prod_singleton, Matrix.SpecialLinearGroup.coe_mul, htmat]
              have h01 : ((l' ++ [tgen]).prod : SL(2, ℤ)) 0 1 = l'.prod 0 0 * (-s) + l'.prod 0 1 := by
                rw [hprod]; simp [Matrix.mul_apply, Fin.sum_univ_two]
              rw [h01]
              have htri : (l'.prod 0 0 * (-s) + l'.prod 0 1).natAbs ≤
                  (l'.prod 0 0).natAbs + (l'.prod 0 1).natAbs := by
                calc (l'.prod 0 0 * (-s) + l'.prod 0 1).natAbs
                    ≤ (l'.prod 0 0 * (-s)).natAbs + (l'.prod 0 1).natAbs := Int.natAbs_add_le _ _
                  _ = (l'.prod 0 0).natAbs * (-s).natAbs + (l'.prod 0 1).natAbs := by rw [Int.natAbs_mul]
                  _ = (l'.prod 0 0).natAbs + (l'.prod 0 1).natAbs := by rw [hs_abs, mul_one]
              omega
          · let s : ℤ := if (0 < -c ∧ 0 < a) ∨ (-c < 0 ∧ a < 0) then 1 else -1
            let a'' : ℤ := -c - s * a
            have hs_abs : (-s).natAbs = 1 := by dsimp [s]; split_ifs <;> decide
            have ha''_abs : a''.natAbs + a.natAbs = c.natAbs := by
              dsimp [a'', s]; split_ifs <;> omega
            have ha''_ne : a'' ≠ 0 := by intro h0; rw [h0] at ha''_abs; simp at ha''_abs; exact heq_ac ha''_abs
            have hlt : a''.natAbs + a.natAbs < n := by omega
            have hdet'' : a'' * b - (-d - s * b) * a = 1 := by dsimp [a'']; linear_combination hdet
            obtain ⟨l', hl'm, hl'len, h0, h1, hw0, hw1⟩ := ih _ hlt a'' a rfl ⟨-d - s * b, b, hdet''⟩
            let tgen : SL(2, ℤ) := if (0 < -c ∧ 0 < a) ∨ (-c < 0 ∧ a < 0) then ModularGroup.T⁻¹ else ModularGroup.T
            have htmem : tgen ∈ sl2StandardGen := by
              dsimp [tgen]; split_ifs <;> simp [sl2StandardGen]
            have htmat : ((tgen * ModularGroup.S : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-s, -1; 1, 0] := by
              dsimp [tgen, s]; split_ifs <;>
                simp [ModularGroup.T, Matrix.SpecialLinearGroup.coe_inv]
            have hprod : ((l' ++ [tgen, ModularGroup.S]).prod : Matrix (Fin 2) (Fin 2) ℤ) =
                l'.prod.1 * !![-s, -1; 1, 0] := by
              rw [List.prod_append, List.prod_cons, List.prod_singleton,
                Matrix.SpecialLinearGroup.coe_mul, htmat]
            refine ⟨l' ++ [tgen, ModularGroup.S], fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hg with h | h
              · exact hl'm g h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl
                · exact htmem
                · simp [sl2StandardGen]
            · simp only [List.length_append, List.length_cons, List.length_nil]; omega
            · rw [hprod]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp [a''] at h0; linear_combination h0
            · rw [hprod]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
                Matrix.cons_val_zero, Matrix.cons_val_one]
              dsimp [a''] at h1; linear_combination h1
            · have h00 : ((l' ++ [tgen, ModularGroup.S]).prod : SL(2, ℤ)) 0 0 =
                  l'.prod 0 0 * (-s) + l'.prod 0 1 := by
                rw [hprod]; simp [Matrix.mul_apply, Fin.sum_univ_two]
              rw [h00]
              have htri : (l'.prod 0 0 * (-s) + l'.prod 0 1).natAbs ≤
                  (l'.prod 0 0).natAbs + (l'.prod 0 1).natAbs := by
                calc (l'.prod 0 0 * (-s) + l'.prod 0 1).natAbs
                    ≤ (l'.prod 0 0 * (-s)).natAbs + (l'.prod 0 1).natAbs := Int.natAbs_add_le _ _
                  _ = (l'.prod 0 0).natAbs * (-s).natAbs + (l'.prod 0 1).natAbs := by rw [Int.natAbs_mul]
                  _ = (l'.prod 0 0).natAbs + (l'.prod 0 1).natAbs := by rw [hs_abs, mul_one]
              omega
            · have h01 : ((l' ++ [tgen, ModularGroup.S]).prod : SL(2, ℤ)) 0 1 = -l'.prod 0 0 := by
                rw [hprod]; simp [Matrix.mul_apply, Fin.sum_univ_two]
              rw [h01, Int.natAbs_neg]; exact hw0

private lemma sl2_word_length_le_of_box {M : ℕ} (hM : 1 ≤ M) {g : SL(2, ℤ)}
    (hg : ∀ i j : Fin 2, |g i j| ≤ (M : ℤ)) :
    ∃ l : List SL(2, ℤ), (∀ s ∈ l, s ∈ sl2StandardGen) ∧ l.prod = g ∧ l.length ≤ 2 * M ^ 2 + 4 * M + 4 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.property
  obtain ⟨lw, hlm, hllen, h0, h1, hw0, hw1⟩ := sl2_col_reduce_word _ (g 0 0) (g 1 0) rfl ⟨g 0 1, g 1 1, hdet⟩
  set w := lw.prod
  set k : ℤ := w 0 0 * g 0 1 + w 0 1 * g 1 1
  have hwg : w * g = ModularGroup.T ^ k := by
    apply Subtype.ext; ext i j
    have hwg00 : (w * g) 0 0 = 1 := by change (w.1 * g.1) 0 0 = 1; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
    have hwg10 : (w * g) 1 0 = 0 := by change (w.1 * g.1) 1 0 = 0; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
    have hwg01 : (w * g) 0 1 = k := by change (w.1 * g.1) 0 1 = k; simp [k, Matrix.mul_apply, Fin.sum_univ_two]
    have hwg11 : (w * g) 1 1 = 1 := by
      have hd := (Matrix.det_fin_two (w * g).1).symm.trans (w * g).property
      rw [hwg00, hwg10] at hd; linarith
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hwg00, hwg01, hwg10, hwg11]
  have ha_le : (g 0 0).natAbs ≤ M := by have := abs_le.mp (hg 0 0); omega
  have hb_le : (g 0 1).natAbs ≤ M := by have := abs_le.mp (hg 0 1); omega
  have hc_le : (g 1 0).natAbs ≤ M := by have := abs_le.mp (hg 1 0); omega
  have hd_le : (g 1 1).natAbs ≤ M := by have := abs_le.mp (hg 1 1); omega
  have hk_le : k.natAbs ≤ 2 * M ^ 2 := by
    have h1' : (w 0 0).natAbs ≤ M := hw0.trans (max_le hc_le hM)
    have h2' : (w 0 1).natAbs ≤ M := hw1.trans (max_le ha_le hM)
    have htri : k.natAbs ≤ (w 0 0).natAbs * (g 0 1).natAbs + (w 0 1).natAbs * (g 1 1).natAbs := by
      dsimp [k]; exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_mul, Int.natAbs_mul])
    calc k.natAbs ≤ M * M + M * M := htri.trans (Nat.add_le_add (Nat.mul_le_mul h1' hb_le) (Nat.mul_le_mul h2' hd_le))
      _ = 2 * M ^ 2 := by ring
  let lt : List SL(2, ℤ) := List.replicate k.natAbs (if 0 ≤ k then ModularGroup.T else ModularGroup.T⁻¹)
  have hlt_prod : lt.prod = ModularGroup.T ^ k := by
    dsimp [lt]; rw [List.prod_replicate]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_left hk0]
      conv_rhs => rw [← Int.natAbs_of_nonneg hk0]
      rw [zpow_natCast]
    · rw [ite_eq_right hk0]
      conv_rhs => rw [show k = -(k.natAbs : ℤ) by omega]
      rw [zpow_neg, zpow_natCast, inv_pow]
  have hlt_mem : ∀ s ∈ lt, s ∈ sl2StandardGen := fun s hs => by
    rw [List.mem_replicate] at hs; rcases hs with ⟨_, rfl⟩; split_ifs <;> simp [sl2StandardGen]
  let lwinv : List SL(2, ℤ) := (lw.map Inv.inv).reverse
  have hlwinv_prod : lwinv.prod = w⁻¹ := by
    have hrev : ∀ xs : List SL(2, ℤ), (xs.map Inv.inv).reverse.prod = xs.prod⁻¹ := fun xs => by
      induction xs with
      | nil => simp
      | cons a t ih => simp [List.prod_append, ih, mul_inv_rev]
    exact hrev lw
  have hlwinv_mem : ∀ s ∈ lwinv, s ∈ sl2StandardGen := fun s hs => by
    rw [List.mem_reverse, List.mem_map] at hs; obtain ⟨t, ht, rfl⟩ := hs
    have hts := hlm t ht
    simp only [sl2StandardGen, Finset.mem_insert, Finset.mem_singleton] at hts ⊢
    rcases hts with rfl | rfl | rfl | rfl <;> simp
  refine ⟨lwinv ++ lt, fun s hs => (List.mem_append.mp hs).elim (hlwinv_mem s) (hlt_mem s), ?_, ?_⟩
  · rw [List.prod_append, hlwinv_prod, hlt_prod, ← hwg, inv_mul_cancel_left]
  · simp only [List.length_append, lwinv, List.length_reverse, List.length_map, lt, List.length_replicate]
    omega

private lemma brooks_core_energy_explicit :
    ∀ (N : ℕ) [NeZero N] (f : (sl2CongruenceReduction N).range → ℝ) (L : ℝ), 1 ≤ L →
      (∑ q : (sl2CongruenceReduction N).range,
        ∫ p in modularD0 ∩ {p | p.2 < 4},
          eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p) ≤
        (32 * (230400 * (763 : ℝ) ^ 12) * ((763 : ℝ) ^ 4 * (300000 : ℝ) ^ 2)) *
          dirichletEnergy (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) f := by
  let K : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (17 / 20 : ℝ) 4
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKsub : K ⊆ upperHalfPlaneSet := fun p hp => by show 0 < p.2; linarith [hp.2.1]
  have hcard : (coreFinset.card : ℝ) ≤ (763 : ℝ) ^ 4 := by
    have h := sl2Box_card_le 381
    exact_mod_cast (show coreFinset.card ≤ 763 ^ 4 by simpa [coreFinset] using h)
  have hw0_mob (h : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ K) :
      eucGradSq (fun w => w0 (mobiusAct h⁻¹ w)) p ≤ 57600 := by
    have hp_uhp : 0 < p.2 := hKsub hp
    have hconf := hypGradSq_comp_mobius h⁻¹ w0 hp_uhp (contDiff_w0.differentiable (by simp) _)
    unfold hypGradSq at hconf
    have hmob_im : (mobiusAct h⁻¹ p).2 = p.2 / mobiusDenom h⁻¹ p := rfl
    rw [hmob_im] at hconf
    have hden_pos := mobiusDenom_pos h⁻¹ hp_uhp
    have hrat : eucGradSq (fun w => w0 (mobiusAct h⁻¹ w)) p =
        (1 / mobiusDenom h⁻¹ p) ^ 2 * eucGradSq w0 (mobiusAct h⁻¹ p) := by
      have hp2 : p.2 ^ 2 ≠ 0 := pow_ne_zero 2 hp_uhp.ne'
      have : p.2 ^ 2 * eucGradSq (fun w => w0 (mobiusAct h⁻¹ w)) p =
          p.2 ^ 2 * ((1 / mobiusDenom h⁻¹ p) ^ 2 * eucGradSq w0 (mobiusAct h⁻¹ p)) := by
        unfold eucGradSq; rw [← hconf]; ring
      exact mul_left_cancel₀ hp2 this
    have hden_ge : 1 / 2 ≤ mobiusDenom h⁻¹ p := by
      by_cases hc0 : h⁻¹ 1 0 = 0
      · have hdetZ : h⁻¹ 0 0 * h⁻¹ 1 1 = 1 := by
          have := (Matrix.det_fin_two h⁻¹.1).symm.trans h⁻¹.property
          rw [hc0, mul_zero, sub_zero] at this; exact this
        have hd2 : ((h⁻¹ 1 1 : ℤ) : ℝ) ^ 2 = 1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
        unfold mobiusDenom; rw [hc0]; simp only [Int.cast_zero, zero_mul, zero_add, zero_pow two_ne_zero, add_zero]
        rw [hd2]; norm_num
      · have hc1 : (1 : ℝ) ≤ |(h⁻¹ 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
        have hcsq : 1 ≤ ((h⁻¹ 1 0 : ℤ) : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
        have hy : (17 / 20 : ℝ) ≤ p.2 := hp.2.1
        unfold mobiusDenom; nlinarith [sq_nonneg ((h⁻¹ 1 0 : ℝ) * p.1 + (h⁻¹ 1 1 : ℝ))]
    have hinv_le : (1 / mobiusDenom h⁻¹ p) ^ 2 ≤ 4 := by
      have h1 : 1 / mobiusDenom h⁻¹ p ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
      nlinarith [div_nonneg zero_le_one hden_pos.le]
    rw [hrat]
    calc (1 / mobiusDenom h⁻¹ p) ^ 2 * eucGradSq w0 (mobiusAct h⁻¹ p)
        ≤ 4 * 14400 := mul_le_mul hinv_le (eucGradSq_w0_le _) (by unfold eucGradSq; positivity) (by norm_num)
      _ = 57600 := by norm_num
  let D_core : Set (ℝ × ℝ) := modularD0 ∩ {p | p.2 < 4}
  have hD_open : IsOpen D_core := isOpen_modularD0.inter (isOpen_lt continuous_snd continuous_const)
  have hD_sub : D_core ⊆ K := fun p hp => ⟨⟨hp.1.1.le, hp.1.2.1.le⟩, ⟨(modularD0_im_gt hp.1).le, hp.2.le⟩⟩
  have hM_le : ∀ p ∈ D_core, (∑ h ∈ coreFinset, eucGradSq (fun w => pBump (mobiusAct h⁻¹ w)) p) ≤
      230400 * (763 : ℝ) ^ 12 := fun p hp => by
    have hpK : p ∈ K := hD_sub hp
    have hp_uhp : p ∈ upperHalfPlaneSet := hKsub hpK
    have hW1 : 1 ≤ W0 p := W0_ge_one hp_uhp
    have hWpos : 0 < W0 p := by linarith
    have hloc_W : W0 =ᶠ[𝓝 p] fun w => ∑ γ ∈ coreFinset, w0 (mobiusAct γ⁻¹ w) := by
      filter_upwards [hD_open.mem_nhds hp] with w hw
      have hw2 : w.2 < 4 := hw.2
      exact tsum_eq_sum fun γ hγ => by_contra fun hne =>
        coreFinset_spec (abs_le.mpr ⟨by linarith [hw.1.1], hw.1.2.1.le⟩)
          (by linarith [modularD0_im_gt hw.1]) (by linarith) hγ (w0_support_bounds hne)
    have hdiff_w (γ : SL(2, ℤ)) : DifferentiableAt ℝ (fun w => w0 (mobiusAct γ⁻¹ w)) p :=
      ((contDiff_w0.comp_contDiffOn (contDiffOn_mobiusAct γ⁻¹)).contDiffAt
        (isOpen_uhp.mem_nhds hp_uhp)).differentiableAt (by simp)
    have hfd_W : fderiv ℝ W0 p = ∑ γ ∈ coreFinset, fderiv ℝ (fun w => w0 (mobiusAct γ⁻¹ w)) p := by
      rw [hloc_W.fderiv_eq]
      exact (HasFDerivAt.fun_sum fun γ _ => (hdiff_w γ).hasFDerivAt).fderiv
    have hW_grad : eucGradSq W0 p ≤ (coreFinset.card : ℝ) ^ 2 * 57600 := by
      have hdir (u : ℝ × ℝ) : (fderiv ℝ W0 p u) ^ 2 ≤
          (coreFinset.card : ℝ) * ∑ γ ∈ coreFinset, (fderiv ℝ (fun w => w0 (mobiusAct γ⁻¹ w)) p u) ^ 2 := by
        rw [hfd_W, FunLike.coe_sum, Finset.sum_apply]
        exact sq_sum_le_card_mul_sum_sq
      unfold eucGradSq
      have hadd := add_le_add (hdir (1, 0)) (hdir (0, 1))
      rw [← mul_add, ← Finset.sum_add_distrib] at hadd
      have hsum_le : ∑ γ ∈ coreFinset,
          ((fderiv ℝ (fun w => w0 (mobiusAct γ⁻¹ w)) p (1, 0)) ^ 2 +
            (fderiv ℝ (fun w => w0 (mobiusAct γ⁻¹ w)) p (0, 1)) ^ 2) ≤ (coreFinset.card : ℝ) * 57600 := by
        calc _ ≤ ∑ _γ ∈ coreFinset, (57600 : ℝ) := Finset.sum_le_sum fun γ _ => hw0_mob γ hpK
          _ = (coreFinset.card : ℝ) * 57600 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (fderiv ℝ W0 p (1, 0)) ^ 2 + (fderiv ℝ W0 p (0, 1)) ^ 2
          ≤ (coreFinset.card : ℝ) * ((coreFinset.card : ℝ) * 57600) :=
            hadd.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
        _ = (coreFinset.card : ℝ) ^ 2 * 57600 := by ring
    have hterm (h : SL(2, ℤ)) (hh : h ∈ coreFinset) :
        eucGradSq (fun w => pBump (mobiusAct h⁻¹ w)) p ≤ 230400 * (763 : ℝ) ^ 8 := by
      have hpb_eq : (fun w => pBump (mobiusAct h⁻¹ w)) =ᶠ[𝓝 p] fun w => w0 (mobiusAct h⁻¹ w) / W0 w := by
        filter_upwards [isOpen_uhp.mem_nhds hp_uhp] with w hw
        simp [pBump, W0_inv h⁻¹ hw]
      have hWdiff : DifferentiableAt ℝ W0 p :=
        (contDiffOn_W0.contDiffAt (isOpen_uhp.mem_nhds hp_uhp)).differentiableAt (by simp)
      have hq : HasFDerivAt (fun w => w0 (mobiusAct h⁻¹ w) / W0 w)
          ((W0 p ^ 2)⁻¹ • (W0 p • fderiv ℝ (fun w => w0 (mobiusAct h⁻¹ w)) p -
            w0 (mobiusAct h⁻¹ p) • fderiv ℝ W0 p)) p := by
        have h1 := (hdiff_w h).hasFDerivAt.fun_mul
          ((hasDerivAt_inv hWpos.ne').comp_hasFDerivAt p hWdiff.hasFDerivAt)
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => (div_eq_mul_inv _ _).symm) |>.congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro u
        simp only [add_apply, smul_apply,
          sub_apply, Function.comp_apply, smul_eq_mul]
        field_simp [hWpos.ne']; ring
      have hfd_pb : fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p =
          (W0 p ^ 2)⁻¹ • (W0 p • fderiv ℝ (fun w => w0 (mobiusAct h⁻¹ w)) p -
            w0 (mobiusAct h⁻¹ p) • fderiv ℝ W0 p) := by
        rw [hpb_eq.fderiv_eq, hq.fderiv]
      have hw_le_W : w0 (mobiusAct h⁻¹ p) ≤ W0 p := by
        have heq : W0 p = ∑ γ ∈ coreFinset, w0 (mobiusAct γ⁻¹ p) := hloc_W.self_of_nhds
        rw [heq]
        exact Finset.single_le_sum (f := fun γ : SL(2, ℤ) => w0 (mobiusAct γ⁻¹ p))
          (fun γ _ => w0_nonneg _) hh
      have hdir (u : ℝ × ℝ) : (fderiv ℝ (fun w => pBump (mobiusAct h⁻¹ w)) p u) ^ 2 ≤
          2 * ((fderiv ℝ (fun w => w0 (mobiusAct h⁻¹ w)) p u) ^ 2 + (fderiv ℝ W0 p u) ^ 2) := by
        rw [hfd_pb]
        simp only [sub_apply, smul_apply, smul_eq_mul]
        set a := fderiv ℝ (fun w => w0 (mobiusAct h⁻¹ w)) p u
        set b := fderiv ℝ W0 p u
        have hr : (W0 p ^ 2)⁻¹ * (W0 p * a - w0 (mobiusAct h⁻¹ p) * b) =
            (a - (w0 (mobiusAct h⁻¹ p) / W0 p) * b) / W0 p := by field_simp [hWpos.ne']
        rw [hr, div_pow]
        have hratio_bd : (w0 (mobiusAct h⁻¹ p) / W0 p) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ w0 (mobiusAct h⁻¹ p) / W0 p := div_nonneg (w0_nonneg _) hWpos.le
          have h1 : w0 (mobiusAct h⁻¹ p) / W0 p ≤ 1 := (div_le_one hWpos).mpr hw_le_W
          nlinarith
        have hnum : (a - (w0 (mobiusAct h⁻¹ p) / W0 p) * b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
          have hsq : (a - (w0 (mobiusAct h⁻¹ p) / W0 p) * b) ^ 2 ≤
              2 * a ^ 2 + 2 * ((w0 (mobiusAct h⁻¹ p) / W0 p) ^ 2 * b ^ 2) := by
            nlinarith [sq_nonneg (a + (w0 (mobiusAct h⁻¹ p) / W0 p) * b)]
          nlinarith [sq_nonneg b]
        calc (a - w0 (mobiusAct h⁻¹ p) / W0 p * b) ^ 2 / W0 p ^ 2
            ≤ (a - w0 (mobiusAct h⁻¹ p) / W0 p * b) ^ 2 / 1 :=
              div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (by nlinarith)
          _ ≤ 2 * (a ^ 2 + b ^ 2) := by simpa using hnum
      have hcard1 : (1 : ℝ) ≤ (763 : ℝ) ^ 8 := by norm_num
      have hcard_sq : (coreFinset.card : ℝ) ^ 2 ≤ (763 : ℝ) ^ 8 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
        rw [← pow_mul] at this; exact this
      unfold eucGradSq
      have hsum := add_le_add (hdir (1, 0)) (hdir (0, 1))
      have h1 := hw0_mob h hpK
      unfold eucGradSq at h1 hW_grad
      nlinarith
    calc ∑ h ∈ coreFinset, eucGradSq (fun w => pBump (mobiusAct h⁻¹ w)) p
        ≤ ∑ _h ∈ coreFinset, (230400 * (763 : ℝ) ^ 8) := Finset.sum_le_sum hterm
      _ = (coreFinset.card : ℝ) * (230400 * (763 : ℝ) ^ 8) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (763 : ℝ) ^ 4 * (230400 * (763 : ℝ) ^ 8) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 230400 * (763 : ℝ) ^ 12 := by ring
  intro N _ f L hL
  have hL0 : 0 < L := by linarith
  set π := (sl2CongruenceReduction N).rangeRestrict
  have hvol_K : (volume K).toReal ≤ 4 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hq : ∀ q, ∫ p in D_core, eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p ≤
      4 * (230400 * (763 : ℝ) ^ 12) * ∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) ^ 2 := fun q => by
    let vq : ℝ × ℝ → ℝ := fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)
    have hint_vq : IntegrableOn (eucGradSq vq) D_core :=
      (((continuousOn_eucGradSq ((contDiffOn_brooksTest f hL0).comp (contDiffOn_mobiusAct _)
        fun w hw => mobiusAct_mem_uhp _ hw)).mono hKsub).integrableOn_compact hKc).mono_set hD_sub
    have hD_fin : volume D_core ≠ ⊤ := (lt_of_le_of_lt (measure_mono hD_sub) hKc.measure_lt_top).ne
    have hle := setIntegral_mono_on hint_vq (integrableOn_const hD_fin) hD_open.measurableSet fun p hp =>
      (core_pointwise_grad N f hL0 q hp).trans (mul_le_mul_of_nonneg_right (hM_le p hp)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hle
    have hvol_le : (volume D_core).toReal ≤ 4 :=
      (ENNReal.toReal_mono hKc.measure_lt_top.ne (measure_mono hD_sub)).trans hvol_K
    have hmul : (volume D_core).toReal * ((230400 * (763 : ℝ) ^ 12) * ∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) ^ 2) ≤
        4 * ((230400 * (763 : ℝ) ^ 12) * ∑ h ∈ coreFinset, (f (π h⁻¹ * q⁻¹) - f q⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_right hvol_le (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    dsimp [vq, π] at hle hmul ⊢
    linarith
  have hword_le (h : SL(2, ℤ)) (hh : h ∈ coreFinset) :
      (∑ q, (f (π h⁻¹ * q) - f q) ^ 2) ≤
        (300000 : ℝ) ^ 2 * (8 * dirichletEnergy (sl2StandardGen.image π) f) := by
    rw [coreFinset, sl2Box, Set.Finite.mem_toFinset] at hh
    obtain ⟨l, hlm, hlp, hllen⟩ := sl2_word_length_le_of_box (by norm_num : 1 ≤ 381) hh
    have hd := displacementSq_word_le N f l hlm
    rw [hlp] at hd
    have hlenR : (l.length : ℝ) ≤ 300000 := by exact_mod_cast (show l.length ≤ 300000 by omega)
    have hE_nn : 0 ≤ 8 * dirichletEnergy (sl2StandardGen.image π) f := by
      unfold dirichletEnergy
      exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    exact hd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlenR 2) hE_nn)
  calc (∑ q, ∫ p in D_core, eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p)
      ≤ 4 * (230400 * (763 : ℝ) ^ 12) * ∑ h ∈ coreFinset, ∑ q, (f (π h⁻¹ * q⁻¹) - f q⁻¹) ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun q _ => hq q
    _ = 4 * (230400 * (763 : ℝ) ^ 12) * ∑ h ∈ coreFinset, ∑ q, (f (π h⁻¹ * q) - f q) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun h _ => Equiv.sum_comp (Equiv.inv _) (fun x => (f (π h⁻¹ * x) - f x) ^ 2)
    _ ≤ 4 * (230400 * (763 : ℝ) ^ 12) * ∑ _h ∈ coreFinset,
          ((300000 : ℝ) ^ 2 * (8 * dirichletEnergy (sl2StandardGen.image π) f)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hword_le) (by positivity)
    _ = 32 * (230400 * (763 : ℝ) ^ 12) * ((coreFinset.card : ℝ) * (300000 : ℝ) ^ 2) *
          dirichletEnergy (sl2StandardGen.image π) f := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 32 * (230400 * (763 : ℝ) ^ 12) * ((763 : ℝ) ^ 4 * (300000 : ℝ) ^ 2) *
          dirichletEnergy (sl2StandardGen.image π) f := by
        have hE_nn : 0 ≤ dirichletEnergy (sl2StandardGen.image π) f := by
          unfold dirichletEnergy
          exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have h1 : (coreFinset.card : ℝ) * (300000 : ℝ) ^ 2 ≤ (763 : ℝ) ^ 4 * (300000 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hE_nn

private lemma brooks_cusp_energy_explicit :
    ∀ (N : ℕ) [NeZero N] (f : (sl2CongruenceReduction N).range → ℝ)
      (_heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q)
      (L : ℝ), 1 ≤ L →
      (∑ q : (sl2CongruenceReduction N).range,
        ∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L),
          eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p) ≤
        L * 32768 * dirichletEnergy (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) f +
        (576 / L) * ∑ q, f q ^ 2 := by
  intro N _ f heven L hL
  have hL0 : 0 < L := by linarith
  set π := (sl2CongruenceReduction N).rangeRestrict
  set S_N := sl2StandardGen.image π
  let D_cusp : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L)
  have hvol : volume D_cusp = ENNReal.ofReal L := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hq : ∀ q, ∫ p in D_cusp, eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p ≤
      L * (2 * (32 : ℝ) ^ 2 * ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 +
        (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2)) +
      (3 * (8 : ℝ) ^ 2 / L) *
        (f (π ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 + f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2) := fun q => by
    let vq : ℝ × ℝ → ℝ := fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)
    have hint_vq : IntegrableOn (eucGradSq vq) D_cusp :=
      (((continuousOn_eucGradSq ((contDiffOn_brooksTest f hL0).comp (contDiffOn_mobiusAct _)
        fun w hw => mobiusAct_mem_uhp _ hw)).mono (fun p (hp : p ∈ Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc 4 (4 + L)) =>
          by show 0 < p.2; linarith [hp.2.1])).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hle := setIntegral_mono_on hint_vq
      (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp =>
        cusp_pointwise_grad N f heven hL0 abs_deriv_eta0_le abs_deriv_smoothTransition_le q hp
    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_ofReal hL0.le] at hle
    refine hle.trans_eq ?_; dsimp [π]; field_simp [hL0.ne']
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hq q
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hT := displacementSq_word_le N f [ModularGroup.T] (by simp [sl2StandardGen])
  have hTi := displacementSq_word_le N f [ModularGroup.T⁻¹] (by simp [sl2StandardGen])
  have hreT : (∑ q, (f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2) ≤ 8 * dirichletEnergy S_N f := by
    have hinv : (∑ q, (f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2) =
        ∑ q, (f (π ModularGroup.T * q) - f q) ^ 2 :=
      Equiv.sum_comp (Equiv.inv _) (fun x => (f (π ModularGroup.T * x) - f x) ^ 2)
    rw [hinv]; simpa [π, S_N] using hT
  have hreTi : (∑ q, (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2) ≤ 8 * dirichletEnergy S_N f := by
    have hinv : (∑ q, (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2) =
        ∑ q, (f (π ModularGroup.T⁻¹ * q) - f q) ^ 2 :=
      Equiv.sum_comp (Equiv.inv _) (fun x => (f (π ModularGroup.T⁻¹ * x) - f x) ^ 2)
    rw [hinv]; simpa [π, S_N] using hTi
  have hp1 : 2 * (32 : ℝ) ^ 2 * (∑ q, ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 +
      (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2)) ≤ 32768 * dirichletEnergy S_N f := by
    rw [Finset.sum_add_distrib]; linarith
  have hp2 : (∑ q, (f (π ModularGroup.T * q⁻¹) ^ 2 + f q⁻¹ ^ 2 + f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2)) =
      3 * ∑ q, f q ^ 2 := by
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ q, f (π ModularGroup.T * q⁻¹) ^ 2) = ∑ q, f q ^ 2 :=
      Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulLeft (π ModularGroup.T))) (fun x => f x ^ 2)
    have h2 : (∑ q, f q⁻¹ ^ 2) = ∑ q, f q ^ 2 := Equiv.sum_comp (Equiv.inv _) (fun x => f x ^ 2)
    have h3 : (∑ q, f (π ModularGroup.T⁻¹ * q⁻¹) ^ 2) = ∑ q, f q ^ 2 :=
      Equiv.sum_comp ((Equiv.inv _).trans (Equiv.mulLeft (π ModularGroup.T⁻¹))) (fun x => f x ^ 2)
    linarith
  have hterm1 : L * (2 * (32 : ℝ) ^ 2 * ∑ q, ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 +
      (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2)) ≤ L * 32768 * dirichletEnergy S_N f := by
    calc L * (2 * (32 : ℝ) ^ 2 * ∑ q, ((f (π ModularGroup.T * q⁻¹) - f q⁻¹) ^ 2 +
          (f (π ModularGroup.T⁻¹ * q⁻¹) - f q⁻¹) ^ 2))
        ≤ L * (32768 * dirichletEnergy S_N f) := mul_le_mul_of_nonneg_left hp1 hL0.le
      _ = L * 32768 * dirichletEnergy S_N f := by ring
  rw [hp2] at hsum
  have hterm2 : 3 * (8 : ℝ) ^ 2 / L * (3 * ∑ q, f q ^ 2) = (576 / L) * ∑ q, f q ^ 2 := by ring
  dsimp [D_cusp] at hsum
  linarith [hsum, hterm1, hterm2]

private lemma brooks_gap_at_scale
    (c_sel : ℝ) (hc : 0 < c_sel)
    (hspec : ∀ (N : ℕ) [NeZero N], 4 ∣ N → HasCongruenceSpectralGap N c_sel)
    (L : ℝ) (hL1 : 1 ≤ L) (hC2L : 288 / L ≤ c_sel * (5 / 288) / 2) :
    ∀ (N : ℕ) [NeZero N], 4 ∣ N →
      HasDirichletGap (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict)
        (min (1 / 8) (c_sel * (5 / 288) / (2 * (16 * 230400 * (763 : ℝ)^16 * 300000^2 + L * 16384 + 1)))) := by
  let C_core : ℝ := 16 * 230400 * (763 : ℝ) ^ 16 * (300000 : ℝ) ^ 2
  let C_1 : ℝ := 16384
  let C_2 : ℝ := 288
  let cB : ℝ := c_sel * (5 / 288)
  have hL0 : 0 < L := by linarith
  let denom : ℝ := C_core + L * C_1 + 1
  have hdenom : 0 < denom := by positivity
  let δ_even := cB / (2 * denom)
  change C_2 / L ≤ cB / 2 at hC2L
  have hE : ∀ (N : ℕ) [NeZero N] (f : (sl2CongruenceReduction N).range → ℝ)
      (_heven : ∀ q, f ((sl2CongruenceReduction N).rangeRestrict negId * q) = f q),
      congruenceIntegral N (hypGradSq (brooksTest N f L)) ≤
        (C_core + L * C_1) * dirichletEnergy (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) f +
        (C_2 / L) * ∑ q, f q ^ 2 := fun N _ f heven => by
    unfold congruenceIntegral hypIntegralD0
    have hsplit : ∀ q : (sl2CongruenceReduction N).range,
        ∫ p in modularD0, hypGradSq (brooksTest N f L) (mobiusAct (congruenceLift N q) p) / p.2 ^ 2 =
          (∫ p in modularD0 ∩ {p | p.2 < 4},
              eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p) +
            (∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo 4 (4 + L),
              eucGradSq (fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)) p) := fun q => by
      let vq : ℝ × ℝ → ℝ := fun w => brooksTest N f L (mobiusAct (congruenceLift N q) w)
      have hcd := contDiffOn_brooksTest f hL0
      rw [setIntegral_congr_fun (g := eucGradSq vq) isOpen_modularD0.measurableSet fun p hp => by
        have hd := (hcd.contDiffAt (isOpen_uhp.mem_nhds
          (mobiusAct_mem_uhp (congruenceLift N q) hp.2.2.2))).differentiableAt (by simp)
        dsimp [vq]; rw [hypGradSq_comp_mobius _ _ hp.2.2.2 hd]; unfold hypGradSq eucGradSq
        field_simp [hp.2.2.2.ne']]
      have hfar : ∀ p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (4 + L), eucGradSq vq p = 0 := fun p hp => by
        have hloc : vq =ᶠ[𝓝 p] 0 := by
          filter_upwards [(isOpen_Ioo.prod isOpen_Ioi).mem_nhds hp] with w hw
          exact brooksTest_vanish_cusp N f hL0 _ hw.2.le
        simp [eucGradSq, hloc.fderiv_eq]
      have hint : IntegrableOn (eucGradSq vq) modularD0 := by
        have hcont : ContinuousOn (fun p => p.2 ^ 2 * eucGradSq vq p) upperHalfPlaneSet :=
          (continuous_snd.pow 2).continuousOn.mul
            (continuousOn_eucGradSq (hcd.comp (contDiffOn_mobiusAct (congruenceLift N q))
              fun w hw => mobiusAct_mem_uhp (congruenceLift N q) hw))
        refine (integrableOn_modularD0_of_continuousOn_vanish _ (4 + L) hcont fun p hp hgt => by
          rw [hfar p ⟨⟨hp.1, hp.2.1⟩, hgt⟩, mul_zero]).congr_fun (fun p hp => ?_) isOpen_modularD0.measurableSet
        field_simp [hp.2.2.2.ne']
      exact integral_modularD0_split (eucGradSq vq) hL0 hint hfar
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 := brooks_core_energy_explicit N f L hL1
    have h2 := brooks_cusp_energy_explicit N f heven L hL1
    have hCcore_eq : 32 * (230400 * (763 : ℝ) ^ 12) * ((763 : ℝ) ^ 4 * (300000 : ℝ) ^ 2) = 2 * C_core := by
      dsimp [C_core]; ring
    rw [hCcore_eq] at h1
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    refine (add_le_add h1 h2).trans_eq ?_
    dsimp [C_1, C_2]
    ring
  intro N _ h4 f hf
  set π := (sl2CongruenceReduction N).rangeRestrict
  set S_N := sl2StandardGen.image π
  set z := π negId
  have hz2 : z * z = 1 := by rw [← map_mul, negId_mul_self, map_one]
  have hz_comm : ∀ q, z * q = q * z := fun q => by
    obtain ⟨g, rfl⟩ := (sl2CongruenceReduction N).rangeRestrict_surjective q
    rw [← map_mul, ← map_mul, negId_comm]
  let fe : (sl2CongruenceReduction N).range → ℝ := fun q => (f q + f (z * q)) / 2
  let fo : (sl2CongruenceReduction N).range → ℝ := fun q => (f q - f (z * q)) / 2
  obtain ⟨hfe, hfo, hnorm, henergy⟩ := dirichletEnergy_even_odd_split S_N z hz2 hz_comm f
  have hfe_mean : (∑ q, fe q) = 0 := by
    dsimp [fe]; simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    erw [Equiv.sum_comp (Equiv.mulLeft z) f, hf]; ring
  have hv_gap := hspec N h4 (brooksTest N fe L) (contDiffOn_brooksTest fe hL0)
    (fun _ hγ _ hp => brooksTest_gamma_inv N fe L hγ hp)
    ⟨4 + L, by linarith, fun g _ hp => brooksTest_vanish_cusp N fe hL0 g hp⟩
    (brooksTest_mean_zero N fe hfe_mean hL0)
  have hsum_nn : 0 ≤ ∑ q, fe q ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_nn : 0 ≤ dirichletEnergy S_N fe := div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have heven_gap : δ_even * (∑ q, fe q ^ 2) ≤ dirichletEnergy S_N fe := by
    have h1 : cB * (∑ q, fe q ^ 2) ≤ (C_core + L * C_1) * dirichletEnergy S_N fe + (C_2 / L) * ∑ q, fe q ^ 2 := by
      have hc_l2 : cB * (∑ q, fe q ^ 2) ≤ c_sel * congruenceIntegral N (fun p => brooksTest N fe L p ^ 2) := by
        dsimp [cB]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (brooksTest_l2_lower N fe hfe hL0) hc.le
      exact hc_l2.trans (hv_gap.trans (hE N fe hfe))
    have hmul := mul_le_mul_of_nonneg_right hC2L hsum_nn
    dsimp [δ_even, denom] at *
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  change min (1 / 8) δ_even * _ ≤ _
  rw [hnorm, henergy, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hsum_nn).trans heven_gap)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (dirichletEnergy_odd_gap N fo hfo))

/-- **Brooks test-function lift (`SL(2, ℤ)` principal congruence quotients):**
A uniform variational Selberg spectral gap `λ₁(Γ(N) \ ℍ) ≥ c_sel > 0` for `4 ∣ N`
yields a uniform discrete Dirichlet gap on `(sl2CongruenceReduction N).range`
with respect to the standard generating set `sl2StandardGen`. -/
theorem sl2_congruence_dirichlet_gap_of_spectral_gap
    (c_sel : ℝ) (hc : 0 < c_sel)
    (hspec : ∀ (N : ℕ) [NeZero N], 4 ∣ N → HasCongruenceSpectralGap N c_sel) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (N : ℕ) [NeZero N], 4 ∣ N →
      HasDirichletGap (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict) δ₀ := by
  let cB : ℝ := c_sel * (5 / 288)
  have hcB : 0 < cB := by positivity
  let L : ℝ := max 1 (2 * 288 / cB)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := by linarith
  have hC2L : 288 / L ≤ cB / 2 := by
    have hL2 : 2 * 288 / cB ≤ L := le_max_right _ _
    simp only [div_le_iff₀ hL0, div_le_iff₀ hcB] at hL2 ⊢
    linarith
  have h := brooks_gap_at_scale c_sel hc hspec L hL1 hC2L
  refine ⟨_, ?_, h⟩
  exact lt_min (by norm_num) (by positivity)

/-- Full reduction from a uniform variational Selberg spectral gap on `Γ(N) \ ℍ` (`4 ∣ N`)
to `selberg_brooks_congruence_gap` for any finite-index subgroup `H ≥ ker(red_4)` and
symmetric generating set `S ⊆ H`. -/
theorem selberg_brooks_congruence_gap_of_spectral_gap
    (c_sel : ℝ) (hc : 0 < c_sel)
    (hspec : ∀ (N : ℕ) [NeZero N], 4 ∣ N → HasCongruenceSpectralGap N c_sel)
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hH : (sl2CongruenceReduction 4).ker ≤ H)
    (S : Finset H) (hS : S.Nonempty) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set H) = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (sl2CongruenceGenerators H S q) δ :=
  selberg_brooks_congruence_gap_of_sl2_gap
    (sl2_congruence_dirichlet_gap_of_spectral_gap c_sel hc hspec) H hH S hS hsymm hgen

/-- Explicit positive rational Dirichlet gap for `SL(2, ℤ)` principal congruence quotients
derived from Selberg's `3/16` spectral gap via Brooks's smooth lift. -/
def sl2BrooksExplicitGap : ℚ :=
  (5 / 3072) / (16 * 230400 * 763 ^ 16 * 300000 ^ 2 + (884736 / 5) * 16384 + 1)

theorem sl2BrooksExplicitGap_pos : (0 : ℚ) < sl2BrooksExplicitGap := by
  unfold sl2BrooksExplicitGap; norm_num

/-- Explicit Brooks test-function lift for `c_sel = 3 / 16`. -/
theorem sl2_congruence_dirichlet_gap_explicit
    (hspec : ∀ (N : ℕ) [NeZero N], 4 ∣ N → HasCongruenceSpectralGap N (3 / 16)) :
    ∀ (N : ℕ) [NeZero N], 4 ∣ N →
      HasDirichletGap (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict)
        (sl2BrooksExplicitGap : ℝ) := by
  let C_core : ℝ := 16 * 230400 * (763 : ℝ) ^ 16 * (300000 : ℝ) ^ 2
  let C_1 : ℝ := 16384
  let C_2 : ℝ := 288
  let cB : ℝ := (3 / 16 : ℝ) * (5 / 288)
  let L : ℝ := 884736 / 5
  have hL1 : (1 : ℝ) ≤ L := by dsimp [L]; norm_num
  have hC2L : C_2 / L ≤ cB / 2 := by dsimp [C_2, L, cB]; norm_num
  let denom : ℝ := C_core + L * C_1 + 1
  have hgap_eq : (sl2BrooksExplicitGap : ℝ) = cB / (2 * denom) := by
    unfold sl2BrooksExplicitGap; dsimp [cB, denom, C_core, L, C_1]; push_cast; ring
  have hgap_le_eighth : (sl2BrooksExplicitGap : ℝ) ≤ 1 / 8 := by
    rw [hgap_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp [cB, denom, C_core, L, C_1]; norm_num
  have h := brooks_gap_at_scale (3 / 16) (by norm_num) hspec L hL1 hC2L
  change ∀ (N : ℕ) [NeZero N], 4 ∣ N →
    HasDirichletGap (sl2StandardGen.image (sl2CongruenceReduction N).rangeRestrict)
      (min (1 / 8) (cB / (2 * denom))) at h
  rw [← hgap_eq, min_eq_right hgap_le_eighth] at h
  exact h

end

end Kontorovich.ApollonianLocalGlobal
