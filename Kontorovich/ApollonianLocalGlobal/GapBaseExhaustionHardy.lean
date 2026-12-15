module

public import Kontorovich.ApollonianLocalGlobal.EffectiveSmooth
public import Kontorovich.ApollonianLocalGlobal.GapGroundIntegral
public import Kontorovich.ApollonianLocalGlobal.GapTubeProper
public import Kontorovich.ApollonianLocalGlobal.H3Domain
public import Kontorovich.ApollonianLocalGlobal.H3Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Analytic PDE and Hardy foundations for the explicit Apollonian base-gap
and cover-concentration proof:
1. Conformal invariance of the hyperbolic gradient and unfolding on fundamental domains.
2. Pointwise and integrated IMS localization identities on `bkH3`.
3. Smooth `bkAppendixH3Subgroup 1`-invariant exhaustion cutoffs `bkH3Exhaustion R`
   with `O(1/R²)` hyperbolic energy density and compact quotient support.
4. Extension of `bkH3_ground_energy_compact` to all finite-energy quotient test functions
   on any measurable fundamental domain via exhaustion + Fatou's lemma.
5. Exact constant-one Hardy inequalities on rank-1 cusps and hyperbolic funnels. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff ENNReal Matrix Topology

/-! ### Section 1: Hyperbolic gradient and conformal invariance -/

/-- The intrinsic hyperbolic gradient squared norm `y² |∇f|²`. -/
@[expose] def bkH3GradSq (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  z.2 ^ 2 * ∑ j, bkH3Partial j f z ^ 2

theorem bkH3GradSq_nonneg (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) :
    0 ≤ bkH3GradSq f z :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem bkH3EnergyDensity_eq_gradSq (f : BKH3Coordinates → ℝ) {z : BKH3Coordinates}
    (hz : z ∈ bkH3) :
    bkH3EnergyDensity f z = bkH3GradSq f z / z.2 ^ 3 := by
  have hy : z.2 ≠ 0 := ne_of_gt hz
  unfold bkH3EnergyDensity bkH3GradSq
  field_simp

theorem bkH3EnergyDensity_nonneg (f : BKH3Coordinates → ℝ) {z : BKH3Coordinates}
    (hz : z ∈ bkH3) :
    0 ≤ bkH3EnergyDensity f z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hz)

theorem bkH3Act_contDiffOn (g : BKH3Spin) : ContDiffOn ℝ ∞ (bkH3Act g) bkH3 := by
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : BKH3Coordinates → ℂ) bkH3 := contDiffOn_fst
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : BKH3Coordinates → ℝ) bkH3 := contDiffOn_snd
  have hbb : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates => g 1 0 * w.1 + g 1 1) bkH3 :=
    (contDiffOn_const.mul hfst).add contDiffOn_const
  have hnorm : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates => ‖g 1 0 * w.1 + g 1 1‖ ^ 2) bkH3 := by
    have : (fun w : BKH3Coordinates => ‖g 1 0 * w.1 + g 1 1‖ ^ 2) =
        fun w => (g 1 0 * w.1 + g 1 1).re ^ 2 + (g 1 0 * w.1 + g 1 1).im ^ 2 := by
      funext w
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn hbb).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn hbb).pow 2)
  have hden : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates =>
      ‖g 1 0 * w.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * w.2 ^ 2) bkH3 :=
    hnorm.add (contDiffOn_const.mul (hsnd.pow 2))
  have hdenNe : ∀ w ∈ bkH3, ‖g 1 0 * w.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * w.2 ^ 2 ≠ 0 :=
    fun w hw => (bkH3_denom_pos g hw).ne'
  have hdenInvC : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates =>
      (((‖g 1 0 * w.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * w.2 ^ 2)⁻¹ : ℝ) : ℂ)) bkH3 :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hden.inv hdenNe)
  have hconj : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates => star (g 1 0 * w.1 + g 1 1)) bkH3 :=
    Complex.conjCLE.contDiff.comp_contDiffOn hbb
  have hnum : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates =>
      (g 0 0 * w.1 + g 0 1) * star (g 1 0 * w.1 + g 1 1) +
        g 0 0 * star (g 1 0) * (w.2 : ℂ) ^ 2) bkH3 :=
    (((contDiffOn_const.mul hfst).add contDiffOn_const).mul hconj).add
      (contDiffOn_const.mul ((Complex.ofRealCLM.contDiff.comp_contDiffOn hsnd).pow 2))
  have hfst_act : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates => (bkH3Act g w).1) bkH3 := by
    refine (hnum.mul hdenInvC).congr fun w _ => ?_
    simp [bkH3Act, div_eq_mul_inv]
  exact hfst_act.prodMk (hsnd.div hden hdenNe)

private def IsH3Conformal (L : BKH3Coordinates →L[ℝ] BKH3Coordinates) (c : ℝ) : Prop :=
  ∀ φ : BKH3Coordinates →L[ℝ] ℝ,
    ∑ j, (φ (L (bkH3Basis j))) ^ 2 = c ^ 2 * ∑ j, (φ (bkH3Basis j)) ^ 2

private theorem isH3Conformal_comp {L₁ L₂ : BKH3Coordinates →L[ℝ] BKH3Coordinates}
    {c₁ c₂ : ℝ} (h₁ : IsH3Conformal L₁ c₁) (h₂ : IsH3Conformal L₂ c₂) :
    IsH3Conformal (L₁.comp L₂) (c₁ * c₂) := by
  intro φ
  calc
    ∑ j, (φ ((L₁.comp L₂) (bkH3Basis j))) ^ 2
        = ∑ j, ((φ.comp L₁) (L₂ (bkH3Basis j))) ^ 2 := rfl
    _ = c₂ ^ 2 * ∑ j, (φ (L₁ (bkH3Basis j))) ^ 2 := h₂ (φ.comp L₁)
    _ = c₂ ^ 2 * (c₁ ^ 2 * ∑ j, (φ (bkH3Basis j)) ^ 2) := by rw [h₁ φ]
    _ = (c₁ * c₂) ^ 2 * ∑ j, (φ (bkH3Basis j)) ^ 2 := by ring

private theorem clm_apply_coords (φ : BKH3Coordinates →L[ℝ] ℝ) (v : BKH3Coordinates) :
    φ v = v.1.re * φ (bkH3Basis 0) + v.1.im * φ (bkH3Basis 1) + v.2 * φ (bkH3Basis 2) := by
  have hv : v = v.1.re • bkH3Basis 0 + v.1.im • bkH3Basis 1 + v.2 • bkH3Basis 2 := by
    apply Prod.ext
    · apply Complex.ext <;> simp [bkH3Basis]
    · simp [bkH3Basis]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private def confUpper (a b : ℂ) (ha : a ≠ 0) : BKH3Spin :=
  Matrix.SpecialLinearGroup.mk !![a, b; 0, a⁻¹] (by simp [Matrix.det_fin_two, ha])

private def confInv : BKH3Spin :=
  Matrix.SpecialLinearGroup.mk !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])

private theorem confUpper_apply (a b : ℂ) (ha : a ≠ 0) (z : BKH3Coordinates) :
    bkH3Act (confUpper a b ha) z = (a ^ 2 * z.1 + a * b, ‖a‖ ^ 2 * z.2) := by
  have hs : star (a⁻¹ : ℂ) ≠ 0 := by simpa using inv_ne_zero ha
  have hnorm : ((‖(a⁻¹ : ℂ)‖ ^ 2 : ℝ) : ℂ) = a⁻¹ * star a⁻¹ := by
    rw [Complex.ofReal_pow]; exact (Complex.mul_conj' _).symm
  apply Prod.ext
  · change ((a * z.1 + b) * star (0 * z.1 + a⁻¹) + a * star 0 * (z.2 : ℂ) ^ 2) /
      ((‖0 * z.1 + a⁻¹‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 * z.2 ^ 2 : ℝ) : ℂ) = a ^ 2 * z.1 + a * b
    simp only [zero_mul, zero_add, star_zero, mul_zero, add_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0)]
    rw [hnorm, mul_comm (a⁻¹) (star a⁻¹), ← div_div, mul_div_cancel_right₀ _ hs, div_inv_eq_mul]
    ring
  · change z.2 / (‖0 * z.1 + a⁻¹‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 * z.2 ^ 2) = ‖a‖ ^ 2 * z.2
    simp [norm_inv, div_eq_mul_inv, mul_comm, inv_pow]

private theorem confUpper_conformal (a b : ℂ) (ha : a ≠ 0) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    IsH3Conformal (fderiv ℝ (bkH3Act (confUpper a b ha)) z)
      ((bkH3Act (confUpper a b ha) z).2 / z.2) := by
  let A := (ContinuousLinearMap.mul ℝ ℂ (a ^ 2)).prodMap (ContinuousLinearMap.mul ℝ ℝ (‖a‖ ^ 2))
  have hf : bkH3Act (confUpper a b ha) = fun w => A w + (a * b, 0) := by
    funext w; rw [confUpper_apply]; exact Prod.ext rfl (add_zero _).symm
  have hD : fderiv ℝ (bkH3Act (confUpper a b ha)) z = A := by
    rw [hf]; exact (A.hasFDerivAt.add_const _).fderiv
  rw [hD, confUpper_apply, mul_div_cancel_right₀ _ (ne_of_gt hz)]
  intro φ
  have hsq : (a ^ 2).re ^ 2 + (a ^ 2).im ^ 2 = (‖a‖ ^ 2) ^ 2 := by
    have h1 : (a ^ 2).re ^ 2 + (a ^ 2).im ^ 2 = ‖a ^ 2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, norm_pow]
  have hA0 : A (bkH3Basis 0) = (a ^ 2, 0) := by
    change (a ^ 2 * (1 : ℂ), ‖a‖ ^ 2 * (0 : ℝ)) = _; simp
  have hA1 : A (bkH3Basis 1) = (a ^ 2 * Complex.I, 0) := by
    change (a ^ 2 * Complex.I, ‖a‖ ^ 2 * (0 : ℝ)) = _; simp
  have hA2 : A (bkH3Basis 2) = (0, ‖a‖ ^ 2) := by
    change (a ^ 2 * (0 : ℂ), ‖a‖ ^ 2 * (1 : ℝ)) = _; simp
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [clm_apply_coords φ (A (bkH3Basis 0)), clm_apply_coords φ (A (bkH3Basis 1)),
    clm_apply_coords φ (A (bkH3Basis 2)), hA0, hA1, hA2]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.zero_re, Complex.zero_im,
    zero_mul, add_zero, zero_add]
  linear_combination (φ (bkH3Basis 0) ^ 2 + φ (bkH3Basis 1) ^ 2) * hsq

private theorem confInv_conformal {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    IsH3Conformal (fderiv ℝ (bkH3Act confInv) z) ((bkH3Act confInv z).2 / z.2) := by
  let q : BKH3Coordinates → ℝ := fun w => w.1.re ^ 2 + w.1.im ^ 2 + w.2 ^ 2
  let flip : BKH3Coordinates →L[ℝ] BKH3Coordinates :=
    (-Complex.conjCLE.toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ ℝ)
  let B : BKH3Coordinates →L[ℝ] ℝ :=
    z.1.re • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      z.1.im • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      z.2 • ContinuousLinearMap.snd ℝ ℂ ℝ
  have hy : 0 < z.2 := hz
  have hqpos : 0 < q z := by dsimp [q]; positivity
  have hqne : q z ≠ 0 := hqpos.ne'
  have hinv_eq : bkH3Act confInv = fun w => flip ((q w)⁻¹ • w) := by
    funext w
    have hqw : q w = ‖w.1‖ ^ 2 + w.2 ^ 2 := by
      dsimp [q]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    change (((0 * w.1 + -1) * star (1 * w.1 + 0) + 0 * star 1 * (w.2 : ℂ) ^ 2) /
      ((‖1 * w.1 + 0‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 * w.2 ^ 2 : ℝ) : ℂ),
        w.2 / (‖1 * w.1 + 0‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 * w.2 ^ 2)) =
      (-(starRingEnd ℂ) ((q w)⁻¹ • w.1), (q w)⁻¹ * w.2)
    simp [hqw, Complex.real_smul, div_eq_mul_inv, mul_comm]
  have hqderiv : HasFDerivAt q ((2 : ℝ) • B) z := by
    let L := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
    let M := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
    let V := ContinuousLinearMap.snd ℝ ℂ ℝ
    have h := (((L.hasFDerivAt (x := z)).pow 2).add ((M.hasFDerivAt (x := z)).pow 2)).add
      ((V.hasFDerivAt (x := z)).pow 2)
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext; intro v
      simp [B, L, M, V, nsmul_eq_mul]; ring
  have hD : fderiv ℝ (bkH3Act confInv) z =
      flip.comp (((q z)⁻¹ • ContinuousLinearMap.id ℝ BKH3Coordinates) +
        ((-(q z ^ 2)⁻¹ • ((2 : ℝ) • B)).smulRight z)) := by
    have hi : HasFDerivAt (fun w => (q w)⁻¹) (-(q z ^ 2)⁻¹ • ((2 : ℝ) • B)) z :=
      (hasDerivAt_inv hqne).comp_hasFDerivAt z hqderiv
    have hd : HasFDerivAt (fun w : BKH3Coordinates => (q w)⁻¹ • w)
        ((q z)⁻¹ • ContinuousLinearMap.id ℝ BKH3Coordinates +
          ((-(q z ^ 2)⁻¹ • ((2 : ℝ) • B)).smulRight z)) z :=
      hi.smul (hasFDerivAt_id z)
    rw [hinv_eq]
    exact (flip.hasFDerivAt.comp z hd).fderiv
  have hsc : (bkH3Act confInv z).2 / z.2 = (q z)⁻¹ := by
    rw [hinv_eq]; simp [flip, mul_div_cancel_right₀ _ hy.ne']
  rw [hD, hsc]
  intro φ
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  set p0 := φ (bkH3Basis 0); set p1 := φ (bkH3Basis 1); set p2 := φ (bkH3Basis 2)
  set x := z.1.re; set y := z.1.im; set t := z.2
  have hflip (v : BKH3Coordinates) : φ (flip v) = -v.1.re * p0 + v.1.im * p1 + v.2 * p2 := by
    rw [clm_apply_coords φ (flip v)]; simp [flip, p0, p1, p2]
  have hB (v : BKH3Coordinates) : B v = x * v.1.re + y * v.1.im + t * v.2 := by
    simp [B, x, y, t]
  have he (j : Fin 3) :
      φ ((flip.comp (((q z)⁻¹ • ContinuousLinearMap.id ℝ BKH3Coordinates) +
        ((-(q z ^ 2)⁻¹ • ((2 : ℝ) • B)).smulRight z))) (bkH3Basis j)) =
      (q z)⁻¹ * (-(bkH3Basis j).1.re * p0 + (bkH3Basis j).1.im * p1 + (bkH3Basis j).2 * p2) -
        2 * (q z ^ 2)⁻¹ * (x * (bkH3Basis j).1.re + y * (bkH3Basis j).1.im + t * (bkH3Basis j).2) *
          (-x * p0 + y * p1 + t * p2) := by
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, hflip, hB, x, y, t]
    ring
  rw [he 0, he 1, he 2]
  simp only [bkH3Basis, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im]
  have hqdef : q z = x ^ 2 + y ^ 2 + t ^ 2 := rfl
  field_simp [hqne]
  rw [hqdef]
  ring

private theorem confMul {g k : BKH3Spin} {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hg : IsH3Conformal (fderiv ℝ (bkH3Act g) (bkH3Act k z))
      ((bkH3Act g (bkH3Act k z)).2 / (bkH3Act k z).2))
    (hk : IsH3Conformal (fderiv ℝ (bkH3Act k) z) ((bkH3Act k z).2 / z.2)) :
    IsH3Conformal (fderiv ℝ (bkH3Act (g * k)) z) ((bkH3Act (g * k) z).2 / z.2) := by
  have he : bkH3Act (g * k) =ᶠ[𝓝 z] bkH3Act g ∘ bkH3Act k := by
    filter_upwards [bkH3_isOpen.mem_nhds hz] with w hw
    exact bkH3Act_mul g k hw
  have hd := ((bkH3Act_differentiable g (bkH3Act_mem k hz)).hasFDerivAt.comp z
    (bkH3Act_differentiable k hz).hasFDerivAt).congr_of_eventuallyEq he
  rw [hd.fderiv, bkH3Act_mul g k hz]
  have hcomp := isH3Conformal_comp hg hk
  have hz' : (bkH3Act k z).2 ≠ 0 := (bkH3Act_mem k hz).ne'
  rwa [div_mul_div_cancel₀ hz'] at hcomp

private theorem bkH3Act_isH3Conformal (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    IsH3Conformal (fderiv ℝ (bkH3Act g) z) ((bkH3Act g z).2 / z.2) := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
  by_cases hc : g 1 0 = 0
  · have hd : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
    have ha : g 0 0 ≠ 0 := fun h => by simp [h] at hd
    have hdi : g 1 1 = (g 0 0)⁻¹ := mul_left_cancel₀ ha (by rw [hd, mul_inv_cancel₀ ha])
    have he : g = confUpper (g 0 0) (g 0 1) ha := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hc | exact hdi
    rw [he]; exact confUpper_conformal _ _ _ hz
  · let U := confUpper (g 1 0)⁻¹ (g 0 0) (inv_ne_zero hc)
    let V := confUpper 1 (g 1 1 / g 1 0) one_ne_zero
    have hb : g 0 1 = g 0 0 * (g 1 1 / g 1 0) + -(g 1 0)⁻¹ := by
      field_simp [hc]; linear_combination -hdet
    have he : g = (U * confInv) * V := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      change g i j = (((U : Matrix (Fin 2) (Fin 2) ℂ) * (confInv : Matrix (Fin 2) (Fin 2) ℂ)) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)) i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, confUpper, confInv, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hb
      · field_simp [hc]
    rw [he]
    exact confMul hz
      (confMul (bkH3Act_mem V hz)
        (confUpper_conformal _ _ _ (bkH3Act_mem confInv (bkH3Act_mem V hz)))
        (confInv_conformal (bkH3Act_mem V hz)))
      (confUpper_conformal _ _ _ hz)

/-- The intrinsic hyperbolic gradient squared norm is invariant under `SL₂(ℂ)`. -/
theorem bkH3GradSq_comp_act (g : BKH3Spin) {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hz : z ∈ bkH3) (hf : DifferentiableAt ℝ f (bkH3Act g z)) :
    bkH3GradSq (fun w => f (bkH3Act g w)) z = bkH3GradSq f (bkH3Act g z) := by
  have hd : fderiv ℝ (fun w => f (bkH3Act g w)) z =
      (fderiv ℝ f (bkH3Act g z)).comp (fderiv ℝ (bkH3Act g) z) :=
    (hf.hasFDerivAt.comp z (bkH3Act_differentiable g hz).hasFDerivAt).fderiv
  unfold bkH3GradSq bkH3Partial
  rw [hd]
  have hc := bkH3Act_isH3Conformal g hz (fderiv ℝ f (bkH3Act g z))
  simp only [ContinuousLinearMap.comp_apply]
  rw [hc]
  have hy : z.2 ≠ 0 := ne_of_gt hz
  field_simp

/-- The hyperbolic energy density transforms by the Euclidean Jacobian under `SL₂(ℂ)`. -/
theorem bkH3EnergyDensity_comp_act (g : BKH3Spin) {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hz : z ∈ bkH3) (hf : DifferentiableAt ℝ f (bkH3Act g z)) :
    bkH3EnergyDensity (fun w => f (bkH3Act g w)) z =
      ((bkH3Act g z).2 / z.2) ^ 3 * bkH3EnergyDensity f (bkH3Act g z) := by
  rw [bkH3EnergyDensity_eq_gradSq _ hz, bkH3EnergyDensity_eq_gradSq _ (bkH3Act_mem g hz),
    bkH3GradSq_comp_act g hz hf]
  have hy : z.2 ≠ 0 := ne_of_gt hz
  have hy' : (bkH3Act g z).2 ≠ 0 := (bkH3Act_mem g hz).ne'
  field_simp

/-! ### Section 2: Unfolding formula on fundamental domains -/

private theorem bkH3Act_neg_one {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Act (-1 : BKH3Spin) z = z := by
  apply h3Chart_inj (bkH3Act_mem (-1) hz) hz
  rw [h3Chart_action (-1) hz]
  simp [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one]

private theorem bkH3Act_fixed_measure_zero {g : BKH3Spin} (hg1 : g ≠ 1) (hg2 : g ≠ -1) :
    volume {z : BKH3Coordinates | z ∈ bkH3 ∧ bkH3Act g z = z} = 0 := by
  rw [Measure.volume_eq_prod]
  let S : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ bkH3Act g z = z}
  by_cases hc : g 1 0 = 0
  · have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
    have hd : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
    have ha : g 0 0 ≠ 0 := fun h => by simp [h] at hd
    have hdi : g 1 1 = (g 0 0)⁻¹ := mul_left_cancel₀ ha (by rw [hd, mul_inv_cancel₀ ha])
    have hgU : g = confUpper (g 0 0) (g 0 1) ha := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hc | exact hdi
    by_cases ha2 : g 0 0 ^ 2 = 1
    · have hb : g 0 1 ≠ 0 := by
        intro hb0
        rcases sq_eq_one_iff.mp ha2 with h1 | h1
        · apply hg1; apply Matrix.SpecialLinearGroup.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [h1, hb0, hc, hdi]
        · apply hg2; apply Matrix.SpecialLinearGroup.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [h1, hb0, hc, hdi]
      have hempty : S = ∅ := by
        ext z; simp only [S, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ hfix
        rw [hgU, confUpper_apply] at hfix
        have h1 : g 0 0 ^ 2 * z.1 + g 0 0 * g 0 1 = z.1 := congrArg Prod.fst hfix
        rw [ha2, one_mul] at h1
        have h2 : g 0 0 * g 0 1 = 0 := by linear_combination h1
        exact (mul_ne_zero ha hb) h2
      change (volume.prod volume) S = 0
      rw [hempty, measure_empty]
    · let w₀ : ℂ := -(g 0 0 * g 0 1) / (g 0 0 ^ 2 - 1)
      have hsub : S ⊆ ({w₀} : Set ℂ) ×ˢ (univ : Set ℝ) := by
        intro z hz
        refine ⟨?_, trivial⟩
        have hfix := hz.2
        rw [hgU, confUpper_apply] at hfix
        have h1 : g 0 0 ^ 2 * z.1 + g 0 0 * g 0 1 = z.1 := congrArg Prod.fst hfix
        change z.1 = w₀
        have hne : g 0 0 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha2
        dsimp [w₀]
        rw [eq_div_iff hne]
        linear_combination h1
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod, measure_singleton, zero_mul]
  · have hsub : S ⊆ {z : BKH3Coordinates |
        ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2 = 1 ∧ 0 < z.2} := by
      intro z hz
      refine ⟨?_, hz.1⟩
      have h2 : z.2 / (‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2) = z.2 :=
        congrArg Prod.snd hz.2
      have hdpos := bkH3_denom_pos g hz.1
      have hmul := (div_eq_iff hdpos.ne').mp h2
      have hy : 0 < z.2 := hz.1
      nlinarith
    refine measure_mono_null hsub ?_
    have hm : MeasurableSet {z : BKH3Coordinates |
        ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2 = 1 ∧ 0 < z.2} := by
      have h1 : Measurable (fun z : BKH3Coordinates =>
          ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2) := by fun_prop
      exact (measurableSet_eq_fun h1 measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd)
    rw [Measure.prod_apply hm]
    trans (∫⁻ _ : ℂ, (0 : ℝ≥0∞) ∂volume)
    · refine lintegral_congr fun w => ?_
      have hsubw : Prod.mk w ⁻¹' {z : BKH3Coordinates |
          ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2 = 1 ∧ 0 < z.2} ⊆
          {Real.sqrt ((1 - ‖g 1 0 * w + g 1 1‖ ^ 2) / ‖g 1 0‖ ^ 2)} := by
        intro y hy
        simp only [mem_preimage, Set.mem_ofPred_eq] at hy
        have hcpos : 0 < ‖g 1 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
        have hysq : y ^ 2 = (1 - ‖g 1 0 * w + g 1 1‖ ^ 2) / ‖g 1 0‖ ^ 2 := by
          rw [eq_div_iff hcpos.ne']; linarith [hy.1]
        rw [mem_singleton_iff, ← hysq, Real.sqrt_sq hy.2.le]
      exact measure_mono_null hsubw (by simp)
    · simp

/-- Stabilizer multiplicity of a generic point in `bkH3` under `Γ`: `2` if `-1 ∈ Γ`, else `1`. -/
@[expose] def bkH3StabMult (Γ : Subgroup BKH3Spin) : ℕ :=
  if (-1 : BKH3Spin) ∈ Γ then 2 else 1

theorem bkH3StabMult_pos (Γ : Subgroup BKH3Spin) : 0 < bkH3StabMult Γ := by
  unfold bkH3StabMult; split_ifs <;> norm_num

private theorem bkH3Act_image_lintegral (g : BKH3Spin) {S : Set BKH3Coordinates}
    (hs : MeasurableSet S) (hsub : S ⊆ bkH3) (H : BKH3Coordinates → ℝ≥0∞) :
    MeasurableSet (bkH3Act g '' S) ∧
      (∫⁻ w in bkH3Act g '' S, H w * ENNReal.ofReal (1 / w.2 ^ 3)) =
        ∫⁻ z in S, H (bkH3Act g z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hinj : InjOn (bkH3Act g) S := by
    intro x hx y hy he
    have e := congrArg (bkH3Act g⁻¹) he
    rwa [← bkH3Act_mul _ _ (hsub hx), ← bkH3Act_mul _ _ (hsub hy),
      inv_mul_cancel, bkH3Act_one (hsub hx), bkH3Act_one (hsub hy)] at e
  have hd : ∀ z ∈ S, HasFDerivWithinAt (bkH3Act g) (fderiv ℝ (bkH3Act g) z) S z :=
    fun z hz => (bkH3Act_differentiable g (hsub hz)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hs hd hinj, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hinj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  have h := hsub hz
  have ha : 0 < z.2 := h
  have hb : 0 < (bkH3Act g z).2 := bkH3Act_mem g h
  rw [bkH3Act_abs_det g h, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

/-- Unfolding formula for nonnegative measurable functions on any fundamental domain. -/
theorem bkH3_unfold_lintegral {Γ : Subgroup BKH3Spin} [Countable Γ]
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    {H : BKH3Coordinates → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ z in D, (∑' g : Γ, H (bkH3Act g.val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) =
      (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3, H w * ENNReal.ofReal (1 / w.2 ^ 3) := by
  have hm_g (g : Γ) : MeasurableSet (bkH3Act g.val '' D) :=
    (bkH3Act_image_lintegral g.val hD.1 hD.2.1 H).1
  have h1 : (∫⁻ z in D, (∑' g : Γ, H (bkH3Act g.val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) =
      ∑' g : Γ, ∫⁻ z in D, H (bkH3Act g.val z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
    have hmul : (fun z => (∑' g : Γ, H (bkH3Act g.val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) =
        fun z => ∑' g : Γ, H (bkH3Act g.val z) * ENNReal.ofReal (1 / z.2 ^ 3) := by
      funext z; rw [ENNReal.tsum_mul_right]
    rw [hmul, lintegral_tsum]
    intro g
    exact ((hH.comp (measurable_bkH3Act g.val)).mul
      (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3)))).aemeasurable
  have h2 : (∑' g : Γ, ∫⁻ z in D, H (bkH3Act g.val z) * ENNReal.ofReal (1 / z.2 ^ 3)) =
      ∫⁻ w in bkH3, (∑' g : Γ, (bkH3Act g.val '' D).indicator 1 w) *
        (H w * ENNReal.ofReal (1 / w.2 ^ 3)) := by
    have hterm (g : Γ) :
        (∫⁻ z in D, H (bkH3Act g.val z) * ENNReal.ofReal (1 / z.2 ^ 3)) =
          ∫⁻ w in bkH3, (bkH3Act g.val '' D).indicator 1 w *
            (H w * ENNReal.ofReal (1 / w.2 ^ 3)) := by
      rw [← (bkH3Act_image_lintegral g.val hD.1 hD.2.1 H).2]
      have hsub : bkH3Act g.val '' D ⊆ bkH3 := by
        rintro _ ⟨z, hz, rfl⟩; exact bkH3Act_mem g.val (hD.2.1 hz)
      rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator (hm_g g)]
      refine lintegral_congr fun w => ?_
      by_cases hw : w ∈ bkH3Act g.val '' D <;> simp [hw]
    simp_rw [hterm]
    rw [← lintegral_tsum]
    · refine lintegral_congr fun w => ?_; rw [ENNReal.tsum_mul_right]
    · intro g
      exact ((measurable_const.indicator (hm_g g)).mul
        (hH.mul (ENNReal.measurable_ofReal.comp
          (measurable_const.div (measurable_snd.pow_const 3))))).aemeasurable
  have hcount : ∀ᵐ w ∂volume.restrict bkH3,
      (∑' g : Γ, (bkH3Act g.val '' D).indicator (1 : BKH3Coordinates → ℝ≥0∞) w) =
        (bkH3StabMult Γ : ℝ≥0∞) := by
    have hfix : ∀ᵐ w ∂volume.restrict bkH3,
        ∀ s : Γ, s.val ≠ 1 → s.val ≠ -1 → bkH3Act s.val w ≠ w := by
      rw [ae_all_iff]; intro s
      by_cases h1 : s.val = 1
      · filter_upwards with w h; exact absurd h1 h
      by_cases h2 : s.val = -1
      · filter_upwards with w _ h; exact absurd h2 h
      have hzero := bkH3Act_fixed_measure_zero h1 h2
      have hae : ∀ᵐ w ∂volume.restrict bkH3, ¬(w ∈ bkH3 ∧ bkH3Act s.val w = w) := by
        rw [ae_iff]; simp only [not_not]
        exact measure_mono_null (fun w hw => hw) (le_antisymm (by
          calc (volume.restrict bkH3) {w | w ∈ bkH3 ∧ bkH3Act s.val w = w}
              ≤ volume {w | w ∈ bkH3 ∧ bkH3Act s.val w = w} := Measure.restrict_le_self _
            _ = 0 := hzero) (zero_le))
      filter_upwards [hae, ae_restrict_mem bkH3_isOpen.measurableSet] with w hw hwb _ _ hfixw
      exact hw ⟨hwb, hfixw⟩
    filter_upwards [hD.2.2, hfix, ae_restrict_mem bkH3_isOpen.measurableSet] with w huniq hnf hwb
    obtain ⟨z₀, ⟨hz₀D, k, hkw⟩, hzu⟩ := huniq
    have hmem (g : Γ) : w ∈ bkH3Act g.val '' D ↔ g * k = 1 ∨ (g * k).val = -1 := by
      constructor
      · rintro ⟨z, hzD, hgz⟩
        have hzeq : z = z₀ := hzu z ⟨hzD, g⁻¹, by
          change bkH3Act g.val⁻¹ w = z
          rw [← hgz, ← bkH3Act_mul _ _ (hD.2.1 hzD), inv_mul_cancel, bkH3Act_one (hD.2.1 hzD)]⟩
        subst hzeq
        have hfixgk : bkH3Act (g * k).val w = w := by
          change bkH3Act (g.val * k.val) w = w
          rw [bkH3Act_mul _ _ hwb, hkw, hgz]
        by_contra hne
        push Not at hne
        exact hnf (g * k) (fun h => hne.1 (Subtype.ext h)) hne.2 hfixgk
      · rintro (h1 | h2)
        · refine ⟨z₀, hz₀D, ?_⟩
          rw [← hkw, ← bkH3Act_mul _ _ hwb]
          change bkH3Act (g * k).val w = w
          rw [h1]; exact bkH3Act_one hwb
        · refine ⟨z₀, hz₀D, ?_⟩
          rw [← hkw, ← bkH3Act_mul _ _ hwb]
          change bkH3Act (g * k).val w = w
          rw [h2]; exact bkH3Act_neg_one hwb
    by_cases hneg : (-1 : BKH3Spin) ∈ Γ
    · let g₁ : Γ := k⁻¹
      let g₂ : Γ := ⟨-1, hneg⟩ * k⁻¹
      have hne : g₁ ≠ g₂ := by
        intro h
        have hv : (1 : BKH3Spin) = -1 := by
          have := congrArg (fun x : Γ => (x * k).val) h
          simpa [g₁, g₂] using this
        have h00 := congrArg (fun M : BKH3Spin => M 0 0) hv
        norm_num at h00
      have hsupp : ∀ g : Γ, w ∈ bkH3Act g.val '' D ↔ g = g₁ ∨ g = g₂ := by
        intro g; rw [hmem g]
        constructor
        · rintro (h1 | h2)
          · left; exact eq_inv_of_mul_eq_one_left h1
          · right
            have : g * k = ⟨-1, hneg⟩ := Subtype.ext h2
            calc g = (g * k) * k⁻¹ := (mul_inv_cancel_right g k).symm
              _ = g₂ := by rw [this]
        · rintro (rfl | rfl)
          · left; simp [g₁]
          · right; simp [g₂, mul_assoc]
      rw [tsum_eq_sum (s := ({g₁, g₂} : Finset Γ))]
      · rw [Finset.sum_pair hne]
        simp only [bkH3StabMult, hneg, ite_true, Nat.cast_ofNat]
        rw [indicator_of_mem ((hsupp g₁).mpr (Or.inl rfl)),
          indicator_of_mem ((hsupp g₂).mpr (Or.inr rfl))]
        simp; norm_num
      · intro g hg
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
        exact indicator_of_notMem (mt (hsupp g).mp (not_or.mpr hg)) _
    · let g₁ : Γ := k⁻¹
      have hsupp : ∀ g : Γ, w ∈ bkH3Act g.val '' D ↔ g = g₁ := by
        intro g; rw [hmem g]
        constructor
        · rintro (h1 | h2)
          · exact eq_inv_of_mul_eq_one_left h1
          · exact absurd (h2 ▸ (g * k).property) hneg
        · rintro rfl; left; simp [g₁]
      rw [tsum_eq_single g₁]
      · simp only [bkH3StabMult, hneg, ite_false, Nat.cast_one]
        rw [indicator_of_mem ((hsupp g₁).mpr rfl)]; simp
      · intro g hg
        exact indicator_of_notMem (mt (hsupp g).mp hg) _
  rw [h1, h2]
  calc
    ∫⁻ w in bkH3, (∑' g : Γ, (bkH3Act g.val '' D).indicator 1 w) *
        (H w * ENNReal.ofReal (1 / w.2 ^ 3))
      = ∫⁻ w in bkH3, (bkH3StabMult Γ : ℝ≥0∞) * (H w * ENNReal.ofReal (1 / w.2 ^ 3)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcount] with w hw; rw [hw]
    _ = (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3, H w * ENNReal.ofReal (1 / w.2 ^ 3) :=
          lintegral_const_mul' _ _ (by simp)

/-- Bochner unfolding for continuous nonnegative functions with compact support in `bkH3`. -/
theorem bkH3_unfold_integral_nonneg {Γ : Subgroup BKH3Spin} [Countable Γ]
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    {H : BKH3Coordinates → ℝ} (hHc : Continuous H) (hHnn : ∀ z, 0 ≤ H z)
    (hHsupp : HasCompactSupport H) (hHsub : tsupport H ⊆ bkH3)
    (hfin : ∀ z ∈ bkH3, {g : Γ | H (bkH3Act g.val z) ≠ 0}.Finite) :
    IntegrableOn (fun z => (∑' g : Γ, H (bkH3Act g.val z)) / z.2 ^ 3) D ∧
      (∫ z in D, (∑' g : Γ, H (bkH3Act g.val z)) / z.2 ^ 3) =
        (bkH3StabMult Γ : ℝ) * ∫ w in bkH3, H w / w.2 ^ 3 := by
  have hH3_cont : Continuous (fun w : BKH3Coordinates => H w / w.2 ^ 3) := by
    rw [continuous_iff_continuousAt]; intro w
    by_cases hw : w ∈ bkH3
    · exact hHc.continuousAt.div (continuous_snd.pow 3).continuousAt (pow_ne_zero 3 (ne_of_gt hw))
    · have hnot : w ∉ tsupport H := fun h => hw (hHsub h)
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with x hx
      simp [hx]
  have hH3_supp : HasCompactSupport (fun w : BKH3Coordinates => H w / w.2 ^ 3) :=
    hHsupp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun w hw => subset_closure (by intro h; exact hw (by simp [h]))) (isClosed_tsupport _))
  have hH3_int : IntegrableOn (fun w : BKH3Coordinates => H w / w.2 ^ 3) bkH3 :=
    (hH3_cont.integrable_of_hasCompactSupport hH3_supp).integrableOn
  let F : BKH3Coordinates → ℝ := fun z => (∑' g : Γ, H (bkH3Act g.val z)) / z.2 ^ 3
  let G : BKH3Coordinates → ℝ≥0∞ :=
    fun z => (∑' g : Γ, ENNReal.ofReal (H (bkH3Act g.val z))) * ENNReal.ofReal (1 / z.2 ^ 3)
  have hGm : Measurable G := by
    have htsum_m : Measurable (fun z => ∑' g : Γ, ENNReal.ofReal (H (bkH3Act g.val z))) := by
      have heq : (fun z => ∑' g : Γ, ENNReal.ofReal (H (bkH3Act g.val z))) =
          fun z => ⨆ s : Finset Γ, ∑ g ∈ s, ENNReal.ofReal (H (bkH3Act g.val z)) := by
        funext z; exact tsum_eq_iSup_sum
      rw [heq]
      exact Measurable.iSup fun s => Finset.measurable_sum s fun g _ =>
        ENNReal.measurable_ofReal.comp (hHc.measurable.comp (measurable_bkH3Act g.val))
    exact htsum_m.mul
      (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3)))
  have hFG : ∀ z ∈ bkH3, ENNReal.ofReal (F z) = G z := by
    intro z hz
    have hfinz := hfin z hz
    have htsum : (∑' g : Γ, ENNReal.ofReal (H (bkH3Act g.val z))) =
        ENNReal.ofReal (∑' g : Γ, H (bkH3Act g.val z)) := by
      rw [tsum_eq_sum (s := hfinz.toFinset) (fun g hg => by
            have : H (bkH3Act g.val z) = 0 := by
              by_contra hne; exact hg ((Set.Finite.mem_toFinset hfinz).mpr hne)
            simp [this]),
        tsum_eq_sum (s := hfinz.toFinset) (fun g hg => by
            by_contra hne; exact hg ((Set.Finite.mem_toFinset hfinz).mpr hne)),
        ENNReal.ofReal_sum_of_nonneg fun g _ => hHnn _]
    have hnn : 0 ≤ ∑' g : Γ, H (bkH3Act g.val z) := tsum_nonneg fun _ => hHnn _
    dsimp [F, G]
    rw [htsum, ← ENNReal.ofReal_mul hnn, mul_one_div]
  have hFnn : ∀ z ∈ D, 0 ≤ F z := fun z hz =>
    div_nonneg (tsum_nonneg fun _ => hHnn _) (pow_pos (hD.2.1 hz) 3).le
  have hFmeas : AEStronglyMeasurable F (volume.restrict D) := by
    have h1 : AEStronglyMeasurable (fun z => (G z).toReal) (volume.restrict D) :=
      hGm.ennreal_toReal.aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hD.1] with z hz
    rw [← hFG z (hD.2.1 hz), ENNReal.toReal_ofReal (hFnn z hz)]
  have hunfold := bkH3_unfold_lintegral hD (ENNReal.measurable_ofReal.comp hHc.measurable)
  have hlint : (∫⁻ z in D, ENNReal.ofReal (F z)) =
      (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3, ENNReal.ofReal (H w / w.2 ^ 3) := by
    calc
      ∫⁻ z in D, ENNReal.ofReal (F z)
          = ∫⁻ z in D, G z := by
              refine setLIntegral_congr_fun hD.1 fun z hz => hFG z (hD.2.1 hz)
      _ = (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3,
            ENNReal.ofReal (H w) * ENNReal.ofReal (1 / w.2 ^ 3) := hunfold
      _ = (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3, ENNReal.ofReal (H w / w.2 ^ 3) := by
            congr 1
            refine setLIntegral_congr_fun bkH3_isOpen.measurableSet fun w _ => ?_
            rw [← ENNReal.ofReal_mul (hHnn w), mul_one_div]
  have hH3_lt : (∫⁻ w in bkH3, ENNReal.ofReal (H w / w.2 ^ 3)) < ⊤ := by
    have hnn : ∀ w ∈ bkH3, 0 ≤ H w / w.2 ^ 3 := fun w hw => div_nonneg (hHnn w) (pow_pos hw 3).le
    have := hH3_int.2
    rw [hasFiniteIntegral_iff_norm] at this
    refine lt_of_le_of_lt (le_of_eq ?_) this
    refine setLIntegral_congr_fun bkH3_isOpen.measurableSet fun w hw => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w hw)]
  have hF_fin : HasFiniteIntegral F (volume.restrict D) := by
    rw [hasFiniteIntegral_iff_norm]
    calc
      ∫⁻ z in D, ENNReal.ofReal ‖F z‖
          = ∫⁻ z in D, ENNReal.ofReal (F z) := by
              refine setLIntegral_congr_fun hD.1 fun z hz => ?_
              rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z hz)]
      _ = (bkH3StabMult Γ : ℝ≥0∞) * ∫⁻ w in bkH3, ENNReal.ofReal (H w / w.2 ^ 3) := hlint
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hH3_lt
  refine ⟨⟨hFmeas, hF_fin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem hD.1] with z hz; exact hFnn z hz) hFmeas,
    hlint, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← integral_eq_lintegral_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem bkH3_isOpen.measurableSet] with w hw
      exact div_nonneg (hHnn w) (pow_pos hw 3).le) hH3_int.1]

/-! ### Section 3: IMS localization identity -/

private theorem bkH3Partial_sum_sq_eq_zero {ι : Type*} {s : Finset ι}
    {η : ι → BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hη : ∀ i ∈ s, DifferentiableAt ℝ (η i) z)
    (hpart : ∀ᶠ w in 𝓝 z, (∑ i ∈ s, η i w ^ 2) = 1) (j : Fin 3) :
    (∑ i ∈ s, η i z * bkH3Partial j (η i) z) = 0 := by
  have hd : HasFDerivAt (fun w => ∑ i ∈ s, η i w ^ 2)
      (∑ i ∈ s, (2 * η i z) • fderiv ℝ (η i) z) z := by
    have h1 : ∀ i ∈ s, HasFDerivAt (fun w => η i w ^ 2)
        ((2 * η i z) • fderiv ℝ (η i) z) z := by
      intro i hi
      convert (hη i hi).hasFDerivAt.pow 2 using 1
      ext v; simp; ring
    exact HasFDerivAt.fun_sum h1
  have h0 : fderiv ℝ (fun w => ∑ i ∈ s, η i w ^ 2) z = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hpart, (hasFDerivAt_const (1 : ℝ) z).fderiv]
  have heq := congrArg (fun L : BKH3Coordinates →L[ℝ] ℝ => L (bkH3Basis j)) (hd.fderiv.symm.trans h0)
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at heq
  have h2 : 2 * ∑ i ∈ s, η i z * bkH3Partial j (η i) z = 0 := by
    rw [Finset.mul_sum]; convert heq using 2 with i _
    unfold bkH3Partial; ring
  linarith

/-- Pointwise IMS localization identity on `bkH3` for any finite smooth partition of unity
`∑ η_i² = 1`. -/
theorem bkH3_ims_pointwise {ι : Type*} {s : Finset ι} {η : ι → BKH3Coordinates → ℝ}
    {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates} (_hz : z ∈ bkH3)
    (hf : DifferentiableAt ℝ f z) (hη : ∀ i ∈ s, DifferentiableAt ℝ (η i) z)
    (hpart : ∀ᶠ w in 𝓝 z, (∑ i ∈ s, η i w ^ 2) = 1) :
    bkH3EnergyDensity f z =
      (∑ i ∈ s, bkH3EnergyDensity (fun w => η i w * f w) z) -
        f z ^ 2 * ∑ i ∈ s, bkH3EnergyDensity (η i) z := by
  have hpz : (∑ i ∈ s, η i z ^ 2) = 1 := hpart.self_of_nhds
  have hcoord (j : Fin 3) :
      (∑ i ∈ s, bkH3Partial j (fun w => η i w * f w) z ^ 2) =
        bkH3Partial j f z ^ 2 + f z ^ 2 * ∑ i ∈ s, bkH3Partial j (η i) z ^ 2 := by
    have hmul (i : ι) (hi : i ∈ s) :
        bkH3Partial j (fun w => η i w * f w) z ^ 2 =
          η i z ^ 2 * bkH3Partial j f z ^ 2 +
            2 * f z * bkH3Partial j f z * (η i z * bkH3Partial j (η i) z) +
            f z ^ 2 * bkH3Partial j (η i) z ^ 2 := by
      have hm : bkH3Partial j (fun w => η i w * f w) z =
          bkH3Partial j (η i) z * f z + η i z * bkH3Partial j f z := by
        simp only [bkH3Partial, fderiv_fun_mul (hη i hi) hf, add_apply,
          smul_apply, smul_eq_mul]; ring
      rw [hm]; ring
    rw [Finset.sum_congr rfl hmul, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hpz, one_mul, ← Finset.mul_sum,
      bkH3Partial_sum_sq_eq_zero hη hpart j, mul_zero, add_zero, ← Finset.mul_sum]
  unfold bkH3EnergyDensity
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm (s := s), Finset.sum_comm (s := s)]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  ring

/-- Integrated IMS localization identity on any measurable subset `D ⊆ bkH3`. -/
theorem bkH3_ims_integral {ι : Type*} {s : Finset ι} {η : ι → BKH3Coordinates → ℝ}
    {f : BKH3Coordinates → ℝ} {D : Set BKH3Coordinates}
    (hDm : MeasurableSet D) (hDsub : D ⊆ bkH3)
    (hf : ContDiffOn ℝ ∞ f bkH3) (hη : ∀ i ∈ s, ContDiffOn ℝ ∞ (η i) bkH3)
    (hpart : ∀ z ∈ bkH3, (∑ i ∈ s, η i z ^ 2) = 1)
    (hInt1 : ∀ i ∈ s, IntegrableOn (bkH3EnergyDensity (fun w => η i w * f w)) D)
    (hInt2 : IntegrableOn (fun z => f z ^ 2 * ∑ i ∈ s, bkH3EnergyDensity (η i) z) D) :
    (∫ z in D, bkH3EnergyDensity f z) =
      (∑ i ∈ s, ∫ z in D, bkH3EnergyDensity (fun w => η i w * f w) z) -
        ∫ z in D, f z ^ 2 * ∑ i ∈ s, bkH3EnergyDensity (η i) z := by
  have heq : EqOn (bkH3EnergyDensity f)
      (fun z => (∑ i ∈ s, bkH3EnergyDensity (fun w => η i w * f w) z) -
        f z ^ 2 * ∑ i ∈ s, bkH3EnergyDensity (η i) z) D := by
    intro z hz
    have hzb := hDsub hz
    exact bkH3_ims_pointwise hzb
      ((hf.differentiableOn (by simp) z hzb).differentiableAt (bkH3_isOpen.mem_nhds hzb))
      (fun i hi => ((hη i hi).differentiableOn (by simp) z hzb).differentiableAt
        (bkH3_isOpen.mem_nhds hzb))
      (Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hzb) hpart)
  rw [setIntegral_congr_fun hDm heq,
    integral_sub (MeasureTheory.integrable_finsetSum s fun i hi => hInt1 i hi) hInt2,
    MeasureTheory.integral_finsetSum s fun i hi => hInt1 i hi]

/-! ### Section 4: Smooth `bkAppendixH3Subgroup 1`-invariant exhaustion cutoffs -/

/-- Smooth 1D decreasing cutoff equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
private def bkSmoothCut (x : ℝ) : ℝ := 1 - Real.smoothTransition x

private theorem bkSmoothCut_contDiff : ContDiff ℝ ∞ bkSmoothCut :=
  contDiff_const.sub Real.smoothTransition.contDiff

private theorem bkSmoothCut_nonneg (x : ℝ) : 0 ≤ bkSmoothCut x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one x)

private theorem bkSmoothCut_le_one (x : ℝ) : bkSmoothCut x ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg x)

private theorem bkSmoothCut_eq_one {x : ℝ} (hx : x ≤ 0) : bkSmoothCut x = 1 := by
  simp [bkSmoothCut, Real.smoothTransition.zero_of_nonpos hx]

private theorem bkSmoothCut_eq_zero {x : ℝ} (hx : 1 ≤ x) : bkSmoothCut x = 0 := by
  simp [bkSmoothCut, Real.smoothTransition.one_of_one_le hx]

private def bkCutDerivBound : ℝ := 8

private theorem bkCutDerivBound_ge_one : 1 ≤ bkCutDerivBound := by
  unfold bkCutDerivBound; norm_num

private theorem abs_deriv_bkSmoothCut_le (x : ℝ) : |deriv bkSmoothCut x| ≤ bkCutDerivBound := by
  have h1 : HasDerivAt bkSmoothCut (0 - deriv Real.smoothTransition x) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt)
  rw [h1.deriv, zero_sub, abs_neg]
  exact abs_deriv_smoothTransition_le x

theorem h3Height_ge_two {z : BKH3Coordinates} (hz : z ∈ bkH3) : 2 ≤ h3Height z := by
  have hy : 0 < z.2 := hz
  have h1 : 0 ≤ (z.2 - 1) ^ 2 / z.2 := div_nonneg (sq_nonneg _) hy.le
  have h2 : 0 ≤ ‖z.1‖ ^ 2 / z.2 := div_nonneg (sq_nonneg _) hy.le
  unfold h3Height
  have hid : (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 + 1 / z.2 - 2 =
      ‖z.1‖ ^ 2 / z.2 + (z.2 - 1) ^ 2 / z.2 := by field_simp [hy.ne']; ring
  linarith

theorem h3Height_contDiffOn : ContDiffOn ℝ ∞ h3Height bkH3 := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => ‖z.1‖ ^ 2) bkH3 := by
    have : (fun z : BKH3Coordinates => ‖z.1‖ ^ 2) = fun z => z.1.re ^ 2 + z.1.im ^ 2 := by
      funext z; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [this]
    exact ((Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_fst).pow 2).add
      ((Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_fst).pow 2)
  exact ((hnorm.add (contDiffOn_snd.pow 2)).div contDiffOn_snd fun z hz => ne_of_gt hz).add
    (contDiffOn_const.div contDiffOn_snd fun z hz => ne_of_gt hz)

theorem h3Height_sublevel_compact (T : ℝ) : IsCompact {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z ≤ T} := by
  by_cases hT : T < 2
  · have hempty : {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z ≤ T} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz; linarith [h3Height_ge_two hz]
    rw [hempty]; exact isCompact_empty
  have hTpos : 0 < T := by linarith
  let K : Set BKH3Coordinates := Metric.closedBall (0 : ℂ) T ×ˢ Icc (1 / T) T
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) T).prod isCompact_Icc
  have hsub : {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z ≤ T} ⊆ K := by
    intro z ⟨hz, hle⟩
    have hy : 0 < z.2 := hz
    have h1 : 1 / z.2 ≤ T := by
      have : 0 ≤ (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 := by positivity
      unfold h3Height at hle; linarith
    have h2 : z.2 ≤ T := by
      have h3 : z.2 ≤ h3Height z := by
        unfold h3Height
        have : 0 ≤ ‖z.1‖ ^ 2 / z.2 + 1 / z.2 := by positivity
        have hid : (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 + 1 / z.2 - z.2 = ‖z.1‖ ^ 2 / z.2 + 1 / z.2 := by
          field_simp [hy.ne']; ring
        linarith
      linarith
    have h3 : ‖z.1‖ ≤ T := by
      have hsq : ‖z.1‖ ^ 2 / z.2 ≤ T := by
        unfold h3Height at hle
        have : 0 ≤ z.2 ^ 2 / z.2 + 1 / z.2 := by positivity
        have hid : (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2 + 1 / z.2 = ‖z.1‖ ^ 2 / z.2 + (z.2 ^ 2 / z.2 + 1 / z.2) := by
          field_simp [hy.ne']; ring
        linarith
      have hsq2 : ‖z.1‖ ^ 2 ≤ T ^ 2 := by
        have := (div_le_iff₀ hy).mp hsq
        nlinarith [norm_nonneg z.1]
      nlinarith [norm_nonneg z.1]
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using h3,
      (div_le_iff₀ hTpos).mpr (by rw [mul_comm]; exact (div_le_iff₀ hy).mp h1 |> le_of_eq_of_le (by ring)), h2⟩
  refine hK.of_isClosed_subset ?_ hsub
  have hclosed : IsClosed {z ∈ K | h3Height z ≤ T} := by
    have hcont : ContinuousOn h3Height K :=
      h3Height_contDiffOn.continuousOn.mono fun z hz => lt_of_lt_of_le (by positivity) hz.2.1
    exact hcont.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have heq : {z : BKH3Coordinates | z ∈ bkH3 ∧ h3Height z ≤ T} = {z ∈ K | h3Height z ≤ T} := by
    ext z; constructor
    · intro hz; exact ⟨hsub hz, hz.2⟩
    · intro hz; exact ⟨lt_of_lt_of_le (by positivity) hz.1.2.1, hz.2⟩
  rw [heq]; exact hclosed

private theorem h3Height_gradSq_le {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3GradSq h3Height z ≤ h3Height z ^ 2 := by
  have hy : 0 < z.2 := hz
  have hne : z.2 ≠ 0 := hy.ne'
  have hform : h3Height = fun w : BKH3Coordinates =>
      (w.1.re ^ 2 + w.1.im ^ 2 + w.2 ^ 2 + 1) * w.2⁻¹ := by
    funext w; unfold h3Height; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt (x := z)
  have h1 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt (x := z)
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt (x := z)
  have hnum := (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).add (hasFDerivAt_const (1 : ℝ) z)
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt z h2
  have hmul := hnum.mul hinv
  have hfd := hmul.fderiv
  change fderiv ℝ (fun w : BKH3Coordinates => (w.1.re ^ 2 + w.1.im ^ 2 + w.2 ^ 2 + 1) * w.2⁻¹) z = _ at hfd
  rw [← hform] at hfd
  have hp0 : bkH3Partial 0 h3Height z = 2 * z.1.re / z.2 := by
    unfold bkH3Partial; rw [hfd]; simp [bkH3Basis]; field_simp [hne]
  have hp1 : bkH3Partial 1 h3Height z = 2 * z.1.im / z.2 := by
    unfold bkH3Partial; rw [hfd]; simp [bkH3Basis]; field_simp [hne]
  have hp2 : bkH3Partial 2 h3Height z = (z.2 ^ 2 - z.1.re ^ 2 - z.1.im ^ 2 - 1) / z.2 ^ 2 := by
    unfold bkH3Partial; rw [hfd]; simp [bkH3Basis]; field_simp [hne]; ring
  have hh : h3Height z = (z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2 + 1) / z.2 := by
    rw [hform, div_eq_mul_inv]
  unfold bkH3GradSq
  rw [Fin.sum_univ_three, hp0, hp1, hp2, hh]
  have hid : z.2 ^ 2 * ((2 * z.1.re / z.2) ^ 2 + (2 * z.1.im / z.2) ^ 2 +
      ((z.2 ^ 2 - z.1.re ^ 2 - z.1.im ^ 2 - 1) / z.2 ^ 2) ^ 2) =
      ((z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2 + 1) / z.2) ^ 2 - 4 := by
    field_simp [hne]; ring
  linarith

private theorem bkH3GradSq_comp_real {g : ℝ → ℝ} {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    bkH3GradSq (fun w => g (f w)) z = deriv g (f z) ^ 2 * bkH3GradSq f z := by
  have hd : fderiv ℝ (fun w => g (f w)) z = deriv g (f z) • fderiv ℝ f z :=
    (hg.hasDerivAt.comp_hasFDerivAt z hf.hasFDerivAt).fderiv
  unfold bkH3GradSq bkH3Partial
  rw [hd]
  simp only [smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

private theorem bkH3GradSq_sqrt_sum_le {ι : Type*} (s : Finset ι)
    (F : ι → BKH3Coordinates → ℝ) {z : BKH3Coordinates} (_hz : z ∈ bkH3)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    Real.sqrt (bkH3GradSq (fun w => ∑ i ∈ s, F i w) z) ≤
      ∑ i ∈ s, Real.sqrt (bkH3GradSq (F i) z) := by
  let vec (g : BKH3Coordinates → ℝ) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun j : Fin 3 => z.2 * bkH3Partial j g z)
  have hnorm (g : BKH3Coordinates → ℝ) : ‖vec g‖ = Real.sqrt (bkH3GradSq g z) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    congr 1; unfold bkH3GradSq vec
    simp only [mul_pow, ← Finset.mul_sum]
  have hsum : vec (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, vec (F i) := by
    ext j
    have hd := HasFDerivAt.fun_sum (fun i hi => (hF i hi).hasFDerivAt)
    simp only [vec, bkH3Partial, hd.fderiv, sum_apply, Finset.mul_sum,
      WithLp.ofLp_sum, Finset.sum_apply]
  rw [← hnorm, hsum]
  exact (norm_sum_le s _).trans_eq (Finset.sum_congr rfl fun i _ => hnorm (F i))

theorem bkH3_orbit_card_le {z : BKH3Coordinates} (hz : z ∈ bkH3)
    {T : ℝ} (hT : 2 ≤ T) :
    ((h3Height_finite hz T).toFinset.card : ℝ) ≤ (5 * T ^ 2) ^ 8 := by
  let S := (h3Height_finite hz T).toFinset
  by_cases hne : S.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    let w := bkH3Act g₀.val z
    have hw : w ∈ bkH3 := bkH3Act_mem g₀.val hz
    have hhw : h3Height w ≤ T := (Set.Finite.mem_toFinset _).mp hg₀
    have hTpos : 0 < T := by linarith
    have hwy : 0 < w.2 := hw
    have hw_inv : 1 / w.2 ≤ T := by
      unfold h3Height at hhw
      have : 0 ≤ (‖w.1‖ ^ 2 + w.2 ^ 2) / w.2 := by positivity
      linarith
    let a := (‖w.1‖ ^ 2 + w.2 ^ 2) / w.2
    let c := 2 + 2 * Complex.normSq (w.1 / (w.2 : ℂ)) + a ^ 2
    have ha_le : a ≤ T := by
      unfold h3Height at hhw; dsimp [a]; linarith [show 0 ≤ 1 / w.2 by positivity]
    have ha_ge : 1 / T ≤ a := by
      have hw1 : 1 / T ≤ w.2 := (div_le_iff₀ hTpos).mpr (by
        rw [mul_comm]; exact (div_le_iff₀ hwy).mp hw_inv |> le_of_eq_of_le (by ring))
      have hw2 : w.2 ≤ a := by
        dsimp [a]; rw [le_div_iff₀ hwy]; nlinarith [norm_nonneg w.1]
      exact hw1.trans hw2
    have hc_le : c ≤ 4 * T ^ 2 := by
      have hn : Complex.normSq (w.1 / (w.2 : ℂ)) ≤ T ^ 2 := by
        rw [map_div₀, Complex.normSq_ofReal, ← Complex.sq_norm]
        have h1 : ‖w.1‖ ^ 2 / w.2 ≤ T := by
          have : ‖w.1‖ ^ 2 / w.2 ≤ a := by dsimp [a]; rw [add_div]; linarith [show 0 ≤ w.2 ^ 2 / w.2 by positivity]
          exact this.trans ha_le
        have h2 : ‖w.1‖ ^ 2 / (w.2 * w.2) = (‖w.1‖ ^ 2 / w.2) * (1 / w.2) := by field_simp [hwy.ne']
        rw [h2, sq T]; exact mul_le_mul h1 hw_inv (by positivity) hTpos.le
      dsimp [c]; nlinarith [show 0 ≤ a by positivity]
    have hfrob (g : bkAppendixH3Subgroup 1) (hg : g ∈ S) :
        bisectorFrobeniusSq (g.val * g₀.val⁻¹) ≤ 4 * T ^ 4 := by
      have hhg : h3Height (bkH3Act (g.val * g₀.val⁻¹) w) ≤ T := by
        have := (Set.Finite.mem_toFinset _).mp hg
        change h3Height (bkH3Act g.val z) ≤ T at this
        rwa [bkH3Act_mul _ _ hw, ← bkH3Act_mul _ _ hz, inv_mul_cancel, bkH3Act_one hz]
      have hco : a * bisectorFrobeniusSq (g.val * g₀.val⁻¹) ≤
          c * h3Height (bkH3Act (g.val * g₀.val⁻¹) w) := by
        rw [h3Height_eq_chart_trace, h3Chart_action _ hw,
          bisectorHyperbolicAction_diagonal, bisectorHyperbolicAction_diagonal]
        calc
          _ = a * (Complex.normSq ((g.val * g₀.val⁻¹) 0 0) + Complex.normSq ((g.val * g₀.val⁻¹) 0 1)) +
              a * (Complex.normSq ((g.val * g₀.val⁻¹) 1 0) + Complex.normSq ((g.val * g₀.val⁻¹) 1 1)) := by
            simp only [bisectorFrobeniusSq, Fin.sum_univ_two, mul_add]
          _ ≤ _ := by
            conv_rhs => rw [mul_add]
            exact add_le_add (bisectorRowForm_coercive (h3Chart_point hw) _ _)
              (bisectorRowForm_coercive (h3Chart_point hw) _ _)
      have hF : 0 ≤ bisectorFrobeniusSq (g.val * g₀.val⁻¹) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      have h1 : (1 / T) * bisectorFrobeniusSq (g.val * g₀.val⁻¹) ≤ 4 * T ^ 3 := calc
        _ ≤ a * bisectorFrobeniusSq (g.val * g₀.val⁻¹) := mul_le_mul_of_nonneg_right ha_ge hF
        _ ≤ c * h3Height (bkH3Act (g.val * g₀.val⁻¹) w) := hco
        _ ≤ (4 * T ^ 2) * T := mul_le_mul hc_le hhg
            (by linarith [h3Height_ge_two (bkH3Act_mem (g.val * g₀.val⁻¹) hw)]) (by positivity)
        _ = 4 * T ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_left h1 hTpos.le
      rw [← mul_assoc, mul_one_div_cancel hTpos.ne', one_mul] at h2
      linarith
    let N : ℕ := Nat.floor (2 * T ^ 2)
    let box : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    let target : Finset (Fin 2 → Fin 2 → ℤ × ℤ) :=
      Fintype.piFinset fun _ => Fintype.piFinset fun _ => box ×ˢ box
    have hpre (g : bkAppendixH3Subgroup 1) :
        ∃ M : BKGaussianSL2, bkAppendixSpinEmbedding M = g.val * g₀.val⁻¹ := by
      have hm : g.val * g₀.val⁻¹ ∈ bkAppendixH3Subgroup 1 :=
        (bkAppendixH3Subgroup 1).mul_mem g.property ((bkAppendixH3Subgroup 1).inv_mem g₀.property)
      obtain ⟨M, _, hM⟩ := (SetLike.ext_iff.mp spin_level_one (g.val * g₀.val⁻¹)).mp hm
      exact ⟨M, hM⟩
    let encode (g : bkAppendixH3Subgroup 1) : Fin 2 → Fin 2 → ℤ × ℤ :=
      let M := Classical.choose (hpre g)
      fun i j => ((M i j).re, (M i j).im)
    have hinj : InjOn encode S := by
      intro g₁ _ g₂ _ he
      have hM : Classical.choose (hpre g₁) = Classical.choose (hpre g₂) := by
        apply Matrix.SpecialLinearGroup.ext; intro i j
        have hij := congrFun (congrFun he i) j
        exact Zsqrtd.ext (congrArg Prod.fst hij) (congrArg Prod.snd hij)
      have h1 := Classical.choose_spec (hpre g₁)
      have h2 := Classical.choose_spec (hpre g₂)
      rw [hM] at h1
      exact Subtype.ext (mul_right_cancel (h1.symm.trans h2))
    have himg : S.image encode ⊆ target := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      simp only [target, Fintype.mem_piFinset, Finset.mem_product, box, Finset.mem_Icc]
      intro i j
      set M := Classical.choose (hpre g)
      have hM : bkAppendixSpinEmbedding M = g.val * g₀.val⁻¹ := Classical.choose_spec (hpre g)
      have hsq : ((M i j).re : ℝ) ^ 2 + ((M i j).im : ℝ) ^ 2 ≤ 4 * T ^ 4 := by
        have hle1 : Complex.normSq ((g.val * g₀.val⁻¹) i j) ≤
            bisectorFrobeniusSq (g.val * g₀.val⁻¹) := by
          unfold bisectorFrobeniusSq
          exact (Finset.single_le_sum (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)
              (Finset.mem_univ i))
        have hnorm : Complex.normSq ((g.val * g₀.val⁻¹) i j) =
            ((M i j).re : ℝ) ^ 2 + ((M i j).im : ℝ) ^ 2 := by
          rw [← hM]
          change Complex.normSq (GaussianInt.toComplex (M i j)) = _
          rw [Complex.normSq_apply, GaussianInt.toComplex_def₂]
          simp; ring
        rw [← hnorm]; exact hle1.trans (hfrob g hg)
      have hbound (n : ℤ) (hn : (n : ℝ) ^ 2 ≤ 4 * T ^ 4) : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by
        have habs : |(n : ℝ)| ≤ 2 * T ^ 2 := by
          have : (n : ℝ) ^ 2 ≤ (2 * T ^ 2) ^ 2 := by linarith
          nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
        have hnat : n.natAbs ≤ N := by
          apply Nat.le_floor
          have : (n.natAbs : ℝ) = |(n : ℝ)| := by
            rcases le_total 0 n with hn0 | hn0
            · have hn0' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
              rw [abs_of_nonneg hn0']
              have hpos : (n.natAbs : ℤ) = n := by omega
              have hpos' : ((n.natAbs : ℤ) : ℝ) = (n : ℝ) := congrArg Int.cast hpos
              simpa using hpos'
            · have hn0' : (n : ℝ) ≤ (0 : ℝ) := by exact_mod_cast hn0
              rw [abs_of_nonpos hn0']
              have hneg : (n.natAbs : ℤ) = -n := by omega
              have hneg' : ((n.natAbs : ℤ) : ℝ) = ((-n : ℤ) : ℝ) := congrArg Int.cast hneg
              simpa using hneg'
          linarith
        constructor
        · have := Int.le_natAbs (a := -n); rw [Int.natAbs_neg] at this; omega
        · have := Int.le_natAbs (a := n); omega
      exact ⟨hbound (M i j).re (by nlinarith [sq_nonneg ((M i j).im : ℝ)]),
        hbound (M i j).im (by nlinarith [sq_nonneg ((M i j).re : ℝ)])⟩
    have hcard : S.card ≤ target.card :=
      (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card himg)
    have htcard : target.card = (2 * N + 1) ^ 8 := by
      have hbox : box.card = 2 * N + 1 := by
        dsimp [box]; rw [Int.card_Icc]; omega
      dsimp [target]
      simp [Fintype.card_piFinset, Finset.card_product, hbox]
      ring
    have hN : (2 * (N : ℝ) + 1) ≤ 5 * T ^ 2 := by
      have hfl : (N : ℝ) ≤ 2 * T ^ 2 := Nat.floor_le (by positivity)
      nlinarith
    calc
      (S.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hcard
      _ = (2 * (N : ℝ) + 1) ^ 8 := by rw [htcard]; push_cast; rfl
      _ ≤ (5 * T ^ 2) ^ 8 := pow_le_pow_left₀ (by positivity) hN 8
  · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change (S.card : ℝ) ≤ _
    rw [hS]; simp; positivity

private def bkCutoffTerm (A : ℝ) (w : BKH3Coordinates) : ℝ :=
  bkSmoothCut (Real.log (h3Height w) - A) / h3Height w ^ 18

private def bkCutoffSum (A : ℝ) (z : BKH3Coordinates) : ℝ :=
  ∑' g : bkAppendixH3Subgroup 1, bkCutoffTerm A (bkH3Act g.val z)

private theorem bkCutoffTerm_eq_zero_of_height {A : ℝ} {w : BKH3Coordinates} (_hw : w ∈ bkH3)
    (h : Real.exp (A + 1) ≤ h3Height w) : bkCutoffTerm A w = 0 := by
  have hlog : A + 1 ≤ Real.log (h3Height w) := by
    rw [← Real.log_exp (A + 1)]
    exact Real.log_le_log (Real.exp_pos _) h
  unfold bkCutoffTerm
  rw [bkSmoothCut_eq_zero (by linarith), zero_div]

private theorem bkCutoffSum_locally_finite (A : ℝ) {z₀ : BKH3Coordinates} (hz₀ : z₀ ∈ bkH3) :
    ∃ (U : Set BKH3Coordinates) (F : Finset (bkAppendixH3Subgroup 1)),
      IsOpen U ∧ z₀ ∈ U ∧ U ⊆ bkH3 ∧
        ∀ z ∈ U, ∀ g : bkAppendixH3Subgroup 1, g ∉ F → bkCutoffTerm A (bkH3Act g.val z) = 0 := by
  let r := z₀.2 / 2
  have hr : 0 < r := half_pos hz₀
  let K₀ : Set BKH3Coordinates := Metric.closedBall z₀ r
  have hK₀_sub : K₀ ⊆ bkH3 := by
    intro z hz
    have hd : |z.2 - z₀.2| ≤ r := by
      have : dist z.2 z₀.2 ≤ dist z z₀ := le_max_right _ _
      rw [Real.dist_eq] at this
      exact this.trans (Metric.mem_closedBall.mp hz)
    change 0 < z.2
    dsimp [r] at hd
    linarith [(abs_le.mp hd).1, show 0 < z₀.2 from hz₀]
  let K₁ : Set BKH3Coordinates := {w | w ∈ bkH3 ∧ h3Height w ≤ Real.exp (A + 1)}
  let K := K₀ ∪ K₁
  have hK : IsCompact K := (isCompact_closedBall z₀ r).union (h3Height_sublevel_compact _)
  have hKH : K ⊆ bkH3 := union_subset hK₀_sub (fun _ hw => hw.1)
  have hfin := bkH3_compact_translates_finite hK hKH
  let F : Finset (bkAppendixH3Subgroup 1) :=
    hfin.toFinset.attach.image fun x => ⟨x.1, ((Set.Finite.mem_toFinset hfin).mp x.2).1⟩
  refine ⟨Metric.ball z₀ r, F, Metric.isOpen_ball, Metric.mem_ball_self hr,
    Metric.ball_subset_closedBall.trans hK₀_sub, ?_⟩
  intro z hz g hg
  by_contra hne
  have hlt : h3Height (bkH3Act g.val z) < Real.exp (A + 1) := by
    by_contra hge
    exact hne (bkCutoffTerm_eq_zero_of_height (bkH3Act_mem g.val (Metric.ball_subset_closedBall.trans hK₀_sub hz))
      (le_of_not_gt hge))
  have hmem : g.val ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset hfin).mpr ⟨g.property, z, Or.inl (Metric.ball_subset_closedBall hz),
      Or.inr ⟨bkH3Act_mem g.val (Metric.ball_subset_closedBall.trans hK₀_sub hz), hlt.le⟩⟩
  exact hg (Finset.mem_image.mpr ⟨⟨g.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)

private theorem bkCutoffSum_contDiffOn (A : ℝ) : ContDiffOn ℝ ∞ (bkCutoffSum A) bkH3 := by
  intro z₀ hz₀
  obtain ⟨U, F, hUo, hz₀U, hUsub, hzero⟩ := bkCutoffSum_locally_finite A hz₀
  have heq : bkCutoffSum A =ᶠ[𝓝 z₀] fun z => ∑ g ∈ F, bkCutoffTerm A (bkH3Act g.val z) := by
    filter_upwards [hUo.mem_nhds hz₀U] with z hz
    unfold bkCutoffSum
    exact tsum_eq_sum fun g hg => hzero z hz g hg
  have hterm : ContDiffOn ℝ ∞ (bkCutoffTerm A) bkH3 := by
    unfold bkCutoffTerm
    refine (bkSmoothCut_contDiff.comp_contDiffOn
      ((h3Height_contDiffOn.log fun w hw => by linarith [h3Height_ge_two hw]).sub contDiffOn_const)).div
      (h3Height_contDiffOn.pow 18) fun w hw => pow_ne_zero 18 (by linarith [h3Height_ge_two hw])
  have hsum : ContDiffOn ℝ ∞ (fun z => ∑ g ∈ F, bkCutoffTerm A (bkH3Act g.val z)) bkH3 :=
    ContDiffOn.sum fun g _ => hterm.comp (bkH3Act_contDiffOn g.val) fun z hz => bkH3Act_mem g.val hz
  exact ((hsum.contDiffAt (bkH3_isOpen.mem_nhds hz₀)).congr_of_eventuallyEq heq).contDiffWithinAt

private theorem bkCutoffSum_invariant (A : ℝ) :
    bkH3Invariant (bkAppendixH3Subgroup 1) (bkCutoffSum A) := by
  intro k z hz
  unfold bkCutoffSum
  have heq : (fun g : bkAppendixH3Subgroup 1 => bkCutoffTerm A (bkH3Act g.val (bkH3Act k.val z))) =
      fun g => bkCutoffTerm A (bkH3Act (g * k).val z) := by
    funext g; rw [← bkH3Act_mul _ _ hz]; rfl
  rw [heq]
  exact (Equiv.mulRight k).tsum_eq (fun g : bkAppendixH3Subgroup 1 => bkCutoffTerm A (bkH3Act g.val z))

private theorem bkCutoffTerm_gradSq_bound {A : ℝ} {w : BKH3Coordinates} (hw : w ∈ bkH3) :
    Real.sqrt (bkH3GradSq (bkCutoffTerm A) w) ≤
      if Real.log (h3Height w) ≤ A then 18 * bkCutoffTerm A w
      else if Real.log (h3Height w) < A + 1 then (bkCutDerivBound + 18) * Real.exp (-18 * A)
      else 0 := by
  have hh2 : 2 ≤ h3Height w := h3Height_ge_two hw
  have hhpos : 0 < h3Height w := by linarith
  let Φ : ℝ → ℝ := fun t => bkSmoothCut (Real.log t - A) / t ^ 18
  have hΦeq : bkCutoffTerm A = fun x => Φ (h3Height x) := rfl
  have hΦd : DifferentiableAt ℝ Φ (h3Height w) := by
    have hd1 : DifferentiableAt ℝ (fun t => bkSmoothCut (Real.log t - A)) (h3Height w) :=
      (bkSmoothCut_contDiff.differentiable (by simp) _).comp _
        ((Real.differentiableAt_log hhpos.ne').sub_const A)
    exact hd1.div (differentiableAt_id.pow 18) (pow_ne_zero 18 hhpos.ne')
  have hhd : DifferentiableAt ℝ h3Height w :=
    (h3Height_contDiffOn.differentiableOn (by simp) w hw).differentiableAt (bkH3_isOpen.mem_nhds hw)
  rw [hΦeq, bkH3GradSq_comp_real hΦd hhd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hgs : Real.sqrt (bkH3GradSq h3Height w) ≤ h3Height w := by
    rw [← Real.sqrt_sq hhpos.le]; exact Real.sqrt_le_sqrt (h3Height_gradSq_le hw)
  have hderiv : deriv Φ (h3Height w) =
      (deriv bkSmoothCut (Real.log (h3Height w) - A) -
        18 * bkSmoothCut (Real.log (h3Height w) - A)) / h3Height w ^ 19 := by
    have hd1 : HasDerivAt (fun t => bkSmoothCut (Real.log t - A))
        (deriv bkSmoothCut (Real.log (h3Height w) - A) * (h3Height w)⁻¹) (h3Height w) := by
      have h1 := ((bkSmoothCut_contDiff.differentiable (by simp) _).hasDerivAt).comp
        (h3Height w) ((Real.hasDerivAt_log hhpos.ne').sub_const A)
      exact h1
    have hd2 : HasDerivAt (fun t : ℝ => t ^ 18) (18 * h3Height w ^ 17) (h3Height w) := by
      simpa using hasDerivAt_pow 18 (h3Height w)
    have hdiv := (hd1.div hd2 (pow_ne_zero 18 hhpos.ne')).deriv
    change deriv ((fun t => bkSmoothCut (Real.log t - A)) / fun t => t ^ 18) (h3Height w) = _
    rw [hdiv]
    field_simp [hhpos.ne']
  have hprod_le : |deriv Φ (h3Height w)| * Real.sqrt (bkH3GradSq h3Height w) ≤
      |deriv bkSmoothCut (Real.log (h3Height w) - A) -
        18 * bkSmoothCut (Real.log (h3Height w) - A)| / h3Height w ^ 18 := by
    rw [hderiv, abs_div, abs_of_pos (pow_pos hhpos 19)]
    calc
      _ ≤ |deriv bkSmoothCut (Real.log (h3Height w) - A) -
            18 * bkSmoothCut (Real.log (h3Height w) - A)| / h3Height w ^ 19 * h3Height w :=
          mul_le_mul_of_nonneg_left hgs (by positivity)
      _ = _ := by field_simp [hhpos.ne']
  refine hprod_le.trans ?_
  split_ifs with h1 h2
  · have hcut : bkSmoothCut (Real.log (h3Height w) - A) = 1 := bkSmoothCut_eq_one (by linarith)
    have hder0 : deriv bkSmoothCut (Real.log (h3Height w) - A) = 0 := by
      rcases lt_or_eq_of_le h1 with hlt | heq
      · have hev : bkSmoothCut =ᶠ[𝓝 (Real.log (h3Height w) - A)] fun _ => (1 : ℝ) := by
          filter_upwards [gt_mem_nhds (sub_neg.mpr hlt)] with u hu
          exact bkSmoothCut_eq_one hu.le
        rw [hev.deriv_eq, deriv_const]
      · have hzero_left : Tendsto (deriv bkSmoothCut) (𝓝[<] 0) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
          have hev : bkSmoothCut =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
            filter_upwards [gt_mem_nhds hu] with v hv; exact bkSmoothCut_eq_one hv.le
          rw [hev.deriv_eq, deriv_const]
        have hcont := (bkSmoothCut_contDiff.continuous_deriv (by simp)).continuousAt (x := 0)
        have : deriv bkSmoothCut 0 = 0 :=
          tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hzero_left
        rw [heq, sub_self, this]
    dsimp only [Φ]
    rw [hcut, hder0, zero_sub, mul_one, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
    ring_nf; rfl
  · have hA : Real.exp A ≤ h3Height w := by
      rw [← Real.exp_log hhpos]; exact Real.exp_le_exp.mpr (le_of_not_ge h1)
    have hpow : Real.exp (18 * A) ≤ h3Height w ^ 18 := by
      rw [show (18 : ℝ) * A = (18 : ℕ) * A by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos A).le hA 18
    have hnum : |deriv bkSmoothCut (Real.log (h3Height w) - A) -
        18 * bkSmoothCut (Real.log (h3Height w) - A)| ≤ bkCutDerivBound + 18 := by
      calc
        _ ≤ |deriv bkSmoothCut (Real.log (h3Height w) - A)| +
            |18 * bkSmoothCut (Real.log (h3Height w) - A)| := abs_sub _ _
        _ ≤ bkCutDerivBound + 18 * 1 := add_le_add (abs_deriv_bkSmoothCut_le _) (by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18),
              abs_of_nonneg (bkSmoothCut_nonneg _)]
            exact mul_le_mul_of_nonneg_left (bkSmoothCut_le_one _) (by norm_num))
        _ = bkCutDerivBound + 18 := by ring
    calc
      _ ≤ (bkCutDerivBound + 18) / h3Height w ^ 18 :=
          div_le_div_of_nonneg_right hnum (pow_pos hhpos 18).le
      _ ≤ (bkCutDerivBound + 18) / Real.exp (18 * A) :=
          div_le_div_of_nonneg_left (by linarith [bkCutDerivBound_ge_one]) (Real.exp_pos _) hpow
      _ = (bkCutDerivBound + 18) * Real.exp (-18 * A) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  · have hge : 1 ≤ Real.log (h3Height w) - A := by linarith
    have hcut : bkSmoothCut (Real.log (h3Height w) - A) = 0 := bkSmoothCut_eq_zero hge
    have hder0 : deriv bkSmoothCut (Real.log (h3Height w) - A) = 0 := by
      rcases lt_or_eq_of_le hge with hlt | heq
      · have hev : bkSmoothCut =ᶠ[𝓝 (Real.log (h3Height w) - A)] fun _ => (0 : ℝ) := by
          filter_upwards [lt_mem_nhds hlt] with u hu; exact bkSmoothCut_eq_zero hu.le
        rw [hev.deriv_eq, deriv_const]
      · have hzero_right : Tendsto (deriv bkSmoothCut) (𝓝[>] 1) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u (hu : 1 < u)
          have hev : bkSmoothCut =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
            filter_upwards [lt_mem_nhds hu] with v hv; exact bkSmoothCut_eq_zero hv.le
          rw [hev.deriv_eq, deriv_const]
        have hcont := (bkSmoothCut_contDiff.continuous_deriv (by simp)).continuousAt (x := 1)
        have : deriv bkSmoothCut 1 = 0 :=
          tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hzero_right
        rw [← heq, this]
    simp [hcut, hder0]

private def bkShellConst : ℝ :=
  (5 * Real.exp 2) ^ 8 * (bkCutDerivBound + 18)

private theorem bkShellConst_pos : 0 < bkShellConst := by
  unfold bkShellConst
  have := bkCutDerivBound_ge_one
  positivity

def bkShiftConst : ℝ := max 1 (Real.log bkShellConst / 2 + 1)

theorem bkShiftConst_le_21 : bkShiftConst ≤ 21 := by
  unfold bkShiftConst
  refine max_le (by norm_num) ?_
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp24 : (5 : ℝ) ^ 8 * 26 ≤ Real.exp 24 := by
    calc (5 : ℝ) ^ 8 * 26 ≤ (2 : ℝ) ^ 24 := by norm_num
      _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) hexp1 24
      _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
  have hsh : bkShellConst ≤ Real.exp 40 := by
    unfold bkShellConst bkCutDerivBound
    have he16 : (Real.exp 2) ^ 8 = Real.exp 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [mul_pow, he16, show (5 : ℝ) ^ 8 * Real.exp 16 * (8 + 18) = (5 : ℝ) ^ 8 * 26 * Real.exp 16 by ring]
    calc (5 : ℝ) ^ 8 * 26 * Real.exp 16
        ≤ Real.exp 24 * Real.exp 16 := mul_le_mul_of_nonneg_right hexp24 (Real.exp_pos _).le
      _ = Real.exp 40 := by rw [← Real.exp_add]; norm_num
  have hlog : Real.log bkShellConst ≤ 40 := by
    rw [← Real.log_exp 40]; exact Real.log_le_log bkShellConst_pos hsh
  linarith

private theorem bkCutoffSum_gradSq_bound {A : ℝ} (hA : 1 ≤ A) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    Real.sqrt (bkH3GradSq (bkCutoffSum A) z) ≤
      18 * bkCutoffSum A z + bkShellConst * Real.exp (-2 * A) := by
  obtain ⟨U, F, hUo, hzU, _, hzero⟩ := bkCutoffSum_locally_finite A hz
  have heq : bkCutoffSum A =ᶠ[𝓝 z] fun x => ∑ g ∈ F, bkCutoffTerm A (bkH3Act g.val x) := by
    filter_upwards [hUo.mem_nhds hzU] with x hx
    unfold bkCutoffSum; exact tsum_eq_sum fun g hg => hzero x hx g hg
  have hgs_eq : bkH3GradSq (bkCutoffSum A) z =
      bkH3GradSq (fun x => ∑ g ∈ F, bkCutoffTerm A (bkH3Act g.val x)) z := by
    unfold bkH3GradSq bkH3Partial; rw [heq.fderiv_eq]
  have hterm_cd : ContDiffOn ℝ ∞ (bkCutoffTerm A) bkH3 := by
    unfold bkCutoffTerm
    refine (bkSmoothCut_contDiff.comp_contDiffOn
      ((h3Height_contDiffOn.log fun w hw => by linarith [h3Height_ge_two hw]).sub contDiffOn_const)).div
      (h3Height_contDiffOn.pow 18) fun w hw => pow_ne_zero 18 (by linarith [h3Height_ge_two hw])
  have hdiff (g : bkAppendixH3Subgroup 1) :
      DifferentiableAt ℝ (fun x => bkCutoffTerm A (bkH3Act g.val x)) z :=
    ((hterm_cd.differentiableOn (by simp) _ (bkH3Act_mem g.val hz)).differentiableAt
      (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hz))).comp z (bkH3Act_differentiable g.val hz)
  rw [hgs_eq]
  refine (bkH3GradSq_sqrt_sum_le F (fun g x => bkCutoffTerm A (bkH3Act g.val x)) hz
    fun g _ => hdiff g).trans ?_
  have hterm_inv (g : bkAppendixH3Subgroup 1) :
      Real.sqrt (bkH3GradSq (fun x => bkCutoffTerm A (bkH3Act g.val x)) z) =
        Real.sqrt (bkH3GradSq (bkCutoffTerm A) (bkH3Act g.val z)) := by
    rw [bkH3GradSq_comp_act g.val hz ((hterm_cd.differentiableOn (by simp) _
      (bkH3Act_mem g.val hz)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hz)))]
  simp_rw [hterm_inv]
  let F_in := F.filter fun g => Real.log (h3Height (bkH3Act g.val z)) ≤ A
  let F_sh := F.filter fun g => A < Real.log (h3Height (bkH3Act g.val z)) ∧
    Real.log (h3Height (bkH3Act g.val z)) < A + 1
  have hsplit : (∑ g ∈ F, Real.sqrt (bkH3GradSq (bkCutoffTerm A) (bkH3Act g.val z))) ≤
      (∑ g ∈ F_in, 18 * bkCutoffTerm A (bkH3Act g.val z)) +
        (∑ _g ∈ F_sh, (bkCutDerivBound + 18) * Real.exp (-18 * A)) := by
    calc
      _ ≤ ∑ g ∈ F, ((if Real.log (h3Height (bkH3Act g.val z)) ≤ A then
            18 * bkCutoffTerm A (bkH3Act g.val z) else 0) +
          (if A < Real.log (h3Height (bkH3Act g.val z)) ∧
              Real.log (h3Height (bkH3Act g.val z)) < A + 1 then
            (bkCutDerivBound + 18) * Real.exp (-18 * A) else 0)) := by
        apply Finset.sum_le_sum; intro g _
        have hb := bkCutoffTerm_gradSq_bound (A := A) (bkH3Act_mem g.val hz)
        by_cases h1 : Real.log (h3Height (bkH3Act g.val z)) ≤ A
        · have hnot : ¬(A < Real.log (h3Height (bkH3Act g.val z)) ∧
              Real.log (h3Height (bkH3Act g.val z)) < A + 1) := by intro h; linarith [h.1]
          simp only [h1, hnot, ↓reduceIte, add_zero] at hb ⊢
          exact hb
        · by_cases h2 : Real.log (h3Height (bkH3Act g.val z)) < A + 1
          · have hband : A < Real.log (h3Height (bkH3Act g.val z)) ∧
                Real.log (h3Height (bkH3Act g.val z)) < A + 1 := ⟨lt_of_not_ge h1, h2⟩
            simp only [h1, h2, hband, ↓reduceIte, zero_add] at hb ⊢
            exact hb
          · simp only [h1, h2, and_false, ↓reduceIte, add_zero] at hb ⊢
            exact hb
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite]
        simp [F_in, F_sh]
  refine hsplit.trans (add_le_add ?_ ?_)
  · rw [← Finset.mul_sum]
    have hnn (g : bkAppendixH3Subgroup 1) : 0 ≤ bkCutoffTerm A (bkH3Act g.val z) :=
      div_nonneg (bkSmoothCut_nonneg _) (pow_nonneg (by linarith [h3Height_ge_two (bkH3Act_mem g.val hz)]) 18)
    have hle : ∑ g ∈ F_in, bkCutoffTerm A (bkH3Act g.val z) ≤ bkCutoffSum A z := by
      rw [heq.self_of_nhds]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ F) (fun g _ _ => hnn g)
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hT : 2 ≤ Real.exp (A + 1) := by
      have : (2 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      exact this.trans (Real.exp_le_exp.mpr (by linarith))
    have hsub : F_sh ⊆ (h3Height_finite hz (Real.exp (A + 1))).toFinset := by
      intro g hg
      have hlt := ((Finset.mem_filter.mp hg).2).2
      refine (Set.Finite.mem_toFinset _).mpr ?_
      change h3Height (bkH3Act g.val z) ≤ Real.exp (A + 1)
      have hhpos : 0 < h3Height (bkH3Act g.val z) := by linarith [h3Height_ge_two (bkH3Act_mem g.val hz)]
      rw [← Real.exp_log hhpos]
      exact Real.exp_le_exp.mpr hlt.le
    have hcard : (F_sh.card : ℝ) ≤ (5 * Real.exp (A + 1) ^ 2) ^ 8 :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (bkH3_orbit_card_le hz hT)
    calc
      (F_sh.card : ℝ) * ((bkCutDerivBound + 18) * Real.exp (-18 * A))
        ≤ (5 * Real.exp (A + 1) ^ 2) ^ 8 * ((bkCutDerivBound + 18) * Real.exp (-18 * A)) :=
          mul_le_mul_of_nonneg_right hcard (by have := bkCutDerivBound_ge_one; positivity)
      _ = bkShellConst * Real.exp (-2 * A) := by
          unfold bkShellConst
          have he1 : (5 * Real.exp (A + 1) ^ 2) ^ 8 = (5 * Real.exp 2) ^ 8 * Real.exp (16 * A) := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (A + 1) = 2 + 2 * A by ring,
              Real.exp_add, ← mul_assoc, mul_pow, ← Real.exp_nat_mul]
            congr 2; push_cast; ring
          rw [he1]
          have he2 : Real.exp (16 * A) * Real.exp (-18 * A) = Real.exp (-2 * A) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination ((5 * Real.exp 2) ^ 8 * (bkCutDerivBound + 18)) * he2

private def bkOuterProfile (R t : ℝ) : ℝ :=
  if 0 < t then bkSmoothCut ((-Real.log t / 18 - R) / R) else 0

private theorem bkOuterProfile_eq_zero_of_le {R t : ℝ} (hR : 1 ≤ R)
    (ht : t ≤ Real.exp (-36 * R)) : bkOuterProfile R t = 0 := by
  unfold bkOuterProfile
  split_ifs with hpos
  · apply bkSmoothCut_eq_zero
    have hlog : Real.log t ≤ -36 * R := by
      rw [← Real.log_exp (-36 * R)]; exact Real.log_le_log hpos ht
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < R)]
    linarith
  · rfl

private theorem bkOuterProfile_eq_one_of_ge {R t : ℝ} (hR : 1 ≤ R)
    (ht : Real.exp (-18 * R) ≤ t) : bkOuterProfile R t = 1 := by
  have hpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht
  unfold bkOuterProfile
  rw [ite_eq_left hpos]
  apply bkSmoothCut_eq_one
  have hlog : -18 * R ≤ Real.log t := by
    rw [← Real.log_exp (-18 * R)]; exact Real.log_le_log (Real.exp_pos _) ht
  rw [div_nonpos_iff]; right
  exact ⟨by linarith, by linarith⟩

private theorem bkOuterProfile_contDiff {R : ℝ} (hR : 1 ≤ R) :
    ContDiff ℝ ∞ (bkOuterProfile R) := by
  rw [contDiff_iff_contDiffAt]; intro t
  by_cases ht : t < Real.exp (-36 * R)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    exact bkOuterProfile_eq_zero_of_le hR hs.le
  · have hpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) (le_of_not_gt ht)
    have hcd : ContDiffAt ℝ ∞ (fun s => bkSmoothCut ((-Real.log s / 18 - R) / R)) t :=
      bkSmoothCut_contDiff.contDiffAt.comp t
        ((((Real.contDiffAt_log.mpr hpos.ne').neg.div_const 18).sub contDiffAt_const).div_const R)
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    simp [bkOuterProfile, hs]

private theorem bkOuterProfile_deriv_bound {R t : ℝ} (hR : 1 ≤ R) :
    |deriv (bkOuterProfile R) t| ≤
      if Real.exp (-36 * R) < t ∧ t < Real.exp (-18 * R) then bkCutDerivBound / (18 * R * t)
      else 0 := by
  split_ifs with h
  · have hpos : 0 < t := lt_trans (Real.exp_pos _) h.1
    have hev : bkOuterProfile R =ᶠ[𝓝 t] fun s => bkSmoothCut ((-Real.log s / 18 - R) / R) := by
      filter_upwards [lt_mem_nhds hpos] with s hs; simp [bkOuterProfile, hs]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s => bkSmoothCut ((-Real.log s / 18 - R) / R))
        (deriv bkSmoothCut ((-Real.log t / 18 - R) / R) * (-(t⁻¹) / 18 / R)) t := by
      have h1 : HasDerivAt (fun s => (-Real.log s / 18 - R) / R) (-(t⁻¹) / 18 / R) t :=
        (((Real.hasDerivAt_log hpos.ne').neg.div_const 18).sub_const R).div_const R
      exact ((bkSmoothCut_contDiff.differentiable (by simp) _).hasDerivAt).comp t h1
    rw [hd.deriv, abs_mul]
    have h2 : |-(t⁻¹) / 18 / R| = 1 / (18 * R * t) := by
      rw [abs_div, abs_div, abs_neg, abs_inv, abs_of_pos hpos,
        abs_of_pos (by norm_num : (0 : ℝ) < 18), abs_of_pos (by linarith : (0 : ℝ) < R)]
      field_simp [hpos.ne', (by linarith : R ≠ 0)]
    rw [h2, mul_one_div]
    exact div_le_div_of_nonneg_right (abs_deriv_bkSmoothCut_le _) (by positivity)
  · rcases le_or_gt t (Real.exp (-36 * R)) with hle | hgt
    · have hzero : deriv (bkOuterProfile R) t = 0 := by
        rcases lt_or_eq_of_le hle with hlt | rfl
        · have hev : bkOuterProfile R =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [gt_mem_nhds hlt] with s hs; exact bkOuterProfile_eq_zero_of_le hR hs.le
          rw [hev.deriv_eq, deriv_const]
        · have hzl : Tendsto (deriv (bkOuterProfile R)) (𝓝[<] Real.exp (-36 * R)) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s (hs : s < Real.exp (-36 * R))
            have hev : bkOuterProfile R =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
              filter_upwards [gt_mem_nhds hs] with u hu; exact bkOuterProfile_eq_zero_of_le hR hu.le
            rw [hev.deriv_eq, deriv_const]
          exact tendsto_nhds_unique
            (((bkOuterProfile_contDiff hR).continuous_deriv (by simp)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) hzl
      rw [hzero, abs_zero]
    · have hge : Real.exp (-18 * R) ≤ t := by
        by_contra hlt; exact h ⟨hgt, lt_of_not_ge hlt⟩
      have hzero : deriv (bkOuterProfile R) t = 0 := by
        rcases lt_or_eq_of_le hge with hlt | rfl
        · have hev : bkOuterProfile R =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [lt_mem_nhds hlt] with s hs; exact bkOuterProfile_eq_one_of_ge hR hs.le
          rw [hev.deriv_eq, deriv_const]
        · have hzr : Tendsto (deriv (bkOuterProfile R)) (𝓝[>] Real.exp (-18 * R)) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with s (hs : Real.exp (-18 * R) < s)
            have hev : bkOuterProfile R =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
              filter_upwards [lt_mem_nhds hs] with u hu; exact bkOuterProfile_eq_one_of_ge hR hu.le
            rw [hev.deriv_eq, deriv_const]
          exact tendsto_nhds_unique
            (((bkOuterProfile_contDiff hR).continuous_deriv (by simp)).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) hzr
      rw [hzero, abs_zero]

/-- Smooth `bkAppendixH3Subgroup 1`-invariant exhaustion cutoff on `bkH3`. -/
def bkH3Exhaustion (R : ℝ) (z : BKH3Coordinates) : ℝ :=
  bkOuterProfile R (bkCutoffSum (18 * R + bkShiftConst) z)

theorem bkH3Exhaustion_contDiffOn {R : ℝ} (hR : 1 ≤ R) :
    ContDiffOn ℝ ∞ (bkH3Exhaustion R) bkH3 :=
  (bkOuterProfile_contDiff hR).comp_contDiffOn (bkCutoffSum_contDiffOn (18 * R + bkShiftConst))

theorem bkH3Exhaustion_invariant (R : ℝ) :
    bkH3Invariant (bkAppendixH3Subgroup 1) (bkH3Exhaustion R) := by
  intro g z hz
  unfold bkH3Exhaustion
  rw [bkCutoffSum_invariant _ g z hz]

theorem bkH3Exhaustion_bounds (R : ℝ) (z : BKH3Coordinates) :
    0 ≤ bkH3Exhaustion R z ∧ bkH3Exhaustion R z ≤ 1 := by
  unfold bkH3Exhaustion bkOuterProfile
  split_ifs
  · exact ⟨bkSmoothCut_nonneg _, bkSmoothCut_le_one _⟩
  · norm_num

theorem bkH3Exhaustion_eq_one_of_height {R : ℝ} (hR : 1 ≤ R) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hh : h3Height z ≤ Real.exp R) : bkH3Exhaustion R z = 1 := by
  apply bkOuterProfile_eq_one_of_ge hR
  have hA : Real.log (h3Height z) ≤ 18 * R + bkShiftConst := by
    have hlog : Real.log (h3Height z) ≤ R := by
      rw [← Real.log_exp R]; exact Real.log_le_log (by linarith [h3Height_ge_two hz]) hh
    have hsh : 1 ≤ bkShiftConst := le_max_left _ _
    linarith
  have hterm1 : bkCutoffTerm (18 * R + bkShiftConst) (bkH3Act (1 : bkAppendixH3Subgroup 1).val z) =
      1 / h3Height z ^ 18 := by
    change bkCutoffTerm _ (bkH3Act 1 z) = _
    rw [bkH3Act_one hz]
    unfold bkCutoffTerm
    rw [bkSmoothCut_eq_one (by linarith)]
  have hle_sum : 1 / h3Height z ^ 18 ≤ bkCutoffSum (18 * R + bkShiftConst) z := by
    obtain ⟨U, F, hUo, hzU, _, hzero⟩ := bkCutoffSum_locally_finite (18 * R + bkShiftConst) hz
    unfold bkCutoffSum
    rw [tsum_eq_sum (s := F) fun g hg => hzero z hzU g hg]
    have h1mem : (1 : bkAppendixH3Subgroup 1) ∈ F := by
      by_contra hnot
      have hz0 := hzero z hzU 1 hnot
      rw [hterm1] at hz0
      have hpos : (0 : ℝ) < 1 / h3Height z ^ 18 := by
        have := h3Height_ge_two hz; positivity
      linarith
    rw [← hterm1]
    exact Finset.single_le_sum (fun g _ =>
      show 0 ≤ bkCutoffTerm (18 * R + bkShiftConst) (bkH3Act g.val z) from
        div_nonneg (bkSmoothCut_nonneg _)
          (pow_nonneg (by linarith [h3Height_ge_two (bkH3Act_mem g.val hz)]) 18)) h1mem
  have hexp : Real.exp (-18 * R) ≤ 1 / h3Height z ^ 18 := by
    rw [show (-18 : ℝ) * R = -(18 * R) by ring, Real.exp_neg, ← one_div,
      show (18 : ℝ) * R = (18 : ℕ) * R by norm_num, Real.exp_nat_mul]
    exact one_div_le_one_div_of_le (pow_pos (by linarith [h3Height_ge_two hz]) 18)
      (pow_le_pow_left₀ (by linarith [h3Height_ge_two hz]) hh 18)
  exact hexp.trans hle_sum

theorem bkH3Exhaustion_tendsto_one {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    Tendsto (fun R => bkH3Exhaustion R z) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.log (h3Height z)))] with R hR
  symm
  refine bkH3Exhaustion_eq_one_of_height ((le_max_left _ _).trans hR) hz ?_
  have hhpos : 0 < h3Height z := by linarith [h3Height_ge_two hz]
  rw [← Real.exp_log hhpos]
  exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hR)

theorem bkH3Exhaustion_support_orbit {R : ℝ} (hR : 1 ≤ R) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hne : bkH3Exhaustion R z ≠ 0) :
    ∃ g : bkAppendixH3Subgroup 1,
      h3Height (bkH3Act g.val z) ≤ Real.exp (18 * R + bkShiftConst + 1) := by
  have hsum_pos : 0 < bkCutoffSum (18 * R + bkShiftConst) z := by
    by_contra hle
    exact hne (bkOuterProfile_eq_zero_of_le hR (le_trans (le_of_not_gt hle) (Real.exp_pos _).le))
  obtain ⟨U, F, _, hzU, _, hzero⟩ := bkCutoffSum_locally_finite (18 * R + bkShiftConst) hz
  unfold bkCutoffSum at hsum_pos
  rw [tsum_eq_sum (s := F) fun g hg => hzero z hzU g hg] at hsum_pos
  obtain ⟨g, _, hgt⟩ : ∃ g ∈ F, 0 < bkCutoffTerm (18 * R + bkShiftConst) (bkH3Act g.val z) := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos hall]
  refine ⟨g, ?_⟩
  by_contra hbig
  have := bkCutoffTerm_eq_zero_of_height (A := 18 * R + bkShiftConst) (bkH3Act_mem g.val hz)
    (le_of_not_ge hbig)
  linarith

theorem bkH3Exhaustion_energy_le_explicit :
    ∀ R : ℝ, 1 ≤ R → ∀ z ∈ bkH3,
      bkH3EnergyDensity (bkH3Exhaustion R) z ≤ (256 / R ^ 2) * (1 / z.2 ^ 3) := by
  intro R hR z hz
  rw [bkH3EnergyDensity_eq_gradSq _ hz, mul_one_div]
  apply div_le_div_of_nonneg_right _ (pow_pos hz 3).le
  let A := 18 * R + bkShiftConst
  have hA : 1 ≤ A := by have : 1 ≤ bkShiftConst := le_max_left _ _; dsimp [A]; linarith
  have hSdiff : DifferentiableAt ℝ (bkCutoffSum A) z :=
    ((bkCutoffSum_contDiffOn A).differentiableOn (by simp) z hz).differentiableAt
      (bkH3_isOpen.mem_nhds hz)
  have hPdiff : DifferentiableAt ℝ (bkOuterProfile R) (bkCutoffSum A z) :=
    (bkOuterProfile_contDiff hR).differentiable (by simp) _
  change bkH3GradSq (fun w => bkOuterProfile R (bkCutoffSum A w)) z ≤ _
  rw [bkH3GradSq_comp_real hPdiff hSdiff]
  have hP := bkOuterProfile_deriv_bound (t := bkCutoffSum A z) hR
  split_ifs at hP with hband
  · have hsh : bkShellConst * Real.exp (-2 * A) ≤ bkCutoffSum A z := by
      have hlog : Real.log bkShellConst ≤ 2 * bkShiftConst := by
        have : Real.log bkShellConst / 2 + 1 ≤ bkShiftConst := le_max_right _ _
        linarith
      have h1 : bkShellConst ≤ Real.exp (2 * bkShiftConst) := by
        rw [← Real.exp_log bkShellConst_pos]; exact Real.exp_le_exp.mpr hlog
      calc
        bkShellConst * Real.exp (-2 * A)
          ≤ Real.exp (2 * bkShiftConst) * Real.exp (-2 * A) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-36 * R) := by
            rw [← Real.exp_add]; congr 1; dsimp [A]; ring
        _ ≤ bkCutoffSum A z := hband.1.le
    have hgrad : Real.sqrt (bkH3GradSq (bkCutoffSum A) z) ≤ 19 * bkCutoffSum A z := by
      linarith [bkCutoffSum_gradSq_bound hA hz]
    have hsqrt : |deriv (bkOuterProfile R) (bkCutoffSum A z)| *
        Real.sqrt (bkH3GradSq (bkCutoffSum A) z) ≤ 2 * bkCutDerivBound / R := by
      have hSpos : 0 < bkCutoffSum A z := lt_trans (Real.exp_pos _) hband.1
      have hBge : 1 ≤ bkCutDerivBound := bkCutDerivBound_ge_one
      calc
        _ ≤ (bkCutDerivBound / (18 * R * bkCutoffSum A z)) * (19 * bkCutoffSum A z) :=
            mul_le_mul hP hgrad (Real.sqrt_nonneg _) (by positivity)
        _ = (19 / 18) * (bkCutDerivBound / R) := by
            field_simp [hSpos.ne', (by linarith : R ≠ 0)]
        _ ≤ 2 * bkCutDerivBound / R := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt 2
    rw [mul_pow, sq_abs, Real.sq_sqrt (bkH3GradSq_nonneg _ _), div_pow] at hsq
    have h256 : (2 * bkCutDerivBound) ^ 2 = (256 : ℝ) := by unfold bkCutDerivBound; norm_num
    rwa [h256] at hsq
  · have hd0 : deriv (bkOuterProfile R) (bkCutoffSum A z) = 0 := abs_nonpos_iff.mp hP
    rw [hd0, zero_pow (by norm_num), zero_mul]; positivity

theorem bkH3Exhaustion_energy_le :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ z ∈ bkH3,
      bkH3EnergyDensity (bkH3Exhaustion R) z ≤ (C / R ^ 2) * (1 / z.2 ^ 3) :=
  ⟨256, by norm_num, bkH3Exhaustion_energy_le_explicit⟩

/-! ### Section 5: Quotient ground-state inequality via exhaustion and Fatou -/

private theorem bkH3_support_orbit_level (q : ℕ) [NeZero q] (T : ℝ) :
    ∃ Tq : ℝ, 2 ≤ Tq ∧ ∀ z ∈ bkH3,
      (∃ g₁ : bkAppendixH3Subgroup 1, h3Height (bkH3Act g₁.val z) ≤ T) →
      ∃ gq : bkAppendixH3Subgroup q, h3Height (bkH3Act gq.val z) ≤ Tq := by
  let K : Set BKH3Coordinates := {w | w ∈ bkH3 ∧ h3Height w ≤ T}
  have hK : IsCompact K := h3Height_sublevel_compact T
  let rep (x : BKAppendixQuotient q) : bkAppendixGroup :=
    Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
  let Kq : Set BKH3Coordinates :=
    ⋃ x : BKAppendixQuotient q, bkH3Act (bkAppendixSpinEmbedding (rep x).val)⁻¹ '' K
  have hKq_comp : IsCompact Kq := by
    refine isCompact_iUnion fun x => hK.image_of_continuousOn ?_
    exact (bkH3Act_contDiffOn _).continuousOn.mono fun w hw => hw.1
  have hKq_sub : Kq ⊆ bkH3 := by
    refine iUnion_subset fun x => ?_
    rintro _ ⟨w, hw, rfl⟩; exact bkH3Act_mem _ hw.1
  obtain ⟨Tq, hTq⟩ : ∃ Tq : ℝ, 2 ≤ Tq ∧ ∀ w ∈ Kq, h3Height w ≤ Tq := by
    by_cases hne : Kq.Nonempty
    · obtain ⟨w₀, _, hmax⟩ := hKq_comp.exists_isMaxOn hne (h3Height_contDiffOn.continuousOn.mono hKq_sub)
      exact ⟨max 2 (h3Height w₀), le_max_left _ _, fun w hw => (hmax hw).trans (le_max_right _ _)⟩
    · exact ⟨2, le_rfl, fun w hw => absurd ⟨w, hw⟩ hne⟩
  refine ⟨Tq, hTq.1, fun z hz ⟨g₁, hg₁⟩ => ?_⟩
  obtain ⟨a, ha, hae⟩ := (SetLike.ext_iff.mp spin_level_one g₁.val).mp g₁.property
  let x : BKAppendixQuotient q := (bkAppendixReduction q).subgroupMap bkAppendixGroup ⟨a, ha⟩
  have hrep : (bkAppendixReduction q).subgroupMap bkAppendixGroup (rep x) = x :=
    Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
  have hker : bkAppendixSpinEmbedding ((rep x).val⁻¹ * a) ∈ bkAppendixH3Subgroup q := by
    refine ⟨(rep x).val⁻¹ * a, ⟨bkAppendixGroup.mul_mem (bkAppendixGroup.inv_mem (rep x).property) ha, ?_⟩, rfl⟩
    change bkAppendixReduction q ((rep x).val⁻¹ * a) = 1
    have hrep' : bkAppendixReduction q (rep x).val = bkAppendixReduction q a :=
      congrArg Subtype.val hrep
    rw [map_mul, map_inv, hrep', inv_mul_cancel]
  refine ⟨⟨_, hker⟩, hTq.2 _ (mem_iUnion.mpr ⟨x, bkH3Act g₁.val z, ⟨bkH3Act_mem g₁.val hz, hg₁⟩, ?_⟩)⟩
  rw [← bkH3Act_mul _ _ hz, ← hae, ← map_inv, ← map_mul]

private theorem bkH3_poU_exists (q : ℕ) (T : ℝ) :
    ∃ η : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ η bkH3 ∧ HasCompactSupport η ∧ tsupport η ⊆ bkH3 ∧
      (∀ z₀ ∈ bkH3, ∃ (U : Set BKH3Coordinates) (F : Finset (bkAppendixH3Subgroup q)),
        IsOpen U ∧ z₀ ∈ U ∧ U ⊆ bkH3 ∧
          ∀ z ∈ U, ∀ g : bkAppendixH3Subgroup q, g ∉ F → η (bkH3Act g.val z) = 0) ∧
      (∀ z ∈ bkH3, (∃ g : bkAppendixH3Subgroup q, h3Height (bkH3Act g.val z) ≤ T) →
        ∀ᶠ x in 𝓝 z, (∑' g : bkAppendixH3Subgroup q, η (bkH3Act g.val x) ^ 2) = 1) := by
  let Γ := bkAppendixH3Subgroup q
  let T₁ := max 2 T
  let α : BKH3Coordinates → ℝ := fun z =>
    if z ∈ bkH3 then bkSmoothCut (h3Height z - (T₁ + 1)) else 0
  have hα_zero : ∀ z, z ∉ bkH3 ∨ T₁ + 2 ≤ h3Height z → α z = 0 := by
    rintro z (h | h)
    · simp [α, h]
    · unfold α; split_ifs; exact bkSmoothCut_eq_zero (by linarith); rfl
  have hα_cd : ContDiffOn ℝ ∞ α bkH3 :=
    (bkSmoothCut_contDiff.comp_contDiffOn
      (h3Height_contDiffOn.sub (contDiffOn_const (c := T₁ + 1)))).congr
      fun z hz => by simp [α, hz]
  have hα_sub : tsupport α ⊆ {z | z ∈ bkH3 ∧ h3Height z ≤ T₁ + 2} := by
    refine closure_minimal (fun z hz => ?_) (h3Height_sublevel_compact _).isClosed
    by_contra hnot
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    exact hz (hα_zero z (hnot.imp_right le_of_lt))
  have hα_comp : HasCompactSupport α :=
    (h3Height_sublevel_compact (T₁ + 2)).of_isClosed_subset (isClosed_tsupport _) hα_sub
  let S : BKH3Coordinates → ℝ := fun z => ∑' g : Γ, α (bkH3Act g.val z) ^ 2
  have hS_loc : ∀ z₀ ∈ bkH3, ∃ (U : Set BKH3Coordinates) (F : Finset Γ),
      IsOpen U ∧ z₀ ∈ U ∧ U ⊆ bkH3 ∧ ∀ z ∈ U, ∀ g : Γ, g ∉ F → α (bkH3Act g.val z) = 0 := by
    intro z₀ hz₀
    let r := z₀.2 / 2
    have hr : 0 < r := half_pos hz₀
    let K₀ := Metric.closedBall z₀ r
    have hK₀_sub : K₀ ⊆ bkH3 := fun z hz => by
      have hd : |z.2 - z₀.2| ≤ r := by
        have : dist z.2 z₀.2 ≤ dist z z₀ := le_max_right _ _
        rw [Real.dist_eq] at this; exact this.trans (Metric.mem_closedBall.mp hz)
      change 0 < z.2; dsimp [r] at hd; linarith [(abs_le.mp hd).1, show 0 < z₀.2 from hz₀]
    have hfin := bkH3_compact_translates_finite
      ((isCompact_closedBall z₀ r).union (h3Height_sublevel_compact (T₁ + 2)))
      (union_subset hK₀_sub fun _ h => h.1)
    let F : Finset Γ :=
      (hfin.toFinset.filter (· ∈ (Γ : Set BKH3Spin))).attach.image fun x =>
        ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
    refine ⟨Metric.ball z₀ r, F, Metric.isOpen_ball, Metric.mem_ball_self hr,
      Metric.ball_subset_closedBall.trans hK₀_sub, fun z hz g hg => ?_⟩
    by_contra hne
    have hzb := Metric.ball_subset_closedBall.trans hK₀_sub hz
    have hlt : h3Height (bkH3Act g.val z) < T₁ + 2 := by
      by_contra hge; exact hne (hα_zero _ (Or.inr (le_of_not_gt hge)))
    have hmem : g.val ∈ hfin.toFinset :=
      (Set.Finite.mem_toFinset hfin).mpr ⟨h3Level_le q g.property, z,
        Or.inl (Metric.ball_subset_closedBall hz), Or.inr ⟨bkH3Act_mem g.val hzb, hlt.le⟩⟩
    exact hg (Finset.mem_image.mpr ⟨⟨g.val, Finset.mem_filter.mpr ⟨hmem, g.property⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hS_cd : ContDiffOn ℝ ∞ S bkH3 := by
    intro z₀ hz₀
    obtain ⟨U, F, hUo, hz₀U, _, hzero⟩ := hS_loc z₀ hz₀
    have heq : S =ᶠ[𝓝 z₀] fun z => ∑ g ∈ F, α (bkH3Act g.val z) ^ 2 := by
      filter_upwards [hUo.mem_nhds hz₀U] with z hz
      exact tsum_eq_sum fun g hg => by simp [hzero z hz g hg]
    have hsum : ContDiffOn ℝ ∞ (fun z => ∑ g ∈ F, α (bkH3Act g.val z) ^ 2) bkH3 :=
      ContDiffOn.sum fun g _ =>
        (hα_cd.comp (bkH3Act_contDiffOn g.val) fun z hz => bkH3Act_mem g.val hz).pow 2
    exact ((hsum.contDiffAt (bkH3_isOpen.mem_nhds hz₀)).congr_of_eventuallyEq heq).contDiffWithinAt
  have hS_inv : bkH3Invariant Γ S := by
    intro k z hz
    unfold S
    have heq : (fun g : Γ => α (bkH3Act g.val (bkH3Act k.val z)) ^ 2) =
        fun g => α (bkH3Act (g * k).val z) ^ 2 := by
      funext g; rw [← bkH3Act_mul _ _ hz]; rfl
    rw [heq]
    exact (Equiv.mulRight k).tsum_eq (fun g : Γ => α (bkH3Act g.val z) ^ 2)
  let σ : ℝ → ℝ := fun t => if 0 < t then (1 - bkSmoothCut (4 * t - 1)) / Real.sqrt t else 0
  have hσ_cd : ContDiff ℝ ∞ σ := by
    rw [contDiff_iff_contDiffAt]; intro t
    by_cases ht : t < 1 / 4
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with s hs
      dsimp only [σ]; split_ifs with hpos
      · rw [bkSmoothCut_eq_one (by linarith)]; simp
      · rfl
    · have hpos : 0 < t := by linarith
      have hcd : ContDiffAt ℝ ∞ (fun s => (1 - bkSmoothCut (4 * s - 1)) / Real.sqrt s) t :=
        (contDiffAt_const.sub (bkSmoothCut_contDiff.contDiffAt.comp t
          ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const))).div
          (Real.contDiffAt_sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hpos] with s hs
      dsimp only [σ]; rw [ite_eq_left hs]
  let η : BKH3Coordinates → ℝ := fun z => α z * σ (S z)
  have hη_sub : tsupport η ⊆ tsupport α :=
    closure_minimal (fun z hz => subset_closure fun h => hz (by simp [η, h])) (isClosed_tsupport _)
  refine ⟨η, hα_cd.mul (hσ_cd.comp_contDiffOn hS_cd),
    hα_comp.of_isClosed_subset (isClosed_tsupport _) hη_sub,
    hη_sub.trans (hα_sub.trans fun _ h => h.1), ?_, ?_⟩
  · intro z₀ hz₀
    obtain ⟨U, F, hUo, hz₀U, hUsub, hzero⟩ := hS_loc z₀ hz₀
    exact ⟨U, F, hUo, hz₀U, hUsub, fun z hz g hg => by simp [η, hzero z hz g hg]⟩
  · intro z hz ⟨g₀, hg₀⟩
    have hcont : ContinuousAt (fun x => h3Height (bkH3Act g₀.val x)) z :=
      (h3Height_contDiffOn.continuousOn.continuousAt
        (bkH3_isOpen.mem_nhds (bkH3Act_mem g₀.val hz))).comp
        ((bkH3Act_contDiffOn g₀.val).continuousOn.continuousAt (bkH3_isOpen.mem_nhds hz))
    have hlt : h3Height (bkH3Act g₀.val z) < T₁ + 1 := by
      have : T ≤ T₁ := le_max_right _ _; linarith
    obtain ⟨U, F, hUo, hzU, hUsub, hzero⟩ := hS_loc z hz
    filter_upwards [hUo.mem_nhds hzU, hcont.eventually (gt_mem_nhds hlt)] with x hx hxlt
    have hxb := hUsub hx
    have hα1 : α (bkH3Act g₀.val x) = 1 := by
      simp only [α, bkH3Act_mem g₀.val hxb, ite_true]
      exact bkSmoothCut_eq_one (by linarith)
    have hSge : 1 ≤ S x := by
      unfold S
      rw [tsum_eq_sum (s := F) fun g hg => by simp [hzero x hx g hg]]
      have hg₀F : g₀ ∈ F := by
        by_contra hnot; have := hzero x hx g₀ hnot; linarith
      calc
        (1 : ℝ) = α (bkH3Act g₀.val x) ^ 2 := by rw [hα1]; norm_num
        _ ≤ ∑ g ∈ F, α (bkH3Act g.val x) ^ 2 :=
            Finset.single_le_sum (fun g _ => sq_nonneg (α (bkH3Act g.val x))) hg₀F
    have hσx : σ (S x) = 1 / Real.sqrt (S x) := by
      unfold σ
      rw [ite_eq_left (by linarith), bkSmoothCut_eq_zero (by linarith), sub_zero]
    have hsum : (∑' g : Γ, η (bkH3Act g.val x) ^ 2) =
        (∑' g : Γ, α (bkH3Act g.val x) ^ 2) * σ (S x) ^ 2 := by
      have hterm : (fun g : Γ => η (bkH3Act g.val x) ^ 2) =
          fun g => α (bkH3Act g.val x) ^ 2 * σ (S x) ^ 2 := by
        funext g; dsimp [η]; rw [hS_inv g x hxb, mul_pow]
      rw [hterm, tsum_mul_right]
    rw [hsum, hσx, one_div, inv_pow, Real.sq_sqrt (by linarith)]
    exact mul_inv_cancel₀ (by linarith)

/-- Exact quotient ground-state identity for smooth `Γ_q`-invariant functions with
compact support modulo `Γ_q`. -/
theorem bkH3_ground_energy_quotient_compact (q : ℕ) [NeZero q]
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {φ w : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup q) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z) {e : ℝ}
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = e * φ z)
    (hw : ContDiffOn ℝ ∞ w bkH3) (hwInv : bkH3Invariant (bkAppendixH3Subgroup q) w)
    {T : ℝ} (hsupp : ∀ z ∈ bkH3, w z ≠ 0 →
      ∃ g : bkAppendixH3Subgroup q, h3Height (bkH3Act g.val z) ≤ T) :
    IntegrableOn (fun z => φ z ^ 2 * bkH3EnergyDensity (fun x => w x / φ x) z) D ∧
    IntegrableOn (bkH3EnergyDensity w) D ∧
    IntegrableOn (fun z => w z * w z / z.2 ^ 3) D ∧
      (∫ z in D, φ z ^ 2 * bkH3EnergyDensity (fun x => w x / φ x) z) =
        (∫ z in D, bkH3EnergyDensity w z) - e * bkH3ScalarProduct D w w := by
  let Γ := bkAppendixH3Subgroup q
  let : Countable Γ := h3Level_countable q
  obtain ⟨η, hη_cd, hη_comp, hη_sub, hη_loc, hη_part⟩ := bkH3_poU_exists q T
  let u : BKH3Coordinates → ℝ := fun z => w z / φ z
  have hu_cd : ContDiffOn ℝ ∞ u bkH3 := hw.div hφ fun z hz => (hφPos z hz).ne'
  have hu_inv : bkH3Invariant Γ u := fun g z hz => by dsimp [u]; rw [hwInv g z hz, hφInv g z hz]
  let uη : BKH3Coordinates → ℝ := fun z => η z * u z
  have huη_cd : ContDiffOn ℝ ∞ uη bkH3 := hη_cd.mul hu_cd
  have huη_sub : tsupport uη ⊆ tsupport η :=
    closure_minimal (fun z hz => subset_closure fun h => hz (by simp [uη, h])) (isClosed_tsupport _)
  have huη_comp : HasCompactSupport uη := hη_comp.of_isClosed_subset (isClosed_tsupport _) huη_sub
  have hground := bkH3_ground_energy_compact hφ huη_cd huη_comp (huη_sub.trans hη_sub) hφEigen
  have hφuη : EqOn (fun z => φ z * uη z) (fun z => η z * w z) bkH3 := fun z hz => by
    dsimp [uη, u]; field_simp [(hφPos z hz).ne']
  have hE_eq : Set.EqOn (bkH3EnergyDensity (fun z => φ z * uη z))
      (bkH3EnergyDensity (fun z => η z * w z)) bkH3 := by
    intro z hz
    have hev : (fun x => φ x * uη x) =ᶠ[𝓝 z] fun x => η x * w x :=
      Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hz) hφuη
    unfold bkH3EnergyDensity bkH3Partial; rw [hev.fderiv_eq]
  have hS_eq : bkH3ScalarProduct bkH3 (fun z => φ z * uη z) (fun z => φ z * uη z) =
      bkH3ScalarProduct bkH3 (fun z => η z * w z) (fun z => η z * w z) := by
    refine setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => ?_
    rw [hφuη hz]
  rw [setIntegral_congr_fun bkH3_isOpen.measurableSet hE_eq, hS_eq] at hground
  let H1 : BKH3Coordinates → ℝ := fun z => bkH3GradSq (fun x => η x * w x) z
  let H2 : BKH3Coordinates → ℝ := fun z => (η z * w z) * (η z * w z)
  let H3 : BKH3Coordinates → ℝ := fun z => φ z ^ 2 * bkH3GradSq uη z
  let H4 : BKH3Coordinates → ℝ := fun z => w z ^ 2 * bkH3GradSq η z
  have htsupp_fin (z : BKH3Coordinates) (hz : z ∈ bkH3) :
      {g : Γ | bkH3Act g.val z ∈ tsupport η}.Finite := by
    have hfin := bkH3_compact_translates_finite (isCompact_singleton.union hη_comp)
      (union_subset (singleton_subset_iff.mpr hz) hη_sub)
    refine (hfin.preimage Subtype.val_injective.injOn).subset fun g hg => ?_
    exact ⟨h3Level_le q g.property, z, Or.inl rfl, Or.inr hg⟩
  have hmk (F : BKH3Coordinates → ℝ) (hFcd : ContDiffOn ℝ ∞ F bkH3) (hFnn : ∀ z ∈ bkH3, 0 ≤ F z)
      (hFzero : ∀ z ∈ bkH3, z ∉ tsupport η → F z = 0) :
      IntegrableOn (fun z => (∑' g : Γ, F (bkH3Act g.val z)) / z.2 ^ 3) D ∧
      (∫ z in D, (∑' g : Γ, F (bkH3Act g.val z)) / z.2 ^ 3) =
        (bkH3StabMult Γ : ℝ) * ∫ z in bkH3, F z / z.2 ^ 3 := by
    let G : BKH3Coordinates → ℝ := fun z => if z ∈ bkH3 then F z else 0
    have hGsub : tsupport G ⊆ tsupport η := by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
      by_contra hnot
      by_cases hzb : z ∈ bkH3
      · exact hz (by simp [G, hzb, hFzero z hzb hnot])
      · exact hz (by simp [G, hzb])
    have hGcont : Continuous G := by
      rw [continuous_iff_continuousAt]; intro z
      by_cases hzb : z ∈ bkH3
      · exact (hFcd.continuousOn.continuousAt (bkH3_isOpen.mem_nhds hzb)).congr
          (Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hzb) fun x hx => by simp [G, hx])
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h => hzb (hη_sub (hGsub h)))] with x hx
        exact hx.symm
    have hGfin : ∀ z ∈ bkH3, {g : Γ | G (bkH3Act g.val z) ≠ 0}.Finite := fun z hz =>
      (htsupp_fin z hz).subset fun g hg => hGsub (subset_closure hg)
    have hu := bkH3_unfold_integral_nonneg hD hGcont
      (fun z => by dsimp [G]; split_ifs with h; exact hFnn z h; exact le_rfl)
      (hη_comp.of_isClosed_subset (isClosed_tsupport _) hGsub)
      (hGsub.trans hη_sub) hGfin
    have heqD : EqOn (fun z => (∑' g : Γ, G (bkH3Act g.val z)) / z.2 ^ 3)
        (fun z => (∑' g : Γ, F (bkH3Act g.val z)) / z.2 ^ 3) D := by
      intro z hz; dsimp only; congr 1; apply tsum_congr; intro g; simp [G, bkH3Act_mem g.val (hD.2.1 hz)]
    refine ⟨hu.1.congr_fun heqD hD.1, ?_⟩
    rw [← setIntegral_congr_fun hD.1 heqD, hu.2]
    congr 1
    exact setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => by simp [G, hz]
  have hgrad_cd {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3) :
      ContDiffOn ℝ ∞ (bkH3GradSq g) bkH3 :=
    (contDiffOn_snd.pow 2).mul (ContDiffOn.sum fun j _ => (bkH3_contDiffOn_partial j hg).pow 2)
  have hgrad_zero {g : BKH3Coordinates → ℝ} (hg0 : ∀ z, z ∉ tsupport η → g z = 0)
      {z : BKH3Coordinates} (hz : z ∈ bkH3) (hnot : z ∉ tsupport η) : bkH3GradSq g z = 0 := by
    have hev : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with x hx; exact hg0 x hx
    unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
  have h1 := hmk H1 (hgrad_cd (hη_cd.mul hw)) (fun z _ => bkH3GradSq_nonneg _ _)
    (fun z hz hnot => hgrad_zero (fun x hx => by simp [notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds]) hz hnot)
  have h2 := hmk H2 ((hη_cd.mul hw).mul (hη_cd.mul hw)) (fun z _ => mul_self_nonneg _)
    (fun z _ hnot => by simp [H2, notMem_tsupport_iff_eventuallyEq.mp hnot |>.self_of_nhds])
  have h3 := hmk H3 ((hφ.pow 2).mul (hgrad_cd huη_cd))
    (fun z _ => mul_nonneg (sq_nonneg _) (bkH3GradSq_nonneg _ _))
    (fun z hz hnot => by
      dsimp [H3]
      rw [hgrad_zero (fun x hx => by simp [uη, notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds]) hz hnot, mul_zero])
  have h4 := hmk H4 ((hw.pow 2).mul (hgrad_cd hη_cd))
    (fun z _ => mul_nonneg (sq_nonneg _) (bkH3GradSq_nonneg _ _))
    (fun z hz hnot => by
      dsimp [H4]
      rw [hgrad_zero (fun x hx => notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds) hz hnot, mul_zero])
  -- Pointwise IMS unfolding identities on D
  have hpwise (z : BKH3Coordinates) (hz : z ∈ D) :
      ((∑' g : Γ, H1 (bkH3Act g.val z)) / z.2 ^ 3 =
          bkH3EnergyDensity w z + (∑' g : Γ, H4 (bkH3Act g.val z)) / z.2 ^ 3) ∧
      ((∑' g : Γ, H2 (bkH3Act g.val z)) / z.2 ^ 3 = w z * w z / z.2 ^ 3) ∧
      ((∑' g : Γ, H3 (bkH3Act g.val z)) / z.2 ^ 3 =
          φ z ^ 2 * bkH3EnergyDensity u z + (∑' g : Γ, H4 (bkH3Act g.val z)) / z.2 ^ 3) := by
    have hzb : z ∈ bkH3 := hD.2.1 hz
    obtain ⟨U, F, hUo, hzU, hUsub, hzero⟩ := hη_loc z hzb
    have hη_g_zero (g : Γ) (hg : g ∉ F) : (fun x => η (bkH3Act g.val x)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hUo.mem_nhds hzU) fun x hx => hzero x hx g hg
    have hcomp_grad (g : Γ) (v : BKH3Coordinates → ℝ) (hv : ContDiffOn ℝ ∞ v bkH3) (hvI : bkH3Invariant Γ v) :
        bkH3GradSq (fun x => η x * v x) (bkH3Act g.val z) =
          bkH3GradSq (fun x => η (bkH3Act g.val x) * v x) z := by
      rw [← bkH3GradSq_comp_act g.val hzb (((hη_cd.mul hv).differentiableOn (by simp) _
        (bkH3Act_mem g.val hzb)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hzb)))]
      have hev : (fun x => η (bkH3Act g.val x) * v (bkH3Act g.val x)) =ᶠ[𝓝 z]
          fun x => η (bkH3Act g.val x) * v x :=
        Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hzb) fun x hx => by dsimp only; rw [hvI g x hx]
      unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq]
    have htsum_eq :
        (∑' g : Γ, H1 (bkH3Act g.val z)) = ∑ g ∈ F, bkH3GradSq (fun x => η (bkH3Act g.val x) * w x) z ∧
        (∑' g : Γ, H2 (bkH3Act g.val z)) = ∑ g ∈ F, (η (bkH3Act g.val z) * w z) ^ 2 ∧
        (∑' g : Γ, H3 (bkH3Act g.val z)) = φ z ^ 2 * ∑ g ∈ F, bkH3GradSq (fun x => η (bkH3Act g.val x) * u x) z ∧
        (∑' g : Γ, H4 (bkH3Act g.val z)) = w z ^ 2 * ∑ g ∈ F, bkH3GradSq (fun x => η (bkH3Act g.val x)) z := by
      have ht1 : (∑' g : Γ, H1 (bkH3Act g.val z)) = ∑ g ∈ F, H1 (bkH3Act g.val z) :=
        tsum_eq_sum fun g hg => by
          dsimp [H1]; rw [hcomp_grad g w hw hwInv]
          have hev : (fun x => η (bkH3Act g.val x) * w x) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
            (hη_g_zero g hg).mono fun x hx => by simp [hx]
          unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      have ht2 : (∑' g : Γ, H2 (bkH3Act g.val z)) = ∑ g ∈ F, H2 (bkH3Act g.val z) :=
        tsum_eq_sum fun g hg => by simp [H2, hzero z hzU g hg]
      have ht3 : (∑' g : Γ, H3 (bkH3Act g.val z)) = ∑ g ∈ F, H3 (bkH3Act g.val z) :=
        tsum_eq_sum fun g hg => by
          dsimp [H3, uη]; rw [hcomp_grad g u hu_cd hu_inv]
          have hev : (fun x => η (bkH3Act g.val x) * u x) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
            (hη_g_zero g hg).mono fun x hx => by simp [hx]
          unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      have ht4 : (∑' g : Γ, H4 (bkH3Act g.val z)) = ∑ g ∈ F, H4 (bkH3Act g.val z) :=
        tsum_eq_sum fun g hg => by
          dsimp [H4]
          rw [← bkH3GradSq_comp_act g.val hzb ((hη_cd.differentiableOn (by simp) _
            (bkH3Act_mem g.val hzb)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hzb)))]
          unfold bkH3GradSq bkH3Partial; rw [(hη_g_zero g hg).fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      refine ⟨ht1.trans (Finset.sum_congr rfl fun g _ => hcomp_grad g w hw hwInv),
        ht2.trans (Finset.sum_congr rfl fun g _ => by dsimp [H2]; rw [hwInv g z hzb]; ring),
        ht3.trans (by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
          dsimp [H3, uη]; rw [hφInv g z hzb, hcomp_grad g u hu_cd hu_inv]),
        ht4.trans (by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
          dsimp [H4]; rw [hwInv g z hzb, ← bkH3GradSq_comp_act g.val hzb
            ((hη_cd.differentiableOn (by simp) _ (bkH3Act_mem g.val hzb)).differentiableAt
              (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hzb)))])⟩
    by_cases hnear : ∃ g : Γ, h3Height (bkH3Act g.val z) ≤ T
    · have hpart : ∀ᶠ x in 𝓝 z, (∑ g ∈ F, η (bkH3Act g.val x) ^ 2) = 1 := by
        filter_upwards [hη_part z hzb hnear, hUo.mem_nhds hzU] with x hx1 hxU
        rw [← hx1, tsum_eq_sum fun g hg => by simp [hzero x hxU g hg]]
      have hηg_diff (g : Γ) (_ : g ∈ F) : DifferentiableAt ℝ (fun x => η (bkH3Act g.val x)) z :=
        ((hη_cd.differentiableOn (by simp) _ (bkH3Act_mem g.val hzb)).differentiableAt
          (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hzb))).comp z (bkH3Act_differentiable g.val hzb)
      have hims_w := bkH3_ims_pointwise hzb
        ((hw.differentiableOn (by simp) z hzb).differentiableAt (bkH3_isOpen.mem_nhds hzb)) hηg_diff hpart
      have hims_u := bkH3_ims_pointwise hzb
        ((hu_cd.differentiableOn (by simp) z hzb).differentiableAt (bkH3_isOpen.mem_nhds hzb)) hηg_diff hpart
      rw [htsum_eq.1, htsum_eq.2.1, htsum_eq.2.2.1, htsum_eq.2.2.2]
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.sum_div, mul_div_assoc, Finset.sum_div]
        simp_rw [← bkH3EnergyDensity_eq_gradSq _ hzb]
        linarith
      · have hpz : (∑ g ∈ F, η (bkH3Act g.val z) ^ 2) = 1 := hpart.self_of_nhds
        have : (∑ g ∈ F, (η (bkH3Act g.val z) * w z) ^ 2) = (∑ g ∈ F, η (bkH3Act g.val z) ^ 2) * w z ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hpz, one_mul, sq]
      · rw [mul_div_assoc, Finset.sum_div, mul_div_assoc, Finset.sum_div]
        simp_rw [← bkH3EnergyDensity_eq_gradSq _ hzb]
        have hφu : φ z ^ 2 * u z ^ 2 = w z ^ 2 := by dsimp [u]; field_simp [(hφPos z hzb).ne']
        linear_combination -φ z ^ 2 * hims_u +
          (∑ g ∈ F, bkH3EnergyDensity (fun x => η (bkH3Act g.val x)) z) * hφu
    · -- Outside the orbit of `{h3Height ≤ T}`, `w` vanishes identically on a neighborhood of `z`
      push Not at hnear
      have hw_ev : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        let r := z.2 / 2
        have hr : 0 < r := half_pos hzb
        let K₀ := Metric.closedBall z r
        have hK₀_sub : K₀ ⊆ bkH3 := fun x hx => by
          have hd : |x.2 - z.2| ≤ r := by
            have : dist x.2 z.2 ≤ dist x z := le_max_right _ _
            rw [Real.dist_eq] at this; exact this.trans (Metric.mem_closedBall.mp hx)
          change 0 < x.2; dsimp [r] at hd; linarith [(abs_le.mp hd).1, show 0 < z.2 from hzb]
        have hfin := bkH3_compact_translates_finite
          ((isCompact_closedBall z r).union (h3Height_sublevel_compact T))
          (union_subset hK₀_sub fun _ h => h.1)
        let F₀ : Finset Γ :=
          (hfin.toFinset.filter (· ∈ (Γ : Set BKH3Spin))).attach.image fun x =>
            ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        have hopen : ∀ g ∈ F₀, ∀ᶠ x in 𝓝 z, T < h3Height (bkH3Act g.val x) := by
          intro g _
          have hcont : ContinuousAt (fun x => h3Height (bkH3Act g.val x)) z :=
            (h3Height_contDiffOn.continuousOn.continuousAt
              (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hzb))).comp
              ((bkH3Act_contDiffOn g.val).continuousOn.continuousAt (bkH3_isOpen.mem_nhds hzb))
          exact hcont.eventually (lt_mem_nhds (hnear g))
        filter_upwards [Metric.ball_mem_nhds z hr, (Filter.eventually_all_finset F₀).mpr hopen] with x hx hxgt
        by_contra hne
        have hxb := Metric.ball_subset_closedBall.trans hK₀_sub hx
        obtain ⟨g, hg⟩ := hsupp x hxb hne
        have hgF₀ : g ∈ F₀ := by
          have hmem : g.val ∈ hfin.toFinset :=
            (Set.Finite.mem_toFinset hfin).mpr ⟨h3Level_le q g.property, x,
              Or.inl (Metric.ball_subset_closedBall hx), Or.inr ⟨bkH3Act_mem g.val hxb, hg⟩⟩
          exact Finset.mem_image.mpr ⟨⟨g.val, Finset.mem_filter.mpr ⟨hmem, g.property⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        linarith [hxgt g hgF₀]
      have hwz : w z = 0 := hw_ev.self_of_nhds
      have hu_ev : u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := hw_ev.mono fun x hx => by simp [u, hx]
      have hEw : bkH3EnergyDensity w z = 0 := by
        unfold bkH3EnergyDensity bkH3Partial; rw [hw_ev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      have hEu : bkH3EnergyDensity u z = 0 := by
        unfold bkH3EnergyDensity bkH3Partial; rw [hu_ev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      have hG1 (g : Γ) : bkH3GradSq (fun x => η (bkH3Act g.val x) * w x) z = 0 := by
        have hev : (fun x => η (bkH3Act g.val x) * w x) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          hw_ev.mono fun x hx => by simp [hx]
        unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      have hG3 (g : Γ) : bkH3GradSq (fun x => η (bkH3Act g.val x) * u x) z = 0 := by
        have hev : (fun x => η (bkH3Act g.val x) * u x) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          hu_ev.mono fun x hx => by simp [hx]
        unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℝ) z).fderiv]; simp
      rw [htsum_eq.1, htsum_eq.2.1, htsum_eq.2.2.1, htsum_eq.2.2.2]
      simp [hwz, hEw, hEu, hG1, hG3]
  have hInt_w : IntegrableOn (bkH3EnergyDensity w) D :=
    (h1.1.sub h4.1).congr_fun (fun z hz => by simp only [Pi.sub_apply]; linarith [(hpwise z hz).1]) hD.1
  have hInt_L2 : IntegrableOn (fun z => w z * w z / z.2 ^ 3) D :=
    h2.1.congr_fun (fun z hz => (hpwise z hz).2.1) hD.1
  have hInt_u : IntegrableOn (fun z => φ z ^ 2 * bkH3EnergyDensity u z) D :=
    (h3.1.sub h4.1).congr_fun (fun z hz => by simp only [Pi.sub_apply]; linarith [(hpwise z hz).2.2]) hD.1
  refine ⟨hInt_u, hInt_w, hInt_L2, ?_⟩
  have hI1 : (∫ z in D, (∑' g : Γ, H1 (bkH3Act g.val z)) / z.2 ^ 3) =
      (∫ z in D, bkH3EnergyDensity w z) +
        (∫ z in D, (∑' g : Γ, H4 (bkH3Act g.val z)) / z.2 ^ 3) := by
    rw [← integral_add hInt_w h4.1]
    exact setIntegral_congr_fun hD.1 fun z hz => (hpwise z hz).1
  have hI2 : (∫ z in D, (∑' g : Γ, H2 (bkH3Act g.val z)) / z.2 ^ 3) =
      bkH3ScalarProduct D w w :=
    setIntegral_congr_fun hD.1 fun z hz => (hpwise z hz).2.1
  have hI3 : (∫ z in D, (∑' g : Γ, H3 (bkH3Act g.val z)) / z.2 ^ 3) =
      (∫ z in D, φ z ^ 2 * bkH3EnergyDensity u z) +
        (∫ z in D, (∑' g : Γ, H4 (bkH3Act g.val z)) / z.2 ^ 3) := by
    rw [← integral_add hInt_u h4.1]
    exact setIntegral_congr_fun hD.1 fun z hz => (hpwise z hz).2.2
  have hB1 : (∫ z in bkH3, H1 z / z.2 ^ 3) = ∫ z in bkH3, bkH3EnergyDensity (fun x => η x * w x) z :=
    setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => (bkH3EnergyDensity_eq_gradSq _ hz).symm
  have hB2 : (∫ z in bkH3, H2 z / z.2 ^ 3) =
      bkH3ScalarProduct bkH3 (fun x => η x * w x) (fun x => η x * w x) := rfl
  have hB3 : (∫ z in bkH3, H3 z / z.2 ^ 3) = ∫ z in bkH3, φ z ^ 2 * bkH3EnergyDensity uη z :=
    setIntegral_congr_fun bkH3_isOpen.measurableSet fun z hz => by
      dsimp [H3]; rw [mul_div_assoc, ← bkH3EnergyDensity_eq_gradSq _ hz]
  have hE1 := h1.2; rw [hI1, hB1] at hE1
  have hE2 := h2.2; rw [hI2, hB2] at hE2
  have hE3 := h3.2; rw [hI3, hB3] at hE3
  linear_combination hE3 - hE1 + e * hE2 - (bkH3StabMult Γ : ℝ) * hground

private theorem bkH3EnergyDensity_mul_le {χ f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hz : z ∈ bkH3) (hχ : DifferentiableAt ℝ χ z) (hf : DifferentiableAt ℝ f z)
    {ε : ℝ} (hε : 0 < ε) :
    bkH3EnergyDensity (fun w => χ w * f w) z ≤
      (1 + ε) * χ z ^ 2 * bkH3EnergyDensity f z +
        (1 + ε⁻¹) * f z ^ 2 * bkH3EnergyDensity χ z := by
  have hy : 0 < z.2 := hz
  have hcoord (j : Fin 3) :
      bkH3Partial j (fun w => χ w * f w) z ^ 2 ≤
        (1 + ε) * χ z ^ 2 * bkH3Partial j f z ^ 2 +
          (1 + ε⁻¹) * f z ^ 2 * bkH3Partial j χ z ^ 2 := by
    have hm : bkH3Partial j (fun w => χ w * f w) z =
        bkH3Partial j χ z * f z + χ z * bkH3Partial j f z := by
      simp only [bkH3Partial, fderiv_fun_mul hχ hf, add_apply,
        smul_apply, smul_eq_mul]; ring
    rw [hm]
    have hsq : 0 ≤ (Real.sqrt ε * (χ z * bkH3Partial j f z) -
        (bkH3Partial j χ z * f z) / Real.sqrt ε) ^ 2 := sq_nonneg _
    have hs : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hid : (Real.sqrt ε * (χ z * bkH3Partial j f z) -
        (bkH3Partial j χ z * f z) / Real.sqrt ε) ^ 2 =
        ε * (χ z * bkH3Partial j f z) ^ 2 -
          2 * (bkH3Partial j χ z * f z) * (χ z * bkH3Partial j f z) +
          ε⁻¹ * (bkH3Partial j χ z * f z) ^ 2 := by
      field_simp [hsne, hε.ne']
      rw [hs]
      ring
    nlinarith
  unfold bkH3EnergyDensity
  calc
    (∑ j, bkH3Partial j (fun w => χ w * f w) z ^ 2) / z.2
        ≤ (∑ j, ((1 + ε) * χ z ^ 2 * bkH3Partial j f z ^ 2 +
            (1 + ε⁻¹) * f z ^ 2 * bkH3Partial j χ z ^ 2)) / z.2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hcoord j) hy.le
    _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
            mul_div_assoc, mul_div_assoc]

/-- Quotient ground-state inequality for all smooth finite-energy quotient test functions
on any measurable fundamental domain `D`, proved via `bkH3Exhaustion` and Fatou's lemma. -/
theorem bkH3_ground_energy_quotient (q : ℕ) [NeZero q]
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {φ f : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup q) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z) {e : ℝ}
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = e * φ z)
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D)
    (hfEn : IntegrableOn (bkH3EnergyDensity f) D) :
    IntegrableOn (fun z => φ z ^ 2 * bkH3EnergyDensity (fun w => f w / φ w) z) D ∧
      (∫ z in D, φ z ^ 2 * bkH3EnergyDensity (fun w => f w / φ w) z) ≤
        (∫ z in D, bkH3EnergyDensity f z) - e * bkH3ScalarProduct D f f := by
  obtain ⟨C, hCpos, hC⟩ := bkH3Exhaustion_energy_le
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hR1 (n : ℕ) : 1 ≤ R n := by dsimp [R]; linarith
  let χ : ℕ → BKH3Coordinates → ℝ := fun n => bkH3Exhaustion (R n)
  let w : ℕ → BKH3Coordinates → ℝ := fun n z => χ n z * f z
  let g : ℕ → BKH3Coordinates → ℝ := fun n z => φ z ^ 2 * bkH3EnergyDensity (fun x => w n x / φ x) z
  let gInf : BKH3Coordinates → ℝ := fun z => φ z ^ 2 * bkH3EnergyDensity (fun x => f x / φ x) z
  have hqstep (n : ℕ) :
      IntegrableOn (g n) D ∧ IntegrableOn (bkH3EnergyDensity (w n)) D ∧
      IntegrableOn (fun z => w n z * w n z / z.2 ^ 3) D ∧
      (∫ z in D, g n z) = (∫ z in D, bkH3EnergyDensity (w n) z) - e * bkH3ScalarProduct D (w n) (w n) := by
    obtain ⟨Tq, _, hTq⟩ := bkH3_support_orbit_level q (Real.exp (18 * R n + bkShiftConst + 1))
    refine bkH3_ground_energy_quotient_compact q hD hφ hφInv hφPos hφEigen
      ((bkH3Exhaustion_contDiffOn (hR1 n)).mul hf)
      (fun γ z hz => by
        dsimp [w, χ]
        rw [bkH3Exhaustion_invariant (R n) ⟨γ.val, h3Level_le q γ.property⟩ z hz, hfInv γ z hz])
      (T := Tq) fun z hz hne => ?_
    have hχne : χ n z ≠ 0 := fun h => hne (by simp [w, h])
    exact hTq z hz (bkH3Exhaustion_support_orbit (hR1 n) hz hχne)
  have hEn_ub (n : ℕ) :
      (∫ z in D, bkH3EnergyDensity (w n) z) ≤
        (1 + (R n)⁻¹) * (∫ z in D, bkH3EnergyDensity f z) +
          (1 + R n) * (C / R n ^ 2) * bkH3ScalarProduct D f f := by
    have hpt : ∀ z ∈ D, bkH3EnergyDensity (w n) z ≤
        (1 + (R n)⁻¹) * bkH3EnergyDensity f z +
          (1 + R n) * (C / R n ^ 2) * (f z * f z / z.2 ^ 3) := by
      intro z hz
      have hzb := hD.2.1 hz
      have hχd : DifferentiableAt ℝ (χ n) z :=
        ((bkH3Exhaustion_contDiffOn (hR1 n)).differentiableOn (by simp) z hzb).differentiableAt
          (bkH3_isOpen.mem_nhds hzb)
      have hfd : DifferentiableAt ℝ f z :=
        (hf.differentiableOn (by simp) z hzb).differentiableAt (bkH3_isOpen.mem_nhds hzb)
      have hle := bkH3EnergyDensity_mul_le hzb hχd hfd (inv_pos.mpr (by linarith [hR1 n] : 0 < R n))
      rw [inv_inv] at hle
      have hb := bkH3Exhaustion_bounds (R n) z
      have hχ2 : χ n z ^ 2 ≤ 1 := by nlinarith
      have h1 : (1 + (R n)⁻¹) * χ n z ^ 2 * bkH3EnergyDensity f z ≤
          (1 + (R n)⁻¹) * bkH3EnergyDensity f z := by
        have hEn_nn := bkH3EnergyDensity_nonneg f hzb
        have hR_nn : 0 ≤ 1 + (R n)⁻¹ := by have := hR1 n; positivity
        rw [mul_assoc, mul_comm (χ n z ^ 2), ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hR_nn hEn_nn) hχ2
      have h2 : (1 + R n) * f z ^ 2 * bkH3EnergyDensity (χ n) z ≤
          (1 + R n) * (C / R n ^ 2) * (f z * f z / z.2 ^ 3) := by
        have hχE := hC (R n) (hR1 n) z hzb
        have hnn : 0 ≤ (1 + R n) * f z ^ 2 := by have := hR1 n; positivity
        calc
          _ ≤ (1 + R n) * f z ^ 2 * ((C / R n ^ 2) * (1 / z.2 ^ 3)) :=
              mul_le_mul_of_nonneg_left hχE hnn
          _ = (1 + R n) * (C / R n ^ 2) * (f z * f z / z.2 ^ 3) := by ring
      linarith
    have hdom : IntegrableOn (fun z =>
        (1 + (R n)⁻¹) * bkH3EnergyDensity f z +
          (1 + R n) * (C / R n ^ 2) * (f z * f z / z.2 ^ 3)) D :=
      (hfEn.const_mul _).add (hfL2.const_mul _)
    calc
      ∫ z in D, bkH3EnergyDensity (w n) z
        ≤ ∫ z in D, ((1 + (R n)⁻¹) * bkH3EnergyDensity f z +
            (1 + R n) * (C / R n ^ 2) * (f z * f z / z.2 ^ 3)) :=
          setIntegral_mono_on (hqstep n).2.1 hdom hD.1 hpt
      _ = _ := by
          rw [integral_add (hfEn.const_mul _) (hfL2.const_mul _),
            integral_const_mul, integral_const_mul]; rfl
  have hL2_lim : Tendsto (fun n => bkH3ScalarProduct D (w n) (w n)) atTop
      (𝓝 (bkH3ScalarProduct D f f)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => f z * f z / z.2 ^ 3) ?_ hfL2 ?_ ?_
    · intro n; exact (hqstep n).2.2.1.1
    · intro n
      filter_upwards [ae_restrict_mem hD.1] with z hz
      have hb := bkH3Exhaustion_bounds (R n) z
      have hnn : 0 ≤ f z * f z / z.2 ^ 3 := div_nonneg (mul_self_nonneg _) (pow_pos (hD.2.1 hz) 3).le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_self_nonneg _) (pow_pos (hD.2.1 hz) 3).le)]
      have heq : w n z * w n z / z.2 ^ 3 = χ n z ^ 2 * (f z * f z / z.2 ^ 3) := by dsimp [w]; ring
      have hχ2 : χ n z ^ 2 ≤ 1 := by dsimp [χ]; nlinarith
      rw [heq]; exact mul_le_of_le_one_left hnn hχ2
    · filter_upwards [ae_restrict_mem hD.1] with z hz
      have hRtop : Tendsto R atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have hχ1 : Tendsto (fun n => χ n z) atTop (𝓝 1) :=
        (bkH3Exhaustion_tendsto_one (hD.2.1 hz)).comp hRtop
      have h1 := ((hχ1.mul_const (f z)).mul (hχ1.mul_const (f z))).div_const (z.2 ^ 3)
      simpa [w] using h1
  have hRHS_lim : Tendsto (fun n =>
      (1 + (R n)⁻¹) * (∫ z in D, bkH3EnergyDensity f z) +
        (1 + R n) * (C / R n ^ 2) * bkH3ScalarProduct D f f -
          e * bkH3ScalarProduct D (w n) (w n)) atTop
      (𝓝 ((∫ z in D, bkH3EnergyDensity f z) - e * bkH3ScalarProduct D f f)) := by
    have hRtop : Tendsto R atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hRtop
    have hterm2 : Tendsto (fun n => (1 + R n) * (C / R n ^ 2)) atTop (𝓝 0) := by
      have heq : (fun n => (1 + R n) * (C / R n ^ 2)) =
          fun n => C * ((R n)⁻¹ ^ 2 + (R n)⁻¹) := by
        funext n
        have hne : R n ≠ 0 := by linarith [hR1 n]
        field_simp [hne]
      rw [heq]
      simpa using (tendsto_const_nhds.mul ((hinv.pow 2).add hinv) :
        Tendsto (fun n => C * ((R n)⁻¹ ^ 2 + (R n)⁻¹)) atTop (𝓝 (C * (0 ^ 2 + 0))))
    have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const
      (∫ z in D, bkH3EnergyDensity f z)).add
      (hterm2.mul_const (bkH3ScalarProduct D f f))).sub
      ((tendsto_const_nhds (x := e)).mul hL2_lim)
    simpa using h1
  have hg_ev (z : BKH3Coordinates) (hz : z ∈ bkH3) : ∀ᶠ n in atTop, g n z = gInf z := by
    have hcont : ContinuousAt h3Height z :=
      h3Height_contDiffOn.continuousOn.continuousAt (bkH3_isOpen.mem_nhds hz)
    let M := h3Height z + 1
    have hMpos : 0 < M := by linarith [h3Height_ge_two hz]
    have hball : ∀ᶠ x in 𝓝 z, h3Height x ≤ M :=
      hcont.eventually (ge_mem_nhds (by dsimp [M]; linarith))
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max 1 (Real.log M)))] with n hn
    have hRn : max 1 (Real.log M) ≤ R n := by
      have : (Nat.ceil (max 1 (Real.log M)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have := Nat.le_ceil (max 1 (Real.log M))
      dsimp [R]; linarith
    have hev : (fun x => w n x / φ x) =ᶠ[𝓝 z] fun x => f x / φ x := by
      filter_upwards [bkH3_isOpen.mem_nhds hz, hball] with x hxb hxh
      have hle : h3Height x ≤ Real.exp (R n) := by
        calc h3Height x ≤ M := hxh
          _ = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
          _ ≤ Real.exp (R n) := Real.exp_le_exp.mpr ((le_max_right _ _).trans hRn)
      simp [w, χ, bkH3Exhaustion_eq_one_of_height (hR1 n) hxb hle]
    dsimp [g, gInf]; unfold bkH3EnergyDensity bkH3Partial; rw [hev.fderiv_eq]
  have hgInf_cont : ContinuousOn gInf D := by
    have hu : ContDiffOn ℝ ∞ (fun x => f x / φ x) bkH3 :=
      hf.div hφ fun z hz => (hφPos z hz).ne'
    have hcd : ContDiffOn ℝ ∞ gInf bkH3 :=
      (hφ.pow 2).mul ((ContDiffOn.sum fun j _ => (bkH3_contDiffOn_partial j hu).pow 2).div
        contDiffOn_snd fun z hz => ne_of_gt hz)
    exact hcd.continuousOn.mono hD.2.1
  have hgInf_meas : AEStronglyMeasurable gInf (volume.restrict D) := hgInf_cont.aestronglyMeasurable hD.1
  have hgn_meas (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (g n z)) (volume.restrict D) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hqstep n).1.1.aemeasurable
  have hfatou : (∫⁻ z in D, ENNReal.ofReal (gInf z)) ≤
      ENNReal.ofReal ((∫ z in D, bkH3EnergyDensity f z) - e * bkH3ScalarProduct D f f) := by
    have hlim_pt : ∀ z ∈ D,
        ENNReal.ofReal (gInf z) = liminf (fun n => ENNReal.ofReal (g n z)) atTop := by
      intro z hz
      have hev : ∀ᶠ n in atTop, ENNReal.ofReal (g n z) = ENNReal.ofReal (gInf z) :=
        (hg_ev z (hD.2.1 hz)).mono fun n hn => by rw [hn]
      exact (tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)).liminf_eq.symm
    have hle1 : (∫⁻ z in D, ENNReal.ofReal (gInf z)) ≤
        liminf (fun n => ∫⁻ z in D, ENNReal.ofReal (g n z)) atTop := by
      calc
        ∫⁻ z in D, ENNReal.ofReal (gInf z)
            = ∫⁻ z in D, liminf (fun n => ENNReal.ofReal (g n z)) atTop :=
              setLIntegral_congr_fun hD.1 hlim_pt
        _ ≤ liminf (fun n => ∫⁻ z in D, ENNReal.ofReal (g n z)) atTop :=
              lintegral_liminf_le' hgn_meas
    refine hle1.trans ?_
    let B : ℕ → ℝ := fun n =>
      (1 + (R n)⁻¹) * (∫ z in D, bkH3EnergyDensity f z) +
        (1 + R n) * (C / R n ^ 2) * bkH3ScalarProduct D f f -
          e * bkH3ScalarProduct D (w n) (w n)
    have hgn_eq (n : ℕ) : (∫⁻ z in D, ENNReal.ofReal (g n z)) ≤ ENNReal.ofReal (B n) := by
      have hnn : ∀ᵐ z ∂volume.restrict D, 0 ≤ g n z := by
        filter_upwards [ae_restrict_mem hD.1] with z hz
        exact mul_nonneg (sq_nonneg _) (bkH3EnergyDensity_nonneg _ (hD.2.1 hz))
      rw [← ofReal_integral_eq_lintegral_ofReal (hqstep n).1 hnn]
      exact ENNReal.ofReal_le_ofReal (by linarith [(hqstep n).2.2.2, hEn_ub n])
    calc
      liminf (fun n => ∫⁻ z in D, ENNReal.ofReal (g n z)) atTop
        ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop :=
            liminf_le_liminf (Eventually.of_forall hgn_eq)
      _ = ENNReal.ofReal ((∫ z in D, bkH3EnergyDensity f z) - e * bkH3ScalarProduct D f f) :=
            (ENNReal.continuous_ofReal.tendsto _ |>.comp hRHS_lim).liminf_eq
  have hgInf_nn : ∀ᵐ z ∂volume.restrict D, 0 ≤ gInf z := by
    filter_upwards [ae_restrict_mem hD.1] with z hz
    exact mul_nonneg (sq_nonneg _) (bkH3EnergyDensity_nonneg _ (hD.2.1 hz))
  have hgInf_int : IntegrableOn gInf D := by
    refine ⟨hgInf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (∫⁻ z in D, ENNReal.ofReal ‖gInf z‖) = ∫⁻ z in D, ENNReal.ofReal (gInf z) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgInf_nn] with z hz; rw [Real.norm_eq_abs, abs_of_nonneg hz]
    rw [hnorm]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hgInf_int, ?_⟩
  have hnn_rhs : 0 ≤ (∫ z in D, bkH3EnergyDensity f z) - e * bkH3ScalarProduct D f f := by
    have h0 : ∀ n : ℕ, 0 ≤ ∫ z in D, g n z := fun n =>
      setIntegral_nonneg hD.1 fun z hz =>
        mul_nonneg (sq_nonneg _) (bkH3EnergyDensity_nonneg _ (hD.2.1 hz))
    exact ge_of_tendsto hRHS_lim (Eventually.of_forall fun n => by linarith [h0 n, (hqstep n).2.2.2, hEn_ub n])
  rw [integral_eq_lintegral_of_nonneg_ae hgInf_nn hgInf_meas]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top |>.mpr hfatou).trans_eq (ENNReal.toReal_ofReal hnn_rhs)

/-- Specialization of `bkH3_ground_energy_quotient` to a level-1 positive ground state
with eigenvalue `δ * (2 - δ)`. -/
theorem bkH3_ground_energy_quotient_eigen (q : ℕ) [NeZero q] (δ : ℝ)
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {φ f : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z)
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D)
    (hfEn : IntegrableOn (bkH3EnergyDensity f) D) :
    IntegrableOn (fun z => φ z ^ 2 * bkH3EnergyDensity (fun w => f w / φ w) z) D ∧
      (∫ z in D, φ z ^ 2 * bkH3EnergyDensity (fun w => f w / φ w) z) ≤
        (∫ z in D, bkH3EnergyDensity f z) - δ * (2 - δ) * bkH3ScalarProduct D f f :=
  bkH3_ground_energy_quotient q hD hφ
    (fun g z hz => hφInv ⟨g.val, h3Level_le q g.property⟩ z hz)
    hφPos hφEigen hf hfInv hfL2 hfEn

/-! ### Section 6: Exact constant-one Hardy inequalities on hyperbolic ends -/

/-- Exact 1D rank-1 cusp Hardy inequality on a finite interval `[y₀, R]` with boundary term. -/
theorem bkH3_cusp_hardy_1d_Icc {y₀ R : ℝ} (hy₀ : 0 < y₀) (hR : y₀ ≤ R)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc y₀ R))
    (hderiv : ∀ y ∈ Ioo y₀ R, HasDerivAt g (g' y) y)
    (hg' : ContinuousOn g' (Icc y₀ R)) :
    (∫ y in y₀..R, g y ^ 2 / y ^ 3) ≤
      (∫ y in y₀..R, g' y ^ 2 / y) + g y₀ ^ 2 / y₀ ^ 2 := by
  have hypos : ∀ y ∈ Icc y₀ R, 0 < y := fun y hy => lt_of_lt_of_le hy₀ hy.1
  let F : ℝ → ℝ := fun y => g y ^ 2 / y ^ 2
  let F' : ℝ → ℝ := fun y => 2 * g y * g' y / y ^ 2 - 2 * g y ^ 2 / y ^ 3
  have hFcont : ContinuousOn F (Icc y₀ R) :=
    (hg.pow 2).div (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (hypos y hy).ne'
  have hFderiv : ∀ y ∈ Ioo y₀ R, HasDerivAt F (F' y) y := by
    intro y hy
    have hp : 0 < y := lt_trans hy₀ hy.1
    have h1 := ((hderiv y hy).pow 2).div (hasDerivAt_pow 2 y) (pow_ne_zero 2 hp.ne')
    convert h1 using 1
    dsimp [F']; field_simp [hp.ne']
  have hF'int : IntervalIntegrable F' volume y₀ R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact (((continuousOn_const.mul hg).mul hg').div (continuousOn_id.pow 2)
      fun y hy => pow_ne_zero 2 (hypos y hy).ne').sub
      ((continuousOn_const.mul (hg.pow 2)).div (continuousOn_id.pow 3)
        fun y hy => pow_ne_zero 3 (hypos y hy).ne')
  have hftc : ∫ y in y₀..R, F' y = F R - F y₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hFcont hFderiv hF'int
  have hsq_int : IntervalIntegrable (fun y => (y * g' y - g y) ^ 2 / y ^ 3) volume y₀ R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR]
    exact (((continuousOn_id.mul hg').sub hg).pow 2).div (continuousOn_id.pow 3)
      fun y hy => pow_ne_zero 3 (hypos y hy).ne'
  have hsq_nn : 0 ≤ ∫ y in y₀..R, (y * g' y - g y) ^ 2 / y ^ 3 :=
    intervalIntegral.integral_nonneg hR fun y hy =>
      div_nonneg (sq_nonneg _) (pow_pos (hypos y hy) 3).le
  have h1_int : IntervalIntegrable (fun y => g' y ^ 2 / y) volume y₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact (hg'.pow 2).div continuousOn_id fun y hy => (hypos y hy).ne'
  have h2_int : IntervalIntegrable (fun y => g y ^ 2 / y ^ 3) volume y₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact (hg.pow 2).div (continuousOn_id.pow 3) fun y hy => pow_ne_zero 3 (hypos y hy).ne'
  have hid : ∫ y in y₀..R, (g' y ^ 2 / y - g y ^ 2 / y ^ 3) =
      (∫ y in y₀..R, (y * g' y - g y) ^ 2 / y ^ 3) + (∫ y in y₀..R, F' y) := by
    rw [← intervalIntegral.integral_add hsq_int hF'int]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hR] at hy
    have hp := (hypos y hy).ne'
    dsimp [F']; field_simp [hp]; ring
  rw [intervalIntegral.integral_sub h1_int h2_int, hftc] at hid
  have hFR : 0 ≤ F R := div_nonneg (sq_nonneg _) (sq_nonneg _)
  dsimp [F] at hid hFR
  linarith

/-- Exact 1D rank-1 cusp Hardy inequality on `(y₀, ∞)` with boundary term `g(y₀)² / y₀²`.
Note that square-integrability of `g / y^(3/2)` is proved automatically from finite energy. -/
theorem bkH3_cusp_hardy_1d_Ioi {y₀ : ℝ} (hy₀ : 0 < y₀) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici y₀))
    (hEn : IntegrableOn (fun y => deriv g y ^ 2 / y) (Ioi y₀)) :
    IntegrableOn (fun y => g y ^ 2 / y ^ 3) (Ioi y₀) ∧
      (∫ y in Ioi y₀, g y ^ 2 / y ^ 3) ≤
        (∫ y in Ioi y₀, deriv g y ^ 2 / y) + g y₀ ^ 2 / y₀ ^ 2 := by
  have hcont : ContinuousOn (fun y => g y ^ 2 / y ^ 3) (Ioi y₀) :=
    (hg.continuousOn.mono Ioi_subset_Ici_self |>.pow 2).div (continuousOn_id.pow 3)
      fun y hy => pow_ne_zero 3 (lt_trans hy₀ hy).ne'
  have hmeas : AEStronglyMeasurable (fun y => g y ^ 2 / y ^ 3) (volume.restrict (Ioi y₀)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hnn : ∀ y ∈ Ioi y₀, 0 ≤ g y ^ 2 / y ^ 3 :=
    fun y hy => div_nonneg (sq_nonneg _) (pow_pos (lt_trans hy₀ hy) 3).le
  have hEn_nn : ∀ y ∈ Ioi y₀, 0 ≤ deriv g y ^ 2 / y :=
    fun y hy => div_nonneg (sq_nonneg _) (lt_trans hy₀ hy).le
  let g' : ℝ → ℝ := derivWithin g (Ici y₀)
  have hg'_cont : ContinuousOn g' (Ici y₀) := hg.continuousOn_derivWithin (uniqueDiffOn_Ici y₀) le_rfl
  let B : ℝ := (∫ y in Ioi y₀, deriv g y ^ 2 / y) + g y₀ ^ 2 / y₀ ^ 2
  have hBnn : 0 ≤ B := add_nonneg (setIntegral_nonneg measurableSet_Ioi hEn_nn) (by positivity)
  have hstep (n : ℕ) :
      (∫⁻ y in Ioc y₀ (y₀ + (n : ℝ) + 1), ENNReal.ofReal (g y ^ 2 / y ^ 3)) ≤ ENNReal.ofReal B := by
    let R := y₀ + (n : ℝ) + 1
    have hR : y₀ ≤ R := by dsimp [R]; linarith
    have hIcc : Icc y₀ R ⊆ Ici y₀ := fun y hy => hy.1
    have hderiv : ∀ y ∈ Ioo y₀ R, HasDerivAt g (g' y) y := by
      intro y hy
      have hd := ((hg.differentiableOn (by simp) y hy.1.le).differentiableAt (Ici_mem_nhds hy.1)).hasDerivAt
      have heq : g' y = deriv g y := derivWithin_of_mem_nhds (Ici_mem_nhds hy.1)
      rwa [heq]
    have hIcc_le := bkH3_cusp_hardy_1d_Icc hy₀ hR (hg.continuousOn.mono hIcc) hderiv (hg'_cont.mono hIcc)
    have h1 : (∫ y in y₀..R, g y ^ 2 / y ^ 3) = ∫ y in Ioc y₀ R, g y ^ 2 / y ^ 3 :=
      intervalIntegral.integral_of_le hR
    have h2 : (∫ y in y₀..R, g' y ^ 2 / y) = ∫ y in Ioc y₀ R, deriv g y ^ 2 / y := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae : ∀ᵐ y ∂volume, y ≠ R := by rw [ae_iff]; simp
      filter_upwards [hae] with y hyR hyIoc
      have heq : g' y = deriv g y := derivWithin_of_mem_nhds (Ici_mem_nhds hyIoc.1)
      rw [heq]
    have hsub : Ioc y₀ R ⊆ Ioi y₀ := Ioc_subset_Ioi_self
    have hmono : (∫ y in Ioc y₀ R, deriv g y ^ 2 / y) ≤ ∫ y in Ioi y₀, deriv g y ^ 2 / y :=
      setIntegral_mono_set hEn
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hEn_nn y hy)
        (Eventually.of_forall hsub)
    have hcont_Icc : ContinuousOn (fun y => g y ^ 2 / y ^ 3) (Icc y₀ R) :=
      ((hg.continuousOn.mono hIcc).pow 2).div (continuousOn_id.pow 3)
        fun y hy => pow_ne_zero 3 (lt_of_lt_of_le hy₀ hy.1).ne'
    have hInt_Ioc : IntegrableOn (fun y => g y ^ 2 / y ^ 3) (Ioc y₀ R) :=
      (hcont_Icc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [h1, h2] at hIcc_le
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_Ioc
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy; exact hnn y (hsub hy))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hUnion : (⋃ n : ℕ, Ioc y₀ (y₀ + (n : ℝ) + 1)) = Ioi y₀ := by
    ext y; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    constructor
    · rintro ⟨n, hy, _⟩; exact hy
    · intro hy; refine ⟨Nat.ceil (y - y₀), hy, ?_⟩
      have := Nat.le_ceil (y - y₀); linarith
  have hlint : (∫⁻ y in Ioi y₀, ENNReal.ofReal (g y ^ 2 / y ^ 3)) ≤ ENNReal.ofReal B := by
    let F : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (Ioc y₀ (y₀ + (n : ℝ) + 1)).indicator fun y => ENNReal.ofReal (g y ^ 2 / y ^ 3)
    have hmono : Monotone F := by
      intro m n hmn y
      by_cases hm : y ∈ Ioc y₀ (y₀ + (m : ℝ) + 1)
      · have hn : y ∈ Ioc y₀ (y₀ + (n : ℝ) + 1) := ⟨hm.1, by
          have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith [hm.2]⟩
        simp [F, hm, hn]
      · simp [F, hm]
    have hsup : ∀ y, (⨆ n, F n y) = (Ioi y₀).indicator (fun y => ENNReal.ofReal (g y ^ 2 / y ^ 3)) y := by
      intro y
      by_cases hy : y ∈ Ioi y₀
      · rw [indicator_of_mem hy]
        obtain ⟨n, hn⟩ := mem_iUnion.mp (hUnion.symm ▸ hy)
        refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le n (by simp [F, hn]))
        by_cases hk : y ∈ Ioc y₀ (y₀ + (k : ℝ) + 1) <;> simp [F, hk]
      · rw [indicator_of_notMem hy]
        refine le_antisymm (iSup_le fun k => ?_) zero_le
        have hnk : y ∉ Ioc y₀ (y₀ + (k : ℝ) + 1) := fun h => hy h.1
        simp [F, hnk]
    have hFmeas (n : ℕ) : AEMeasurable (F n) volume := by
      have : MeasurableSet (Ioc y₀ (y₀ + (n : ℝ) + 1)) := measurableSet_Ioc
      refine (aemeasurable_indicator_iff this).mpr ?_
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable this).aemeasurable
    rw [← lintegral_indicator measurableSet_Ioi]
    calc
      ∫⁻ y, (Ioi y₀).indicator (fun y => ENNReal.ofReal (g y ^ 2 / y ^ 3)) y
        = ∫⁻ y, ⨆ n, F n y := lintegral_congr fun y => (hsup y).symm
      _ = ⨆ n, ∫⁻ y, F n y := lintegral_iSup' hFmeas (Eventually.of_forall fun _ _ _ h => hmono h _)
      _ ≤ ENNReal.ofReal B := iSup_le fun n => by
          rw [lintegral_indicator measurableSet_Ioc]; exact hstep n
  have hInt : IntegrableOn (fun y => g y ^ 2 / y ^ 3) (Ioi y₀) := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (∫⁻ y in Ioi y₀, ENNReal.ofReal ‖g y ^ 2 / y ^ 3‖) =
        ∫⁻ y in Ioi y₀, ENNReal.ofReal (g y ^ 2 / y ^ 3) :=
      setLIntegral_congr_fun measurableSet_Ioi fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn y hy)]
    rw [hnorm]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hnn y hy) hmeas]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top |>.mpr hlint).trans_eq (ENNReal.toReal_ofReal hBnn)

/-- Exact 1D rank-1 cusp Hardy inequality on `(y₀, ∞)` with Dirichlet condition `g(y₀) = 0`. -/
theorem bkH3_cusp_hardy_1d_Ioi_zero {y₀ : ℝ} (hy₀ : 0 < y₀) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici y₀)) (hzero : g y₀ = 0)
    (hEn : IntegrableOn (fun y => deriv g y ^ 2 / y) (Ioi y₀)) :
    IntegrableOn (fun y => g y ^ 2 / y ^ 3) (Ioi y₀) ∧
      (∫ y in Ioi y₀, g y ^ 2 / y ^ 3) ≤ ∫ y in Ioi y₀, deriv g y ^ 2 / y := by
  have h := bkH3_cusp_hardy_1d_Ioi hy₀ hg hEn
  simpa [hzero] using h

/-- Rank-1 cusp Hardy inequality lifted to `S × (y₀, ∞) ⊆ bkH3`. -/
theorem bkH3_cusp_hardy {y₀ : ℝ} (hy₀ : 0 < y₀) {S : Set ℂ} (hS : MeasurableSet S)
    {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3)
    (hzero : ∀ w ∈ S, f (w, y₀) = 0)
    (hEn : IntegrableOn (bkH3EnergyDensity f) (S ×ˢ Ioi y₀)) :
    IntegrableOn (fun z => f z ^ 2 / z.2 ^ 3) (S ×ˢ Ioi y₀) ∧
      (∫ z in S ×ˢ Ioi y₀, f z ^ 2 / z.2 ^ 3) ≤ ∫ z in S ×ˢ Ioi y₀, bkH3EnergyDensity f z := by
  have hsub : S ×ˢ Ioi y₀ ⊆ bkH3 := fun z hz => lt_trans hy₀ hz.2
  have hmeas_L2 : AEStronglyMeasurable (fun z : BKH3Coordinates => f z ^ 2 / z.2 ^ 3)
      (volume.restrict (S ×ˢ Ioi y₀)) :=
    ((hf.continuousOn.mono hsub |>.pow 2).div (continuousOn_snd.pow 3)
      fun z hz => pow_ne_zero 3 (hsub hz).ne').aestronglyMeasurable (hS.prod measurableSet_Ioi)
  have hslice_deriv (w : ℂ) (y : ℝ) (hy : 0 < y) :
      deriv (fun t => f (w, t)) y = bkH3Partial 2 f (w, y) := by
    have hfd : DifferentiableAt ℝ f (w, y) :=
      (hf.differentiableOn (by simp) (w, y) hy).differentiableAt (bkH3_isOpen.mem_nhds hy)
    have hd : HasDerivAt (fun t : ℝ => (w, t)) (0, 1) y :=
      (hasDerivAt_const y w).prodMk (hasDerivAt_id y)
    have hc := hfd.hasFDerivAt.comp_hasDerivAt y hd
    exact hc.deriv
  have hslice_le (w : ℂ) (y : ℝ) (hy : 0 < y) :
      deriv (fun t => f (w, t)) y ^ 2 / y ≤ bkH3EnergyDensity f (w, y) := by
    rw [hslice_deriv w y hy]
    unfold bkH3EnergyDensity
    exact div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun j _ => sq_nonneg (bkH3Partial j f (w, y))) (Finset.mem_univ 2)) hy.le
  have hEn_prod : Integrable (bkH3EnergyDensity f) ((volume.restrict S).prod (volume.restrict (Ioi y₀))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hslice_int : ∀ᵐ w ∂volume.restrict S,
      IntegrableOn (bkH3EnergyDensity f ∘ Prod.mk w) (Ioi y₀) := hEn_prod.prod_right_ae
  have h1d (w : ℂ) (hwS : w ∈ S) (hwE : IntegrableOn (bkH3EnergyDensity f ∘ Prod.mk w) (Ioi y₀)) :
      IntegrableOn (fun y => f (w, y) ^ 2 / y ^ 3) (Ioi y₀) ∧
        (∫ y in Ioi y₀, f (w, y) ^ 2 / y ^ 3) ≤ ∫ y in Ioi y₀, bkH3EnergyDensity f (w, y) := by
    have hcd : ContDiffOn ℝ 1 (fun t => f (w, t)) (Ici y₀) :=
      (hf.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun t ht => lt_of_lt_of_le hy₀ ht
    have hder_int : IntegrableOn (fun y => deriv (fun t => f (w, t)) y ^ 2 / y) (Ioi y₀) := by
      refine hwE.mono' ?_ ?_
      · have hcont : ContinuousOn (fun y => bkH3Partial 2 f (w, y) ^ 2 / y) (Ioi y₀) :=
          (((bkH3_contDiffOn_partial 2 hf).continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun y hy => lt_trans hy₀ hy).pow 2).div
            continuousOn_id fun y hy => (lt_trans hy₀ hy).ne'
        refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        rw [hslice_deriv w y (lt_trans hy₀ hy)]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hypos := lt_trans hy₀ hy
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hypos.le)]
        exact hslice_le w y hypos
    have hH := bkH3_cusp_hardy_1d_Ioi_zero hy₀ hcd (hzero w hwS) hder_int
    refine ⟨hH.1, hH.2.trans (setIntegral_mono_on hder_int hwE measurableSet_Ioi
      fun y hy => hslice_le w y (lt_trans hy₀ hy))⟩
  have hlint : (∫⁻ z in S ×ˢ Ioi y₀, ENNReal.ofReal (f z ^ 2 / z.2 ^ 3)) ≤
      ∫⁻ z in S ×ˢ Ioi y₀, ENNReal.ofReal (bkH3EnergyDensity f z) := by
    have hmeas_L2_prod : AEMeasurable (fun z : BKH3Coordinates => ENNReal.ofReal (f z ^ 2 / z.2 ^ 3))
        ((volume.restrict S).prod (volume.restrict (Ioi y₀))) := by
      refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
      have := hmeas_L2.aemeasurable
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at this
    have hmeas_En_prod : AEMeasurable (fun z : BKH3Coordinates => ENNReal.ofReal (bkH3EnergyDensity f z))
        ((volume.restrict S).prod (volume.restrict (Ioi y₀))) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hEn_prod.1.aemeasurable
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hmeas_L2_prod, lintegral_prod _ hmeas_En_prod]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hS, hslice_int] with w hwS hwE
    have h := h1d w hwS hwE
    have hwE' : IntegrableOn (fun y => bkH3EnergyDensity f (w, y)) (Ioi y₀) := hwE
    rw [← ofReal_integral_eq_lintegral_ofReal h.1
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
              exact div_nonneg (sq_nonneg _) (pow_pos (lt_trans hy₀ hy) 3).le),
        ← ofReal_integral_eq_lintegral_ofReal hwE'
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
              exact bkH3EnergyDensity_nonneg f (lt_trans hy₀ hy))]
    exact ENNReal.ofReal_le_ofReal h.2
  have hEn_lt : (∫⁻ z in S ×ˢ Ioi y₀, ENNReal.ofReal (bkH3EnergyDensity f z)) < ⊤ := by
    have := hEn.2; rw [hasFiniteIntegral_iff_norm] at this
    refine lt_of_le_of_lt (le_of_eq ?_) this
    refine setLIntegral_congr_fun (hS.prod measurableSet_Ioi) fun z hz => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (bkH3EnergyDensity_nonneg f (hsub hz))]
  have hInt : IntegrableOn (fun z => f z ^ 2 / z.2 ^ 3) (S ×ˢ Ioi y₀) := by
    refine ⟨hmeas_L2, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (∫⁻ z in S ×ˢ Ioi y₀, ENNReal.ofReal ‖f z ^ 2 / z.2 ^ 3‖) =
        ∫⁻ z in S ×ˢ Ioi y₀, ENNReal.ofReal (f z ^ 2 / z.2 ^ 3) :=
      setLIntegral_congr_fun (hS.prod measurableSet_Ioi) fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (pow_pos (hsub hz) 3).le)]
    rw [hnorm]; exact lt_of_le_of_lt hlint hEn_lt
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem (hS.prod measurableSet_Ioi)] with z hz
            exact div_nonneg (sq_nonneg _) (pow_pos (hsub hz) 3).le) hmeas_L2,
      integral_eq_lintegral_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem (hS.prod measurableSet_Ioi)] with z hz
            exact bkH3EnergyDensity_nonneg f (hsub hz)) hEn.1]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hlint hEn_lt).ne hEn_lt.ne).mpr hlint

/-- Exact 1D hyperbolic funnel Hardy inequality on `[t₀, R]` with boundary terms. -/
theorem bkH3_funnel_hardy_1d_Icc {t₀ R : ℝ} (hR : t₀ ≤ R)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ R))
    (hderiv : ∀ t ∈ Ioo t₀ R, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc t₀ R)) :
    (∫ t in t₀..R, g t ^ 2 * Real.cosh t ^ 2) ≤
      (∫ t in t₀..R, g' t ^ 2 * Real.cosh t ^ 2) +
        g R ^ 2 * Real.cosh R * Real.sinh R - g t₀ ^ 2 * Real.cosh t₀ * Real.sinh t₀ := by
  let F : ℝ → ℝ := fun t => g t ^ 2 * Real.cosh t * Real.sinh t
  let F' : ℝ → ℝ := fun t =>
    2 * g t * g' t * Real.cosh t * Real.sinh t +
      g t ^ 2 * (Real.sinh t ^ 2 + Real.cosh t ^ 2)
  have hFcont : ContinuousOn F (Icc t₀ R) :=
    ((hg.pow 2).mul Real.continuous_cosh.continuousOn).mul Real.continuous_sinh.continuousOn
  have hFderiv : ∀ t ∈ Ioo t₀ R, HasDerivAt F (F' t) t := by
    intro t ht
    have h1 := (((hderiv t ht).pow 2).mul (Real.hasDerivAt_cosh t)).mul (Real.hasDerivAt_sinh t)
    convert h1 using 1; dsimp [F']; ring
  have hF'int : IntervalIntegrable F' volume t₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact ((((continuousOn_const.mul hg).mul hg').mul Real.continuous_cosh.continuousOn).mul
      Real.continuous_sinh.continuousOn).add
      ((hg.pow 2).mul ((Real.continuous_sinh.continuousOn.pow 2).add
        (Real.continuous_cosh.continuousOn.pow 2)))
  have hftc : ∫ t in t₀..R, F' t = F R - F t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hFcont hFderiv hF'int
  have hsq_int : IntervalIntegrable (fun t => (g' t * Real.cosh t + g t * Real.sinh t) ^ 2) volume t₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact ((hg'.mul Real.continuous_cosh.continuousOn).add
      (hg.mul Real.continuous_sinh.continuousOn)).pow 2
  have hsq_nn : 0 ≤ ∫ t in t₀..R, (g' t * Real.cosh t + g t * Real.sinh t) ^ 2 :=
    intervalIntegral.integral_nonneg hR fun t _ => sq_nonneg _
  have h1_int : IntervalIntegrable (fun t => g' t ^ 2 * Real.cosh t ^ 2) volume t₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact (hg'.pow 2).mul (Real.continuous_cosh.continuousOn.pow 2)
  have h2_int : IntervalIntegrable (fun t => g t ^ 2 * Real.cosh t ^ 2) volume t₀ R := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hR]
    exact (hg.pow 2).mul (Real.continuous_cosh.continuousOn.pow 2)
  have hid : ∫ t in t₀..R, (g' t ^ 2 * Real.cosh t ^ 2 - g t ^ 2 * Real.cosh t ^ 2) =
      (∫ t in t₀..R, (g' t * Real.cosh t + g t * Real.sinh t) ^ 2) - (∫ t in t₀..R, F' t) := by
    rw [← intervalIntegral.integral_sub hsq_int hF'int]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [F']; ring
  rw [intervalIntegral.integral_sub h1_int h2_int, hftc] at hid
  dsimp [F] at hid
  linarith

/-- Exact 1D hyperbolic funnel Hardy inequality on `(t₀, ∞)` with boundary term
`- g(t₀)² cosh t₀ sinh t₀`. -/
theorem bkH3_funnel_hardy_1d_Ioi {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici t₀))
    (hL2 : IntegrableOn (fun t => g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀))
    (hEn : IntegrableOn (fun t => deriv g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀)) :
    (∫ t in Ioi t₀, g t ^ 2 * Real.cosh t ^ 2) ≤
      (∫ t in Ioi t₀, deriv g t ^ 2 * Real.cosh t ^ 2) -
        g t₀ ^ 2 * Real.cosh t₀ * Real.sinh t₀ := by
  let g' : ℝ → ℝ := derivWithin g (Ici t₀)
  have hg'_cont : ContinuousOn g' (Ici t₀) := hg.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl
  have hexists_small : ∀ (M : ℝ) (ε : ℝ), max t₀ 0 ≤ M → 0 < ε →
      ∃ R : ℝ, M ≤ R ∧ g R ^ 2 * Real.cosh R ^ 2 ≤ ε := by
    intro M ε hM hε
    by_contra hall
    push Not at hall
    have hsub : Ioi M ⊆ Ioi t₀ := Ioi_subset_Ioi ((le_max_left _ _).trans hM)
    have hlt : (∫⁻ t in Ioi M, ENNReal.ofReal ε) < ⊤ := by
      have hfin := (hL2.mono_set hsub).2
      rw [hasFiniteIntegral_iff_norm] at hfin
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hgt := (hall t ht.le).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal hgt
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hlt
    exact lt_irrefl _ hlt
  have hM_le (M : ℝ) (hM : max t₀ 0 ≤ M) :
      (∫ t in Ioc t₀ M, g t ^ 2 * Real.cosh t ^ 2) ≤
        (∫ t in Ioi t₀, deriv g t ^ 2 * Real.cosh t ^ 2) -
          g t₀ ^ 2 * Real.cosh t₀ * Real.sinh t₀ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R, hMR, hRsm⟩ := hexists_small M ε hM hε
    have htR : t₀ ≤ R := (le_max_left _ _).trans (hM.trans hMR)
    have hR0 : 0 ≤ R := (le_max_right _ _).trans (hM.trans hMR)
    have hIcc : Icc t₀ R ⊆ Ici t₀ := fun t ht => ht.1
    have hderiv : ∀ t ∈ Ioo t₀ R, HasDerivAt g (g' t) t := by
      intro t ht
      have hd := ((hg.differentiableOn (by simp) t ht.1.le).differentiableAt (Ici_mem_nhds ht.1)).hasDerivAt
      rwa [show g' t = deriv g t from derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
    have hIcc_le := bkH3_funnel_hardy_1d_Icc htR (hg.continuousOn.mono hIcc) hderiv (hg'_cont.mono hIcc)
    have h1 : (∫ t in t₀..R, g t ^ 2 * Real.cosh t ^ 2) = ∫ t in Ioc t₀ R, g t ^ 2 * Real.cosh t ^ 2 :=
      intervalIntegral.integral_of_le htR
    have h2 : (∫ t in t₀..R, g' t ^ 2 * Real.cosh t ^ 2) = ∫ t in Ioc t₀ R, deriv g t ^ 2 * Real.cosh t ^ 2 := by
      rw [intervalIntegral.integral_of_le htR]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ R} = 0)] with t htR' htIoc
      rw [show g' t = deriv g t from derivWithin_of_mem_nhds (Ici_mem_nhds htIoc.1)]
    rw [h1, h2] at hIcc_le
    have hmonoL : (∫ t in Ioc t₀ M, g t ^ 2 * Real.cosh t ^ 2) ≤
        ∫ t in Ioc t₀ R, g t ^ 2 * Real.cosh t ^ 2 :=
      setIntegral_mono_set (hL2.mono_set Ioc_subset_Ioi_self)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall (Ioc_subset_Ioc_right hMR))
    have hmonoR : (∫ t in Ioc t₀ R, deriv g t ^ 2 * Real.cosh t ^ 2) ≤
        ∫ t in Ioi t₀, deriv g t ^ 2 * Real.cosh t ^ 2 :=
      setIntegral_mono_set hEn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self)
    have hbdR : g R ^ 2 * Real.cosh R * Real.sinh R ≤ ε := by
      have hsh : Real.sinh R ≤ Real.cosh R := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-R)]
      have h1 : g R ^ 2 * Real.cosh R * Real.sinh R ≤ g R ^ 2 * Real.cosh R ^ 2 := by
        rw [sq (Real.cosh R), ← mul_assoc]; exact mul_le_mul_of_nonneg_left hsh (by positivity)
      exact h1.trans hRsm
    linarith
  have htend : Tendsto (fun M => ∫ t in Ioc t₀ M, g t ^ 2 * Real.cosh t ^ 2) atTop
      (𝓝 (∫ t in Ioi t₀, g t ^ 2 * Real.cosh t ^ 2)) := by
    have h := intervalIntegral_tendsto_integral_Ioi t₀ hL2 tendsto_id
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with M hM
    exact intervalIntegral.integral_of_le hM
  exact le_of_tendsto htend (by
    filter_upwards [Filter.eventually_ge_atTop (max t₀ 0)] with M hM; exact hM_le M hM)

/-- Exact 1D hyperbolic funnel Hardy inequality on `(t₀, ∞)` with Dirichlet condition `g(t₀) = 0`. -/
theorem bkH3_funnel_hardy_1d_Ioi_zero {t₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici t₀)) (hzero : g t₀ = 0)
    (hL2 : IntegrableOn (fun t => g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀))
    (hEn : IntegrableOn (fun t => deriv g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀)) :
    (∫ t in Ioi t₀, g t ^ 2 * Real.cosh t ^ 2) ≤
      ∫ t in Ioi t₀, deriv g t ^ 2 * Real.cosh t ^ 2 := by
  simpa [hzero] using bkH3_funnel_hardy_1d_Ioi hg hL2 hEn

/-- Exact 1D hyperbolic funnel Hardy inequality on `(t₀, ∞)` for `0 ≤ t₀` (no boundary
vanishing required since `cosh t₀ sinh t₀ ≥ 0`). -/
theorem bkH3_funnel_hardy_1d_Ioi_nonneg {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Ici t₀))
    (hL2 : IntegrableOn (fun t => g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀))
    (hEn : IntegrableOn (fun t => deriv g t ^ 2 * Real.cosh t ^ 2) (Ioi t₀)) :
    (∫ t in Ioi t₀, g t ^ 2 * Real.cosh t ^ 2) ≤
      ∫ t in Ioi t₀, deriv g t ^ 2 * Real.cosh t ^ 2 := by
  have h := bkH3_funnel_hardy_1d_Ioi hg hL2 hEn
  have hsh : 0 ≤ Real.sinh t₀ := Real.sinh_nonneg_iff.mpr ht₀
  have hch : 0 < Real.cosh t₀ := Real.cosh_pos t₀
  have hbd : 0 ≤ g t₀ ^ 2 * Real.cosh t₀ * Real.sinh t₀ := by positivity
  linarith

/-- Product-space hyperbolic funnel Hardy inequality in Fermi coordinates `S × (t₀, ∞)`. -/
theorem bkH3_funnel_hardy_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {S : Set Ω} (hS : MeasurableSet S) {t₀ : ℝ} {f : Ω × ℝ → ℝ}
    (hf : ∀ x ∈ S, ContDiffOn ℝ 1 (fun t => f (x, t)) (Ici t₀))
    (hzero : ∀ x ∈ S, f (x, t₀) = 0 ∨ 0 ≤ t₀)
    (hL2 : IntegrableOn (fun p : Ω × ℝ => f p ^ 2 * Real.cosh p.2 ^ 2) (S ×ˢ Ioi t₀)
      (μ.prod volume))
    (hEn : IntegrableOn (fun p : Ω × ℝ =>
        deriv (fun t => f (p.1, t)) p.2 ^ 2 * Real.cosh p.2 ^ 2) (S ×ˢ Ioi t₀)
      (μ.prod volume)) :
    (∫ p in S ×ˢ Ioi t₀, f p ^ 2 * Real.cosh p.2 ^ 2 ∂(μ.prod volume)) ≤
      ∫ p in S ×ˢ Ioi t₀,
        deriv (fun t => f (p.1, t)) p.2 ^ 2 * Real.cosh p.2 ^ 2 ∂(μ.prod volume) := by
  have hL2p : Integrable (fun p : Ω × ℝ => f p ^ 2 * Real.cosh p.2 ^ 2)
      ((μ.restrict S).prod (volume.restrict (Ioi t₀))) := by rwa [Measure.prod_restrict]
  have hEnp : Integrable (fun p : Ω × ℝ =>
      deriv (fun t => f (p.1, t)) p.2 ^ 2 * Real.cosh p.2 ^ 2)
      ((μ.restrict S).prod (volume.restrict (Ioi t₀))) := by rwa [Measure.prod_restrict]
  rw [← Measure.prod_restrict, integral_prod _ hL2p, integral_prod _ hEnp]
  refine integral_mono_ae hL2p.integral_prod_left hEnp.integral_prod_left ?_
  filter_upwards [ae_restrict_mem hS, hL2p.prod_right_ae, hEnp.prod_right_ae] with x hxS hxL hxE
  rcases hzero x hxS with hz | ht
  · exact bkH3_funnel_hardy_1d_Ioi_zero (hf x hxS) hz hxL hxE
  · exact bkH3_funnel_hardy_1d_Ioi_nonneg ht (hf x hxS) hxL hxE

end Kontorovich.ApollonianLocalGlobal
