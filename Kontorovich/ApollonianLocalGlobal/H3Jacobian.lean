module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Tactic.FieldSimp

/-! The Euclidean Jacobian of the upper half-space action. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix Topology
open Filter

theorem bkH3Act_differentiable (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    DifferentiableAt ℝ (bkH3Act g) z := by
  have hd := (bkH3_denom_pos g hz).ne'
  have hc := Complex.ofReal_ne_zero.mpr hd
  have dr : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦ (w.2 : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z differentiableAt_snd
  have dbb : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
      g 1 0 * w.1 + g 1 1) z := by fun_prop
  have dd : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
      ‖g 1 0 * w.1 + g 1 1‖^2 + ‖g 1 0‖^2 * w.2^2) z :=
    (dbb.norm_sq ℂ).add ((differentiableAt_snd.pow 2).const_mul _)
  have dc := Complex.ofRealCLM.differentiableAt.comp z dd
  unfold bkH3Act
  simp only [div_eq_mul_inv]
  refine DifferentiableAt.prodMk ?_ ?_
  · refine DifferentiableAt.mul ?_ (dc.inv hc)
    simp only [Complex.star_def]
    have db : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
        (starRingEnd ℂ) (g 1 0 * w.1 + g 1 1)) z :=
      Complex.conjCLE.differentiableAt.comp z dbb
    exact (((differentiableAt_fst.const_mul (g 0 0)).add_const (g 0 1)).mul db).add
      ((dr.pow 2).const_mul _)
  · exact differentiableAt_snd.mul (dd.inv hd)

private def jacUpper (a b : ℂ) (ha : a ≠ 0) : BKH3Spin :=
  Matrix.SpecialLinearGroup.mk !![a, b; 0, a⁻¹] (by simp [Matrix.det_fin_two, ha])

private def jacInversion : BKH3Spin :=
  Matrix.SpecialLinearGroup.mk !![0, -1; 1, 0] (by simp [Matrix.det_fin_two])

private theorem jacUpper_apply (a b : ℂ) (ha : a ≠ 0) (z : BKH3Coordinates) :
    bkH3Act (jacUpper a b ha) z = (a ^ 2 * z.1 + a * b, ‖a‖ ^ 2 * z.2) := by
  have hs : star (a⁻¹ : ℂ) ≠ 0 := by simpa using inv_ne_zero ha
  have hnorm : ((‖(a⁻¹ : ℂ)‖ ^ 2 : ℝ) : ℂ) = a⁻¹ * star a⁻¹ := by
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  apply Prod.ext
  · change ((a * z.1 + b) * star (0 * z.1 + a⁻¹) +
      a * star 0 * (z.2 : ℂ)^2) / ((‖0 * z.1 + a⁻¹‖^2 + ‖(0 : ℂ)‖^2*z.2^2 : ℝ) : ℂ) =
        a ^ 2 * z.1 + a * b
    simp only [zero_mul, zero_add, star_zero, mul_zero, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [hnorm, mul_comm (a⁻¹) (star a⁻¹), ← div_div,
      mul_div_cancel_right₀ _ hs, div_inv_eq_mul]
    ring
  · change z.2 / (‖0 * z.1 + a⁻¹‖^2 + ‖(0 : ℂ)‖^2*z.2^2) = ‖a‖ ^ 2 * z.2
    simp [norm_inv, div_eq_mul_inv, mul_comm, inv_pow]

private theorem jacMul_det (a : ℂ) : (ContinuousLinearMap.mul ℝ ℂ a).det = ‖a‖ ^ 2 := by
  change ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ).toLinearMap).det = ‖a‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]

private theorem jacUpper_det (a b : ℂ) (ha : a ≠ 0) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    |(fderiv ℝ (bkH3Act (jacUpper a b ha)) z).det| = ((bkH3Act (jacUpper a b ha) z).2 / z.2)^3 := by
  let A := (ContinuousLinearMap.mul ℝ ℂ (a ^ 2)).prodMap
    (ContinuousLinearMap.mul ℝ ℝ (‖a‖ ^ 2))
  have hf : bkH3Act (jacUpper a b ha) = fun w => A w + (a * b, 0) := by
    funext w
    rw [jacUpper_apply]
    change (a ^ 2 * w.1 + a * b, ‖a‖ ^ 2 * w.2) =
      (a ^ 2 * w.1 + a * b, ‖a‖ ^ 2 * w.2 + 0)
    rw [add_zero]
  have hD : fderiv ℝ (bkH3Act (jacUpper a b ha)) z = A := by
    rw [hf]
    exact (A.hasFDerivAt.add_const _).fderiv
  rw [hD, jacUpper_apply]
  change |((ContinuousLinearMap.mul ℝ ℂ (a^2)).prodMap
    (ContinuousLinearMap.mul ℝ ℝ (‖a‖^2))).toLinearMap.det| = (‖a‖^2 * z.2 / z.2)^3
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap]
  change |(ContinuousLinearMap.mul ℝ ℂ (a^2)).det *
    (ContinuousLinearMap.mul ℝ ℝ (‖a‖^2)).toLinearMap.det| = _
  rw [jacMul_det, norm_pow, LinearMap.det_ring]
  change |(‖a‖ ^ 2)^2 * (‖a‖ ^ 2 * 1)| = _
  rw [mul_one, mul_div_cancel_right₀ _ (show (0 : ℝ) < z.2 from hz).ne', abs_of_nonneg (by positivity)]
  ring

private def jacSq (z : BKH3Coordinates) : ℝ := z.1.re ^ 2 + z.1.im ^ 2 + z.2 ^ 2

private def jacB (z : BKH3Coordinates) : BKH3Coordinates →L[ℝ] ℝ :=
  z.1.re • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
    z.1.im • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
    z.2 • ContinuousLinearMap.snd ℝ ℂ ℝ

private def jacFlip : BKH3Coordinates →L[ℝ] BKH3Coordinates :=
  (-Complex.conjCLE.toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ ℝ)

private theorem jacInversion_apply (z : BKH3Coordinates) :
    bkH3Act jacInversion z = jacFlip ((jacSq z)⁻¹ • z) := by
  have hQ : jacSq z = ‖z.1‖ ^ 2 + z.2 ^ 2 := by
    rw [jacSq, Complex.sq_norm, Complex.normSq_apply]
    ring
  change (((0 * z.1 + -1) * star (1 * z.1 + 0) +
      0 * star 1 * (z.2 : ℂ)^2) / ((‖1 * z.1 + 0‖^2 + ‖(1 : ℂ)‖^2*z.2^2 : ℝ) : ℂ),
        z.2 / (‖1 * z.1 + 0‖^2 + ‖(1 : ℂ)‖^2*z.2^2)) =
    (-(starRingEnd ℂ) ((jacSq z)⁻¹ • z.1), (jacSq z)⁻¹ * z.2)
  simp [hQ, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem jacSq_deriv (z : BKH3Coordinates) : HasFDerivAt jacSq ((2 : ℝ) • jacB z) z := by
  let L := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let M := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let V := ContinuousLinearMap.snd ℝ ℂ ℝ
  have h := ((L.hasFDerivAt (x := z)).pow 2).add ((M.hasFDerivAt (x := z)).pow 2)
  have he := h.add ((V.hasFDerivAt (x := z)).pow 2)
  convert he using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro x
    simp [jacB, L, M, V, nsmul_eq_mul]
    ring

private theorem jacAbsDet_involutive (R : BKH3Coordinates →L[ℝ] BKH3Coordinates)
    (hR : R.comp R = ContinuousLinearMap.id ℝ BKH3Coordinates) : |R.det| = 1 := by
  have h : R.det * R.det = 1 := by
    rw [← LinearMap.det_comp]
    exact (congrArg ContinuousLinearMap.det hR).trans LinearMap.det_id
  have hsq : |R.det| * |R.det| = 1 := by rw [← abs_mul, h, abs_one]
  have hprod : (|R.det| - 1) * (|R.det| + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hh | hh
  · linarith
  · linarith [abs_nonneg R.det]

private theorem jacInversion_det {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    |(fderiv ℝ (bkH3Act jacInversion) z).det| = ((bkH3Act jacInversion z).2 / z.2)^3 := by
  let q := jacSq z
  have ht : 0 < z.2 := hz
  have hq : 0 < q := by
    dsimp [q, jacSq]
    positivity
  let R := ContinuousLinearMap.id ℝ BKH3Coordinates - ((2 / q) • jacB z).smulRight z
  have hB : jacB z z = q := by
    simp [jacB, q, jacSq]
    ring
  have hRx (x : BKH3Coordinates) : R x = x - ((2 / q) * jacB z x) • z := rfl
  have hBR (x : BKH3Coordinates) : jacB z (R x) = -jacB z x := by
    rw [hRx, map_sub, map_smul, hB, smul_eq_mul]
    field_simp
    ring
  have hR : R.comp R = ContinuousLinearMap.id ℝ BKH3Coordinates := by
    apply ContinuousLinearMap.ext
    intro x
    change R (R x) = x
    rw [hRx (R x), hBR, hRx, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hi : HasFDerivAt (fun x => (jacSq x)⁻¹) ((-(q ^ 2)⁻¹ * 2) • jacB z) z := by
    have H := (hasDerivAt_inv hq.ne').comp_hasFDerivAt z (jacSq_deriv z)
    convert H using 1
    · rfl
    · rw [smul_smul]
  have hd : HasFDerivAt (fun x => (jacSq x)⁻¹ • x) (q⁻¹ • R) z := by
    have hmap : q⁻¹ • R = q⁻¹ • ContinuousLinearMap.id ℝ BKH3Coordinates +
        (((-(q ^ 2)⁻¹ * 2) • jacB z).smulRight z) := by
      apply ContinuousLinearMap.ext
      intro x
      change q⁻¹ • R x = q⁻¹ • x + ((-(q ^ 2)⁻¹ * 2) * jacB z x) • z
      rw [hRx, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
    rw [hmap]
    exact hi.smul (hasFDerivAt_id z)
  have hflip : jacFlip.comp jacFlip = ContinuousLinearMap.id ℝ BKH3Coordinates := by
    apply ContinuousLinearMap.ext
    rintro ⟨w, t⟩
    change (-(starRingEnd ℂ) (-(starRingEnd ℂ) w), t) = (w, t)
    simp
  have hfun : bkH3Act jacInversion = jacFlip ∘ (fun x => (jacSq x)⁻¹ • x) :=
    funext jacInversion_apply
  have hderiv := (jacFlip.hasFDerivAt.comp z hd).fderiv
  have hr : (bkH3Act jacInversion z).2 / z.2 = q⁻¹ := by
    rw [jacInversion_apply]
    change (q⁻¹ * z.2) / z.2 = q⁻¹
    exact mul_div_cancel_right₀ _ ht.ne'
  rw [hr, hfun, hderiv]
  change |(jacFlip.toLinearMap.comp ((q⁻¹ : ℝ) • R.toLinearMap)).det| = _
  rw [LinearMap.det_comp, abs_mul, jacAbsDet_involutive _ hflip, one_mul, LinearMap.det_smul,
    abs_mul, jacAbsDet_involutive _ hR, mul_one]
  rw [show Module.finrank ℝ BKH3Coordinates = 3 by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]]
  exact abs_of_nonneg (by positivity)

private theorem jacMul (g k : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hg : |(fderiv ℝ (bkH3Act g) (bkH3Act k z)).det| =
      ((bkH3Act g (bkH3Act k z)).2 / (bkH3Act k z).2)^3)
    (hk : |(fderiv ℝ (bkH3Act k) z).det| = ((bkH3Act k z).2 / z.2)^3) :
    |(fderiv ℝ (bkH3Act (g * k)) z).det| = ((bkH3Act (g * k) z).2 / z.2)^3 := by
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have he : bkH3Act (g * k) =ᶠ[𝓝 z] bkH3Act g ∘ bkH3Act k := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact bkH3Act_mul g k hw
  have hd := ((bkH3Act_differentiable g (bkH3Act_mem k hz)).hasFDerivAt.comp z
    (bkH3Act_differentiable k hz).hasFDerivAt).congr_of_eventuallyEq he
  rw [hd.fderiv, bkH3Act_mul g k hz]
  rw [show ((fderiv ℝ (bkH3Act g) (bkH3Act k z)).comp
      (fderiv ℝ (bkH3Act k) z)).det = _ from LinearMap.det_comp _ _,
    abs_mul, hg, hk, ← mul_pow]
  congr 1
  have hz' : 0 < (bkH3Act k z).2 := bkH3Act_mem k hz
  field_simp

/-- The scalar Jacobian of the action is the cube of the vertical scaling factor. -/
theorem bkH3Act_abs_det (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    |(fderiv ℝ (bkH3Act g) z).det| = ((bkH3Act g z).2 / z.2)^3 := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
  by_cases hc : g 1 0 = 0
  · have hd : g 0 0 * g 1 1 = 1 := by simpa [hc] using hdet
    have ha : g 0 0 ≠ 0 := by
      intro he
      simp [he] at hd
    have hdi : g 1 1 = (g 0 0)⁻¹ := by
      apply mul_left_cancel₀ ha
      rw [hd, mul_inv_cancel₀ ha]
    have he : g = jacUpper (g 0 0) (g 0 1) ha := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j
      · rfl
      · rfl
      · exact hc
      · exact hdi
    rw [he]
    exact jacUpper_det _ _ _ hz
  · let U := jacUpper (g 1 0)⁻¹ (g 0 0) (inv_ne_zero hc)
    let V := jacUpper 1 (g 1 1 / g 1 0) one_ne_zero
    have hb : g 0 1 = g 0 0 * (g 1 1 / g 1 0) + -(g 1 0)⁻¹ := by
      field_simp [hc]
      linear_combination -hdet
    have he : g = (U * jacInversion) * V := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      change g i j = (((U : Matrix (Fin 2) (Fin 2) ℂ) * (jacInversion : Matrix (Fin 2) (Fin 2) ℂ)) *
        (V : Matrix (Fin 2) (Fin 2) ℂ)) i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, jacUpper, jacInversion, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hb
      · field_simp [hc]
    rw [he]
    exact jacMul (U * jacInversion) V hz
      (jacMul U jacInversion (bkH3Act_mem V hz)
        (jacUpper_det _ _ _ (bkH3Act_mem jacInversion (bkH3Act_mem V hz)))
        (jacInversion_det (bkH3Act_mem V hz)))
      (jacUpper_det _ _ _ hz)

end Kontorovich.ApollonianLocalGlobal
