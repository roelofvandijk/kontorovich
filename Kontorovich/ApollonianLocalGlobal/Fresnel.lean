module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set
open scoped Real RealInnerProductSpace ContDiff FourierTransform BigOperators

namespace Kontorovich.ApollonianLocalGlobal

abbrev OscillatoryPlane := EuclideanSpace ℝ (Fin 2)

open scoped ComplexConjugate
/-- Euclidean volume and the Fourier convention `e(t)=exp(2πit)`. -/
noncomputable def oscillatoryIntegral (χ : OscillatoryPlane → ℂ)
    (φ : OscillatoryPlane → ℝ) (ξ : OscillatoryPlane) : ℂ :=
  ∫ z, χ z * Complex.exp (2 * Real.pi * Complex.I * ((φ z - ⟪z, ξ⟫ : ℝ) : ℂ))

/-- For symmetric real `H`, this polynomial has Hessian `H`. -/
noncomputable def quadraticHessianPhase (H : Matrix (Fin 2) (Fin 2) ℝ)
    (z : OscillatoryPlane) : ℝ :=
  (∑ i, ∑ j, H i j * z i * z j) / 2

namespace Fresnel

local notation "E" => OscillatoryPlane

noncomputable def wave (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem shift_norm (χ : E → ℂ) (h v y : E) :
    ‖𝓕 (fun x ↦ χ (x + h) * wave ⟪x, v⟫) y‖ = ‖𝓕 χ (y - v)‖ := by
  have eq : 𝓕 (fun x ↦ χ (x + h) * wave ⟪x, v⟫) y =
      wave ⟪h, y - v⟫ * 𝓕 χ (y - v) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_add_right_eq_self
      (fun x : E ↦ Complex.exp (↑(-2 * π * ⟪x, y - v⟫ : ℝ) * Complex.I) • χ x) h,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [wave, smul_eq_mul, inner_add_left, inner_sub_right]
    rw [mul_left_comm _ (χ _), ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
      mul_comm (χ _)]
    congr 2
    push_cast
    ring
  rw [eq, norm_mul, wave_norm, one_mul]

private theorem difference (H : Matrix (Fin 2) (Fin 2) ℝ) (hs : H.IsSymm) (ξ x h : E) :
    quadraticHessianPhase H (x+h) - ⟪x+h, ξ⟫ - (quadraticHessianPhase H x - ⟪x, ξ⟫) =
      quadraticHessianPhase H h - ⟪h, ξ⟫ + ⟪x, H.toEuclideanLin h⟫ := by
  have hs' : H 1 0 = H 0 1 := congrArg (fun M ↦ M 0 1) hs
  rw [inner_add_left]
  simp only [quadraticHessianPhase, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.inner_apply, Real.inner_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, PiLp.add_apply, hs']
  ring

private theorem correlation (f : E → ℂ) (hc : Continuous f) (hi : Integrable f) :
    ‖∫ x, f x‖ ^ 2 = ‖∫ h, ∫ x, f (x+h) * conj (f x)‖ := by
  have hp : Integrable (Function.uncurry (fun x h : E ↦ f (x+h) * conj (f x)))
      (volume.prod volume) := by
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable ?_)).2 ⟨?_, ?_⟩
    · unfold Function.uncurry
      fun_prop
    · simpa using (Filter.Eventually.of_forall fun x ↦ (hi.comp_add_left x).mul_const _)
    · simp only [Function.uncurry_apply_pair, norm_mul, RCLike.norm_conj,
        integral_mul_const, integral_add_left_eq_self (fun x ↦ ‖f x‖)]
      exact hi.norm.const_mul _
  rw [← integral_integral_swap hp]
  simp only [integral_mul_const, integral_add_left_eq_self, integral_const_mul, integral_conj,
    norm_mul, RCLike.norm_conj, sq]

private theorem mass (g : E → ℝ) (hc : Continuous g) (hi : Integrable g) (L : E →ₗ[ℝ] E)
    (hd : L.det ≠ 0) :
    Integrable (fun h ↦ ∫ y, g y * g (y - L h)) ∧
    (∫ h, ∫ y, g y * g (y - L h)) = (∫ y, g y)^2 / |L.det| := by
  have hl := L.continuous_of_finiteDimensional.aemeasurable (μ := volume)
  have change (f : E → ℝ) (hf : Continuous f) (y : E) :
      (∫ h, f (y - L h)) = |L.det|⁻¹ * ∫ z, f z := by
    rw [← integral_map hl (f := fun z ↦ f (y - z))
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul, integral_sub_left_eq_self]
  have hp : Integrable (Function.uncurry (fun y h : E ↦ g y * g (y - L h)))
      (volume.prod volume) := by
    have cl := L.continuous_of_finiteDimensional
    refine (integrable_prod_iff (Continuous.aestronglyMeasurable ?_)).2 ⟨?_, ?_⟩
    · unfold Function.uncurry
      fun_prop
    · filter_upwards with y
      refine Integrable.const_mul (f := fun h ↦ g (y - L h)) ?_ (g y)
      apply (integrable_map_measure (g := fun z ↦ g (y-z))
        (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hl).mp
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd]
      exact (hi.comp_sub_left y).smul_measure ENNReal.ofReal_ne_top
    · simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul,
        change (fun z ↦ ‖g z‖) hc.norm]
      exact hi.norm.mul_const _
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hp]
  simp only [integral_const_mul, change g hc, integral_mul_const]
  ring

private theorem phase_product (a b : ℂ) (s t u v : ℝ) (he : s - t = u + v) :
    a * wave s * conj (b * wave t) = wave u * inner ℂ b (a * wave v) := by
  simp only [wave, RCLike.inner_apply, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I]
  have e : (2 * π * Complex.I * (s : ℂ)) + (2 * π * -Complex.I * (t : ℂ)) =
      2 * π * Complex.I * (u : ℂ) + 2 * π * Complex.I * (v : ℂ) := by
    rw [show s = u + v + t by linarith]
    push_cast
    ring
  have ee := congrArg Complex.exp e
  rw [Complex.exp_add, Complex.exp_add] at ee
  rw [map_ofNat, mul_mul_mul_comm, ee]
  ring

private theorem overlap (χ : E → ℂ) (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hsym : H.IsSymm) (ξ h : E) :
    let f := fun z ↦ χ z * wave (quadraticHessianPhase H z - ⟪z, ξ⟫)
    ‖∫ x, f (x+h) * conj (f x)‖ ≤
      ∫ y, ‖𝓕 χ y‖ * ‖𝓕 χ (y - H.toEuclideanLin h)‖ := by
  intro f
  let v := H.toEuclideanLin h
  let g := fun x ↦ χ (x+h) * wave ⟪x, v⟫
  have gk : HasCompactSupport g :=
    (hk.comp_homeomorph (Homeomorph.addRight h)).mul_right
      (f' := fun x ↦ wave ⟪x, v⟫)
  have gs : ContDiff ℝ ∞ g := by
    unfold g wave
    have co : ContDiff ℝ ∞ (fun x : E ↦ (↑⟪x, v⟫ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
    fun_prop
  have pl : (∫ y, inner ℂ (𝓕 χ y) (𝓕 g y)) = ∫ x, inner ℂ (χ x) (g x) :=
    SchwartzMap.integral_inner_fourier_fourier (hk.toSchwartzMap hs) (gk.toSchwartzMap gs)
  have eq (x : E) : f (x+h) * conj (f x) =
      wave (quadraticHessianPhase H h - ⟪h, ξ⟫) * inner ℂ (χ x) (g x) :=
    phase_product _ _ _ _ _ _ (difference H hsym ξ x h)
  simp_rw [eq]
  rw [integral_const_mul, norm_mul, wave_norm, one_mul, ← pl]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [g, v]
  rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm, shift_norm]

end Fresnel
/-- The uniform quadratic bound used in BK §7. Squaring the integral and
translating by h leaves a modulation by Hh. Plancherel bounds each overlap,
and the linear substitution contributes the inverse absolute determinant. -/
theorem quadratic_fresnel_bound (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsSymm) (hdet : H.det ≠ 0)
    (ξ : OscillatoryPlane) :
    ‖oscillatoryIntegral χ (quadraticHessianPhase H) ξ‖ ≤
      (∫ η : OscillatoryPlane, ‖𝓕 χ η‖) / Real.sqrt |H.det| := by
  let f := fun z ↦ χ z * Fresnel.wave (quadraticHessianPhase H z - ⟪z, ξ⟫)
  have hc : Continuous f := by
    have cc := hχ.continuous
    unfold f Fresnel.wave quadraticHessianPhase
    fun_prop
  have hk : HasCompactSupport f := hcompact.mul_right
    (f' := fun z ↦ Fresnel.wave (quadraticHessianPhase H z - ⟪z, ξ⟫))
  let g := fun y ↦ ‖𝓕 χ y‖
  have gc : Continuous g := (𝓕 (hcompact.toSchwartzMap hχ)).continuous.norm
  have gi : Integrable g := (𝓕 (hcompact.toSchwartzMap hχ)).integrable.norm
  have hd : H.toEuclideanLin.det = H.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  obtain ⟨hi, he⟩ := Fresnel.mass g gc gi H.toEuclideanLin (by rw [hd]; exact hdet)
  change ‖∫ z, f z‖ ≤ (∫ y, g y) / _
  apply le_of_sq_le_sq _ (div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _))
  rw [div_pow, Real.sq_sqrt (abs_nonneg _), ← hd, ← he,
    Fresnel.correlation f hc (hc.integrable_of_hasCompactSupport hk)]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hi ?_)
  exact Filter.Eventually.of_forall (Fresnel.overlap χ hχ hcompact H hH ξ)

end Kontorovich.ApollonianLocalGlobal
