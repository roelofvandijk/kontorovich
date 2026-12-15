module

public import Kontorovich.ApollonianLocalGlobal.Fresnel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Kontorovich.Vendored.OAI.Uniform
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set
open scoped Real RealInnerProductSpace ContDiff FourierTransform BigOperators

namespace Kontorovich.ApollonianLocalGlobal

abbrev QuadraticPhaseParameters := (Fin 2 → Fin 2 → ℝ) × OscillatoryPlane

/-- Multiply by `2π` so the compact-parameter theorem uses the same phase
normalization as the Fourier transform. -/
noncomputable def normalizedOscillatoryPhase (p : QuadraticPhaseParameters)
    (z : OscillatoryPlane) : ℝ :=
  2 * Real.pi * (quadraticHessianPhase (Matrix.of p.1) z - ⟪z, p.2⟫)

/-- Directional derivative of the quadratic part, without the `2π` factor. -/
noncomputable def quadraticDirectionalPart (M : Fin 2 → Fin 2 → ℝ)
    (z w : OscillatoryPlane) : ℝ :=
  (∑ i, ∑ j, M i j * (w i * z j + z i * w j)) / 2

private theorem quadraticDirectionalPart_abs_le (M : Fin 2 → Fin 2 → ℝ)
    (z w : OscillatoryPlane) :
    |quadraticDirectionalPart M z w| ≤
      (∑ i, ∑ j, |M i j|) * (‖z‖ * ‖w‖) := by
  let D := fun i j : Fin 2 ↦ M i j * (w i * z j + z i * w j)
  have hz (i : Fin 2) : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
  have hw (i : Fin 2) : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
  have hD (i j : Fin 2) : |D i j| ≤ 2 * (|M i j| * (‖z‖ * ‖w‖)) := by
    have h₁ : |w i * z j| ≤ ‖z‖ * ‖w‖ := by
      rw [abs_mul, mul_comm ‖z‖]
      exact mul_le_mul (hw i) (hz j) (abs_nonneg _) (norm_nonneg _)
    have h₂ : |z i * w j| ≤ ‖z‖ * ‖w‖ := by
      rw [abs_mul]
      exact mul_le_mul (hz i) (hw j) (abs_nonneg _) (norm_nonneg _)
    calc
      _ ≤ |M i j| * (|w i * z j| + |z i * w j|) := by
        dsimp only [D]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
      _ ≤ |M i j| * (‖z‖ * ‖w‖ + ‖z‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (abs_nonneg _)
      _ = _ := by ring
  change |(∑ i, ∑ j, D i j) / 2| ≤ _
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num)]
  calc
    _ ≤ ∑ i, |∑ j, D i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |D i j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, 2 * (|M i j| * (‖z‖ * ‖w‖)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hD i j
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring

private theorem normalizedOscillatoryPhase_hasLineDerivAt (p : QuadraticPhaseParameters)
    (z : OscillatoryPlane) :
    HasLineDerivAt ℝ (normalizedOscillatoryPhase p)
      (2 * Real.pi * (quadraticDirectionalPart p.1 z p.2 - ⟪p.2, p.2⟫)) z p.2 := by
  let w := p.2
  have hx (i : Fin 2) :
      HasDerivAt (fun t : ℝ ↦ (z + t • w) i) (w i) 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i, ∑ j, p.1 i j * (z + t • w) i * (z + t • w) j)
      (∑ i, ∑ j, p.1 i j * (w i * z j + z i * w j)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    convert ((hx i).mul (hx j)).const_mul (p.1 i j) using 1
    · funext t
      simp only [Pi.mul_apply]
      ring
    · simp
  have hi : HasDerivAt (fun t : ℝ ↦ ⟪z + t • w, w⟫) ⟪w, w⟫ 0 := by
    simpa only [inner_add_left, real_inner_smul_left, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const ⟪w, w⟫).const_add ⟪z, w⟫)
  change HasDerivAt (fun t : ℝ ↦ normalizedOscillatoryPhase p (z + t • w)) _ 0
  exact ((hsum.div_const 2).sub hi).const_mul (2 * Real.pi)

/-- Uniform nonstationary phase for a real quadratic
polynomial and a fixed smooth compactly supported amplitude, by repeated
integration by parts. The displayed threshold ensures that the gradient
has magnitude at least `‖ξ‖/2` on the support. The constant may depend on
`χ`, its support radius `R`, and the number `N` of integrations, and is
uniform in the real symmetric Hessian and frequency. No invertibility of
the Hessian is needed. See Iwaniec–Kowalski §8.3 as cited in BK §7 and
Nonnenmacher, *An Introduction to Semiclassical Analysis*, Theorem 2.33.
The proof applies `uniform_rapid_decay_of_nonstationary_phase` in
`Kontorovich/Vendored/OAI/Uniform.lean`. Set `h = ‖ξ‖⁻¹`, parameter
`(hH, h • ξ)`, and direction `h • ξ`. The normalized frequencies have
norm one and the normalized matrix entry sum is at most `1/(2R)`.
The proof gives a compact parameter set and an open neighborhood where
the directional derivative does not vanish on the support. -/
theorem quadratic_nonstationary_bound (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : Matrix (Fin 2) (Fin 2) ℝ), H.IsSymm → ∀ ξ : OscillatoryPlane,
        1 ≤ ‖ξ‖ → 2 * R * (∑ i, ∑ j, |H i j|) ≤ ‖ξ‖ →
        ‖oscillatoryIntegral χ (quadraticHessianPhase H) ξ‖ ≤ C * (‖ξ‖ ^ N)⁻¹ := by
  let P := QuadraticPhaseParameters
  let E := OscillatoryPlane
  let mass (M : Fin 2 → Fin 2 → ℝ) : ℝ := ∑ i, ∑ j, |M i j|
  let S : Set E := tsupport χ
  let U : Set P := {p | R * mass p.1 < ‖p.2‖}
  let K : Set P := {p | R * mass p.1 ≤ (1 : ℝ) / 2 ∧ ‖p.2‖ = 1} ∩
    Metric.closedBall 0 (max 1 (1 / (2 * R)))
  let d (q : P × E) : ℝ :=
    2 * Real.pi * (quadraticDirectionalPart q.1.1 q.2 q.1.2 - ⟪q.1.2, q.1.2⟫)
  have hmC (i j : Fin 2) : Continuous (fun p : P ↦ |p.1 i j|) :=
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).abs
  have hc : Continuous (fun p : P ↦ R * mass p.1) := by
    simp only [mass, Fin.sum_univ_two]
    exact continuous_const.mul (((hmC 0 0).add (hmC 0 1)).add ((hmC 1 0).add (hmC 1 1)))
  have hU : IsOpen U := isOpen_lt hc continuous_snd.norm
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_left
      ((isClosed_le hc continuous_const).inter (isClosed_eq continuous_snd.norm continuous_const))
  have hKU : K ⊆ U := by
    intro p hp
    change R * mass p.1 < ‖p.2‖
    rw [hp.1.2]
    exact hp.1.1.trans_lt (by norm_num)
  have hS : IsCompact S := hcompact
  have hφc (p : P) (_ : p ∈ U) : Continuous (normalizedOscillatoryPhase p) := by
    have hz (i : Fin 2) : Continuous (fun z : E ↦ z i) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous
    have hterm (i j : Fin 2) : Continuous (fun z : E ↦ p.1 i j * z i * z j) :=
      (continuous_const.mul (hz i)).mul (hz j)
    change Continuous (fun z : E ↦ 2 * Real.pi *
      (quadraticHessianPhase (Matrix.of p.1) z - ⟪z, p.2⟫))
    simp only [quadraticHessianPhase, Fin.sum_univ_two, Matrix.of_apply]
    exact continuous_const.mul
      (((((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).div_const 2).sub
        (continuous_id.inner continuous_const))
  have hv : ContDiff ℝ ∞ (fun p : P ↦ p.2) := contDiff_snd
  have hφ (p : P) (_ : p ∈ U) (z : E) (_ : z ∈ S) :
      HasLineDerivAt ℝ (normalizedOscillatoryPhase p) (d (p, z)) z p.2 :=
    normalizedOscillatoryPhase_hasLineDerivAt p z
  have hd : ContDiff ℝ ∞ (fun q : P × E ↦ (d q : ℂ)) := by
    have hz (i : Fin 2) : ContDiff ℝ ∞ (fun q : P × E ↦ q.2 i) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hw (i : Fin 2) : ContDiff ℝ ∞ (fun q : P × E ↦ q.1.2 i) :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd
    have hm (i j : Fin 2) : ContDiff ℝ ∞ (fun q : P × E ↦ q.1.1 i j) :=
      (contDiff_apply_apply ℝ i j).comp contDiff_fst.fst
    have hterm (i j : Fin 2) :
        ContDiff ℝ ∞ (fun q : P × E ↦ q.1.1 i j *
          (q.1.2 i * q.2 j + q.2 i * q.1.2 j)) :=
      (hm i j).mul (((hw i).mul (hz j)).add ((hz i).mul (hw j)))
    have hd' : ContDiff ℝ ∞ d := by
      simp only [d, quadraticDirectionalPart, Fin.sum_univ_two]
      exact contDiff_const.mul
        (((((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))).div_const 2).sub
          (ContDiff.inner ℝ contDiff_fst.snd contDiff_fst.snd))
    exact Complex.ofRealCLM.contDiff.comp hd'
  have hd₀ (q : P × E) (hq : q ∈ U ×ˢ S) : d q ≠ 0 := by
    have hq₁ : R * mass q.1.1 < ‖q.1.2‖ := hq.1
    have hw : 0 < ‖q.1.2‖ := (mul_nonneg hR.le
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)).trans_lt hq₁
    have hz : ‖q.2‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hsupp hq.2
    have hai := quadraticDirectionalPart_abs_le q.1.1 q.2 q.1.2
    have hlt : quadraticDirectionalPart q.1.1 q.2 q.1.2 < ⟪q.1.2, q.1.2⟫ := by
      calc
        _ ≤ mass q.1.1 * (‖q.2‖ * ‖q.1.2‖) := (le_abs_self _).trans hai
        _ ≤ (R * mass q.1.1) * ‖q.1.2‖ := by
          rw [mul_comm R, mul_assoc]
          gcongr
        _ < _ := by
          rw [real_inner_self_eq_norm_sq, pow_two]
          exact mul_lt_mul_of_pos_right hq₁ hw
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (sub_ne_zero.mpr hlt.ne)
  obtain ⟨C, hC, hdecay⟩ :=
    Kontorovich.Vendored.OAI.WavePackets.uniform_rapid_decay_of_nonstationary_phase
      (μ := volume) hU hK hKU hS hφc hv hφ (fun q _ ↦ hd.contDiffAt) hd₀ hχ (subset_refl _) N
  refine ⟨C, hC, fun H _ ξ hξ hfreq ↦ ?_⟩
  let h := ‖ξ‖⁻¹
  have hξ₀ : 0 < ‖ξ‖ := zero_lt_one.trans_le hξ
  have hh : 0 < h := inv_pos.mpr hξ₀
  let p : P := (fun i j ↦ h * H i j, h • ξ)
  have hpNorm : ‖p.2‖ = 1 := by
    change ‖h • ξ‖ = 1
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    exact inv_mul_cancel₀ hξ₀.ne'
  have hpMass : mass p.1 = h * ∑ i, ∑ j, |H i j| := by
    simp [p, mass, abs_mul, abs_of_pos hh]
    ring
  have hpScale : R * mass p.1 ≤ (1 : ℝ) / 2 := by
    calc
      _ = h * (2 * R * ∑ i, ∑ j, |H i j|) / 2 := by rw [hpMass]; ring
      _ ≤ h * ‖ξ‖ / 2 := by gcongr
      _ = _ := by rw [inv_mul_cancel₀ hξ₀.ne']
  have hpK : p ∈ K := by
    refine ⟨⟨hpScale, hpNorm⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    refine ⟨le_trans ?_ (le_max_right _ _), hpNorm.le.trans (le_max_left _ _)⟩
    apply (pi_norm_le_iff_of_nonempty p.1).mpr
    intro i
    apply (pi_norm_le_iff_of_nonempty (p.1 i)).mpr
    intro j
    rw [Real.norm_eq_abs]
    have hentry : |p.1 i j| ≤ mass p.1 :=
      (Finset.single_le_sum (f := fun j ↦ |p.1 i j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j, |p.1 i j|)
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
    refine hentry.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith only [hpScale]
  have hQ (z : E) : quadraticHessianPhase (Matrix.of p.1) z = h * quadraticHessianPhase H z := by
    simp [quadraticHessianPhase, p, Fin.sum_univ_two]
    ring
  have harg (z : E) : normalizedOscillatoryPhase p z / h =
      2 * Real.pi * (quadraticHessianPhase H z - ⟪z, ξ⟫) := by
    unfold normalizedOscillatoryPhase
    rw [hQ, show p.2 = h • ξ from rfl, real_inner_smul_right]
    field_simp [hh.ne']
  have hI : (∫ z, Kontorovich.Vendored.OAI.WavePackets.oscillation (normalizedOscillatoryPhase p) h z * χ z) =
      oscillatoryIntegral χ (quadraticHessianPhase H) ξ := by
    unfold oscillatoryIntegral Kontorovich.Vendored.OAI.WavePackets.oscillation
    apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [harg, mul_comm (Complex.exp _)]
    congr 2
    push_cast
    ring
  rw [← hI]
  simpa only [h, inv_pow, mul_comm C] using hdecay p hpK h hh

/-- The oscillatory factor (7.5) with a fixed normalized cutoff `χ`.
In BK this is the product of the two one-dimensional cutoffs. -/
noncomputable def bkQuadraticIntegral (χ : OscillatoryPlane → ℂ)
    (X A B C β : ℝ) (ξ : OscillatoryPlane) : ℂ :=
  oscillatoryIntegral (fun z ↦ χ (X⁻¹ • z))
    (fun z ↦ β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2)) ξ

/-- The integral is exactly the Fourier output of the cutoff times the
quadratic oscillation, at the frequency used in the Poisson formula. -/
theorem bkQuadraticIntegral_eq_fourier (χ : OscillatoryPlane → ℂ)
    (X A B C β : ℝ) (ξ : OscillatoryPlane) :
    bkQuadraticIntegral χ X A B C β ξ =
      𝓕 (fun z : OscillatoryPlane ↦ χ (X⁻¹ • z) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2) : ℝ) : ℂ))) ξ := by
  rw [Real.fourier_eq']
  unfold bkQuadraticIntegral oscillatoryIntegral
  apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [smul_eq_mul, mul_left_comm (Complex.exp _) (χ (X⁻¹ • z)), ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Hessian of the rescaled BK phase, after the substitution `z = X • u`. -/
noncomputable def bkNormalizedHessian (X A B C β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * β * X ^ 2 * A, 2 * β * X ^ 2 * B;
     2 * β * X ^ 2 * B, 2 * β * X ^ 2 * C]

private theorem bkNormalizedHessian_symm (X A B C β : ℝ) :
    (bkNormalizedHessian X A B C β).IsSymm := by
  change (bkNormalizedHessian X A B C β).transpose = bkNormalizedHessian X A B C β
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem bkQuadraticIntegral_rescale (χ : OscillatoryPlane → ℂ)
    (X A B C β : ℝ) (hX : 0 < X) (ξ : OscillatoryPlane) :
    bkQuadraticIntegral χ X A B C β ξ =
      X ^ 2 • oscillatoryIntegral χ (quadraticHessianPhase (bkNormalizedHessian X A B C β))
        (X • ξ) := by
  let H := bkNormalizedHessian X A B C β
  let F (z : OscillatoryPlane) :=
    χ z * Complex.exp (2 * Real.pi * Complex.I *
      ((quadraticHessianPhase H z - ⟪z, X • ξ⟫ : ℝ) : ℂ))
  have hQ (z : OscillatoryPlane) :
      quadraticHessianPhase H (X⁻¹ • z) = β * (A * z 0 ^ 2 + 2 * B * z 0 * z 1 + C * z 1 ^ 2) := by
    simp [H, quadraticHessianPhase, bkNormalizedHessian, Fin.sum_univ_two, PiLp.smul_apply,
      smul_eq_mul]
    field_simp [hX.ne']
    ring
  have hξ (z : OscillatoryPlane) : ⟪X⁻¹ • z, X • ξ⟫ = ⟪z, ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul]
  calc
    bkQuadraticIntegral χ X A B C β ξ = ∫ z, F (X⁻¹ • z) := by
      unfold bkQuadraticIntegral oscillatoryIntegral
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp only [F, hQ, hξ])
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume F hX.le, finrank_euclideanSpace_fin]
      rfl

/-- The two bounds in BK (7.8), expressed with the exact cutoff norms.
The discriminant of the unscaled quadratic polynomial is `-4*a^2`. -/
theorem bkQuadraticIntegral_stationary (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (X A B C a β : ℝ) (hX : 0 < X) (ha : a ≠ 0) (hβ : β ≠ 0)
    (hdet : A * C - B ^ 2 = a ^ 2) (ξ : OscillatoryPlane) :
    ‖bkQuadraticIntegral χ X A B C β ξ‖ ≤
      min (X ^ 2 * (∫ z, ‖χ z‖))
        ((∫ η : OscillatoryPlane, ‖𝓕 χ η‖) / (2 * |β| * |a|)) := by
  let H := bkNormalizedHessian X A B C β
  let L : ℝ := ∫ η : OscillatoryPlane, ‖𝓕 χ η‖
  let I₀ := oscillatoryIntegral χ (quadraticHessianPhase H) (X • ξ)
  have hD : H.det = (2 * β * X ^ 2 * a) ^ 2 := by
    calc
      H.det = (2 * β * X ^ 2) ^ 2 * (A * C - B ^ 2) := by
        simp [H, bkNormalizedHessian, Matrix.det_fin_two_of]
        ring
      _ = _ := by rw [hdet]; ring
  have hD₀ : H.det ≠ 0 := by
    rw [hD]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ)
      (pow_ne_zero _ hX.ne')) ha)
  have hR : Real.sqrt |H.det| = X ^ 2 * (2 * |β| * |a|) := by
    rw [hD, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg X), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsmall : ‖I₀‖ ≤ ∫ z, ‖χ z‖ := by
    unfold I₀ oscillatoryIntegral
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hbig : ‖I₀‖ ≤ L / (X ^ 2 * (2 * |β| * |a|)) := by
    rw [← hR]
    exact quadratic_fresnel_bound χ hχ hcompact H
      (bkNormalizedHessian_symm X A B C β) hD₀ (X • ξ)
  rw [bkQuadraticIntegral_rescale χ X A B C β hX, norm_smul,
    Real.norm_of_nonneg (sq_nonneg X)]
  change X ^ 2 * ‖I₀‖ ≤ min _ (L / (2 * |β| * |a|))
  apply le_min (mul_le_mul_of_nonneg_left hsmall (sq_nonneg X))
  calc
    _ ≤ X ^ 2 * (L / (X ^ 2 * (2 * |β| * |a|))) :=
      mul_le_mul_of_nonneg_left hbig (sq_nonneg X)
    _ = _ := by
      field_simp [hX.ne', abs_ne_zero.mpr hβ, abs_ne_zero.mpr ha]

/-- Uniform rapid decay outside the normalized gradient range. -/
theorem bkQuadraticIntegral_nonstationary (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X A B C β : ℝ), 0 < X → ∀ ξ : OscillatoryPlane,
      1 ≤ ‖X • ξ‖ →
      2 * R * (∑ i, ∑ j, |bkNormalizedHessian X A B C β i j|) ≤ ‖X • ξ‖ →
      ‖bkQuadraticIntegral χ X A B C β ξ‖ ≤ X ^ 2 * K * (‖X • ξ‖ ^ N)⁻¹ := by
  obtain ⟨K, hK, hb⟩ := quadratic_nonstationary_bound χ hχ hcompact R hR hsupp N
  refine ⟨K, hK, fun X A B C β hX ξ hξ hfreq ↦ ?_⟩
  rw [bkQuadraticIntegral_rescale χ X A B C β hX, norm_smul,
    Real.norm_of_nonneg (sq_nonneg X), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb _ (bkNormalizedHessian_symm X A B C β) _ hξ hfreq) (sq_nonneg X)

end Kontorovich.ApollonianLocalGlobal
