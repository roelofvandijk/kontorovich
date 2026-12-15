module

public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
public import Kontorovich.ApollonianLocalGlobal.BoundaryPlane
public import Kontorovich.ApollonianLocalGlobal.BoundarySupport
import Kontorovich.ApollonianLocalGlobal.SpinPoleCusp
import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
import Kontorovich.ApollonianLocalGlobal.H3Proper
import Kontorovich.ApollonianLocalGlobal.SpinBallChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Group action on `BisectorSphere`, exact Cartan/ray `orbitalPair` formulas,
Sullivan's Shadow Lemma (upper and lower), height-bounded return comparison,
and parabolic support for conformal probability measures. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

private lemma spin_frob_sq (A : BisectorMatrix) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Complex.normSq_eq_norm_sq]

theorem spinLine_sq_dist (x y : BisectorSphere) :
    ‖spinLine x - spinLine y‖ ^ 2 = dist x y ^ 2 / 2 := by
  change _ = dist x.val y.val ^ 2 / 2
  rw [spin_frob_sq, PiLp.dist_sq_eq_of_L2]
  norm_num [spinLine, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sub_apply,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    dist_eq_norm, Real.norm_eq_abs, sq_abs]
  ring

theorem spinLine_injective : Function.Injective spinLine := by
  intro x y h
  have hsq : dist x y ^ 2 / 2 = 0 := by
    rw [← spinLine_sq_dist, h, sub_self, norm_zero, sq]
    norm_num
  have hd : dist x y = 0 := by nlinarith [sq_nonneg (dist x y)]
  exact dist_eq_zero.mp hd

theorem spinLine_hermitian (v : BisectorSphere) : (spinLine v)ᴴ = spinLine v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spinLine, Matrix.conjTranspose_apply]

theorem spinLine_trace (v : BisectorSphere) : (spinLine v).trace = 1 := by
  simp [spinLine, Matrix.trace_fin_two]
  ring

private lemma bisectorSphere_coord_sq (v : BisectorSphere) :
    v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
  have hn : ‖v.val‖ = 1 := (dist_zero_right _).symm.trans v.property
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
  rw [hn, Fin.sum_univ_three] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

theorem spinLine_det (v : BisectorSphere) : (spinLine v).det = 0 := by
  have hv := bisectorSphere_coord_sq v
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    norm_num [spinLine, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [hv]

theorem spinLine_neg (v : BisectorSphere) : spinLine (sphereNeg v) = 1 - spinLine v := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spinLine, sphereNeg, Matrix.sub_apply, Matrix.one_apply] <;> ring

theorem bisectorSphere_dist_le_two (x y : BisectorSphere) : dist x y ≤ 2 := by
  have hx : dist x.val (0 : EuclideanSpace ℝ (Fin 3)) = 1 := x.property
  have hy : dist y.val (0 : EuclideanSpace ℝ (Fin 3)) = 1 := y.property
  change dist x.val y.val ≤ 2
  linarith [dist_triangle_right x.val y.val 0, hx, hy]

theorem spinLine_mul_trace_re (x y : BisectorSphere) :
    (spinLine x * spinLine y).trace.re = 1 - dist x y ^ 2 / 4 := by
  have hx := bisectorSphere_coord_sq x
  have hy := bisectorSphere_coord_sq y
  have hd : dist x y ^ 2 = (x.val 0 - y.val 0) ^ 2 + (x.val 1 - y.val 1) ^ 2 +
      (x.val 2 - y.val 2) ^ 2 := by
    change dist x.val y.val ^ 2 = _
    rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
    simp [Real.dist_eq, sq_abs]
  rw [hd]
  norm_num [spinLine, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.mul_re]
  linarith [hx, hy]

theorem spinLine_mul_neg_trace_re (x y : BisectorSphere) :
    (spinLine x * spinLine (sphereNeg y)).trace.re = dist x y ^ 2 / 4 := by
  rw [spinLine_neg, mul_sub, mul_one, Matrix.trace_sub, spinLine_trace, Complex.sub_re,
    Complex.one_re, spinLine_mul_trace_re]
  ring

theorem dist_sphereNeg_sq (x y : BisectorSphere) :
    dist (sphereNeg x) y ^ 2 = 4 - dist x y ^ 2 := by
  have h := spinLine_mul_trace_re (sphereNeg x) y
  have h' : (spinLine (sphereNeg x) * spinLine y).trace.re = dist x y ^ 2 / 4 := by
    rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm]
  linarith

/-- Every rank-one Hermitian trace-one projector corresponds to a point of `BisectorSphere`. -/
theorem spinLine_of_projector {P : BisectorMatrix} (hH : Pᴴ = P) (hT : P.trace = 1)
    (hD : P.det = 0) : ∃ w : BisectorSphere, spinLine w = P := by
  have he (i j : Fin 2) : star (P j i) = P i j := congrArg (fun M : BisectorMatrix => M i j) hH
  have h00im : (P 0 0).im = 0 := by
    have h := congrArg Complex.im (he 0 0)
    simp at h
    linarith
  have h11im : (P 1 1).im = 0 := by
    have h := congrArg Complex.im (he 1 1)
    simp at h
    linarith
  have h10 : P 1 0 = star (P 0 1) := (he 1 0).symm
  have htr : (P 0 0).re + (P 1 1).re = 1 := by
    simpa [Matrix.trace_fin_two] using congrArg Complex.re hT
  let v0 : ℝ := 2 * (P 0 1).re
  let v1 : ℝ := 2 * (P 0 1).im
  let v2 : ℝ := (P 0 0).re - (P 1 1).re
  have hdetre : (P 0 0).re * (P 1 1).re - ((P 0 1).re ^ 2 + (P 0 1).im ^ 2) = 0 := by
    have h := congrArg Complex.re hD
    rw [Matrix.det_fin_two, h10] at h
    simp [Complex.sub_re, Complex.mul_re, h00im, h11im] at h
    linarith
  have hsq : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1 := by
    dsimp [v0, v1, v2]
    nlinarith [htr, hdetre]
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)
  let x := e.symm ![v0, v1, v2]
  have hnorm : ‖x‖ = 1 := by
    have hn : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin 3, (![v0, v1, v2] : Fin 3 → ℝ) i ^ 2 = 1
      simpa [Fin.sum_univ_three] using hsq
    nlinarith [norm_nonneg x]
  refine ⟨⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hnorm⟩, ?_⟩
  have hx : e x = ![v0, v1, v2] := e.apply_symm_apply _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinLine, ← show e = EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) from rfl, hx,
      v0, v1, v2, h00im, h11im, h10] <;> linarith

private def projToVec (P : BisectorMatrix) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (P 0 1).re, 2 * (P 0 1).im, (P 0 0).re - (P 1 1).re]

private lemma projToVec_continuous : Continuous projToVec := by
  unfold projToVec
  refine (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> fun_prop

private lemma projToVec_spinLine (v : BisectorSphere) : projToVec (spinLine v) = v.val := by
  ext i
  fin_cases i <;> simp [projToVec, spinLine, EuclideanSpace.equiv] <;> ring

private lemma boundaryProjectorAction_trace_pos (g : BisectorSL2) (v : BisectorSphere) :
    0 < ((bisectorHyperbolicAction g (spinLine v)).trace).re ∧
      (bisectorHyperbolicAction g (spinLine v)).trace ≠ 0 := by
  let E := bisectorEulerSection v
  let B := (g : BisectorMatrix) * E
  let J : BisectorMatrix := !![1, 0; 0, 0]
  have hB : bisectorHyperbolicAction g (spinLine v) = B * J * Bᴴ := by
    rw [← bisectorEulerSection_projector v]
    simp [bisectorHyperbolicAction, B, E, J, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htrace : (B * J * Bᴴ).trace =
      ((Complex.normSq (B 0 0) + Complex.normSq (B 1 0) : ℝ) : ℂ) := by
    have hz (x : ℂ) : x * (starRingEnd ℂ) x = (Complex.normSq x : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj x
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, J, hz]
  have hne : (bisectorHyperbolicAction g (spinLine v)).trace ≠ 0 := by
    rw [hB, htrace]
    intro ht
    have he : Complex.normSq (B 0 0) + Complex.normSq (B 1 0) = 0 := by exact_mod_cast ht
    have h₀ : B 0 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
    have h₁ : B 1 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
    have hinv : ((g⁻¹ : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
      change ((g⁻¹ * g : BisectorSL2) : BisectorMatrix) = ((1 : BisectorSL2) : BisectorMatrix)
      exact congrArg (fun m : BisectorSL2 => (m : BisectorMatrix)) (inv_mul_cancel g)
    have hzero (i : Fin 2) : E i 0 = 0 := by
      calc E i 0 = (((g⁻¹ : BisectorSL2) : BisectorMatrix) * B) i 0 := by
            dsimp only [B]; rw [← Matrix.mul_assoc, hinv, one_mul]
        _ = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, h₀, h₁]
    have hcontr := congrArg (fun M : BisectorMatrix => M 0 0) (bisectorEulerSection_unitary v).2
    have hz0 : bisectorEulerSection v 0 0 = 0 := hzero 0
    have hz1 : bisectorEulerSection v 1 0 = 0 := hzero 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hz0, hz1] at hcontr
  have hpos : 0 < ((bisectorHyperbolicAction g (spinLine v)).trace).re := by
    rw [hB, htrace, Complex.ofReal_re]
    have hnz : Complex.normSq (B 0 0) + Complex.normSq (B 1 0) ≠ 0 := by
      intro h0
      apply hne
      rw [hB, htrace, h0, Complex.ofReal_zero]
    exact lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Ne.symm hnz)
  exact ⟨hpos, hne⟩

private lemma boundaryProjectorAction_exists_sphere (g : BisectorSL2) (v : BisectorSphere) :
    ∃ w : BisectorSphere, spinLine w = boundaryProjectorAction g (spinLine v) := by
  let P := boundaryProjectorAction g (spinLine v)
  have hHerm : (bisectorHyperbolicAction g (spinLine v))ᴴ =
      bisectorHyperbolicAction g (spinLine v) := by
    simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      spinLine_hermitian v]
  have htr := boundaryProjectorAction_trace_pos g v
  have htrIm : (bisectorHyperbolicAction g (spinLine v)).trace.im = 0 := by
    have he0 : (bisectorHyperbolicAction g (spinLine v) 0 0).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm
      simp at h; linarith
    have he1 : (bisectorHyperbolicAction g (spinLine v) 1 1).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm
      simp at h; linarith
    simp [Matrix.trace_fin_two, he0, he1]
  have hPH : Pᴴ = P := by
    dsimp only [P, boundaryProjectorAction]
    rw [Matrix.conjTranspose_smul, hHerm]
    congr 1
    exact (star_inv₀ _).trans (congrArg Inv.inv (Complex.conj_eq_iff_im.mpr htrIm))
  have hPT : P.trace = 1 := by
    dsimp only [P, boundaryProjectorAction]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.2]
  have hPD : P.det = 0 := by
    dsimp only [P, boundaryProjectorAction]
    rw [Matrix.det_smul, Fintype.card_fin]
    have hXd : (bisectorHyperbolicAction g (spinLine v)).det = 0 := by
      simp [bisectorHyperbolicAction, Matrix.det_mul, spinLine_det]
    simp [hXd]
  exact spinLine_of_projector hPH hPT hPD

/-- Action of `BisectorSL2` on `BisectorSphere` induced by `boundaryProjectorAction`. -/
def boundarySphereAction (g : BisectorSL2) (v : BisectorSphere) : BisectorSphere :=
  ⟨!₂[2 * (boundaryProjectorAction g (spinLine v) 0 1).re,
      2 * (boundaryProjectorAction g (spinLine v) 0 1).im,
      (boundaryProjectorAction g (spinLine v) 0 0).re -
        (boundaryProjectorAction g (spinLine v) 1 1).re], by
    obtain ⟨w, hw⟩ := boundaryProjectorAction_exists_sphere g v
    change projToVec (boundaryProjectorAction g (spinLine v)) ∈ BisectorSphere
    rw [← hw, projToVec_spinLine]
    exact w.property⟩

theorem spinLine_boundarySphereAction (g : BisectorSL2) (v : BisectorSphere) :
    spinLine (boundarySphereAction g v) = boundaryProjectorAction g (spinLine v) := by
  obtain ⟨w, hw⟩ := boundaryProjectorAction_exists_sphere g v
  have hw' : boundarySphereAction g v = w := by
    apply Subtype.ext
    change projToVec (boundaryProjectorAction g (spinLine v)) = w.val
    rw [← hw, projToVec_spinLine]
  rw [hw', hw]

theorem boundarySphereAction_one (v : BisectorSphere) : boundarySphereAction 1 v = v := by
  apply spinLine_injective
  rw [spinLine_boundarySphereAction, boundaryProjectorAction]
  simp [bisectorHyperbolicAction, spinLine_trace]

theorem boundarySphereAction_mul (g h : BisectorSL2) (v : BisectorSphere) :
    boundarySphereAction (g * h) v = boundarySphereAction g (boundarySphereAction h v) := by
  apply spinLine_injective
  rw [spinLine_boundarySphereAction, spinLine_boundarySphereAction,
    spinLine_boundarySphereAction]
  let X := bisectorHyperbolicAction h (spinLine v)
  let c := X.trace
  have hc : c ≠ 0 := (boundaryProjectorAction_trace_pos h v).2
  have hY : bisectorHyperbolicAction g (c⁻¹ • X) =
      c⁻¹ • bisectorHyperbolicAction (g * h) (spinLine v) := by
    simp [X, bisectorHyperbolicAction, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  have hT := (boundaryProjectorAction_trace_pos (g * h) v).2
  change (bisectorHyperbolicAction (g * h) (spinLine v)).trace⁻¹ •
      bisectorHyperbolicAction (g * h) (spinLine v) =
    (bisectorHyperbolicAction g (c⁻¹ • X)).trace⁻¹ • bisectorHyperbolicAction g (c⁻¹ • X)
  rw [hY, Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  congr 1
  field_simp [hc, hT]

theorem boundarySphereAction_continuous (g : BisectorSL2) :
    Continuous (boundarySphereAction g) := by
  apply Continuous.subtype_mk
  refine projToVec_continuous.comp ?_
  rw [continuous_iff_continuousAt]
  intro z
  exact (boundary_projector_action_continuousAt_line g z).comp
    boundary_spinLine_continuous.continuousAt

theorem boundarySphereAction_bijective (g : BisectorSL2) :
    Function.Bijective (boundarySphereAction g) :=
  Function.bijective_iff_has_inverse.mpr ⟨boundarySphereAction g⁻¹,
    fun v => by rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one],
    fun v => by rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]⟩

/-- Set-level conformal transformation on `BisectorSphere`. -/
theorem boundary_conformal_set {Γ : Subgroup BisectorSL2} {δ : ℝ}
    {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (u : Γ) {E : Set BisectorSphere}
    (hE : MeasurableSet E) :
    ν (boundarySphereAction u.val⁻¹ '' E) =
      ∫⁻ z in E, ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) z.val) ∂ν := by
  let _ : MeasurableSpace BisectorMatrix := borel _
  let _ : BorelSpace BisectorMatrix := ⟨rfl⟩
  let S : Set BisectorMatrix := projToVec ⁻¹' (Subtype.val '' E)
  have hSph : IsClosed (BisectorSphere : Set (EuclideanSpace ℝ (Fin 3))) :=
    isClosed_eq (continuous_id.dist continuous_const) continuous_const
  have hS : MeasurableSet S :=
    (hSph.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      hE).preimage projToVec_continuous.measurable
  have hmap := congrArg (fun μ : Measure BisectorMatrix => μ S) (boundary_conformal_map_eq hν u)
  have hL : (fun z : BisectorSphere => boundaryProjectorAction u.val (spinLine z)) ⁻¹' S =
      boundarySphereAction u.val⁻¹ '' E := by
    ext z
    simp only [Set.mem_preimage, S, ← spinLine_boundarySphereAction, projToVec_spinLine,
      Set.mem_image, Subtype.val_inj, exists_eq_right]
    constructor
    · intro hz
      exact ⟨boundarySphereAction u.val z, hz, by
        rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
  have hR : spinLine ⁻¹' S = E := by
    ext z
    simp [S, projToVec_spinLine]
  rw [Measure.map_apply (by
        apply Continuous.measurable
        apply continuous_iff_continuousAt.mpr
        intro z
        exact (boundary_projector_action_continuousAt_line u.val z).comp
          boundary_spinLine_continuous.continuousAt) hS,
    Measure.map_apply boundary_spinLine_continuous.measurable hS,
    hL, hR, withDensity_apply _ hE] at hmap
  exact hmap

/-- Pushforward of a conformal measure by `boundarySphereAction`. -/
theorem boundary_conformal_map_sphere {Γ : Subgroup BisectorSL2} {δ : ℝ}
    {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (u : Γ) :
    Measure.map (boundarySphereAction u.val) ν =
      ν.withDensity (fun z => ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) z.val)) := by
  ext E hE
  rw [Measure.map_apply (boundarySphereAction_continuous u.val).measurable hE,
    withDensity_apply _ hE, ← boundary_conformal_set hν u hE]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · intro hz
    exact ⟨boundarySphereAction u.val z, hz, by
      rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]

/-- Nonnegative change-of-variables formula for `boundarySphereAction`. -/
theorem boundary_conformal_lintegral {Γ : Subgroup BisectorSL2} {δ : ℝ}
    {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (u : Γ) {f : BisectorSphere → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ w, f (boundarySphereAction u.val w) ∂ν) =
      ∫⁻ z, ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) z.val) * f z ∂ν := by
  have hp : boundaryShiftPoint u.val ∈ bkH3 :=
    bkH3Act_mem u.val (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  have hK : Measurable (fun z : BisectorSphere =>
      ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) z.val)) :=
    (boundary_poisson_continuous δ _ hp).measurable.ennreal_ofReal
  (rw [← lintegral_map hf (boundarySphereAction_continuous u.val).measurable,
    boundary_conformal_map_sphere hν u, lintegral_withDensity_eq_lintegral_mul ν hK hf]; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })))

theorem orbitalPair_eq_trace_mul_spinLine_neg (z : BKH3Coordinates) (v : BisectorSphere) :
    orbitalPair z (spinLine v) = (h3Chart z * spinLine (sphereNeg v)).trace.re := by
  rw [spinLine_neg]
  simp only [orbitalPair, Matrix.det_fin_two, Matrix.add_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.trace_fin_two, Fin.sum_univ_two,
    Complex.sub_re, Complex.add_re, Complex.mul_re]
  norm_num
  have htr : (spinLine v 0 0 + spinLine v 1 1) = 1 := by
    simpa [Matrix.trace_fin_two] using spinLine_trace v
  have hdet := spinLine_det v
  rw [Matrix.det_fin_two] at hdet
  have h1 := congrArg Complex.re htr
  have h2 := congrArg Complex.im htr
  have h3 := congrArg Complex.re hdet
  have h4 := congrArg Complex.im hdet
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
  grind only

theorem orbitalPair_origin_eq_trace (Y : BisectorMatrix) :
    orbitalPair (0, 1) Y = Y.trace.re := by
  have h₀ : h3Chart (0, 1) = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  rw [orbitalPair, h₀]
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

private lemma bisectorCartanDiagonal_sq (t : ℝ) :
    bisectorCartanDiagonal t * bisectorCartanDiagonal t =
      !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bisectorCartanDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [← Complex.exp_add]; congr 1; ring

private lemma bisectorCartanDiagonal_conjTranspose (t : ℝ) :
    (bisectorCartanDiagonal t)ᴴ = bisectorCartanDiagonal t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bisectorCartanDiagonal, Matrix.conjTranspose_apply] <;>
    rw [← Complex.exp_conj] <;> simp [map_ofNat]

private lemma bisectorTwistDiagonal_unitary (u : ℝ) :
    bisectorTwistDiagonal u * (bisectorTwistDiagonal u)ᴴ = 1 ∧
      (bisectorTwistDiagonal u)ᴴ * bisectorTwistDiagonal u = 1 := by
  have hz : Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) = 1 := by
    rw [Complex.mul_conj',
      show (2 : ℂ) * (Real.pi : ℂ) * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have hz' : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) *
      Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) = 1 := by
    rw [mul_comm, hz]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [bisectorTwistDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hz, hz']

theorem bisectorCartan_left_gram (A : BisectorCartan) (g : BisectorSL2) :
    (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.left g) +
        (Real.exp (-A.radial g) : ℂ) • spinLine (sphereNeg (A.left g)) := by
  by_cases hp : 0 < A.radial g
  · let L := bisectorEulerSection (A.left g)
    let R := bisectorEulerSection (A.right g)
    let D := bisectorCartanDiagonal (A.radial g)
    let T := bisectorTwistDiagonal (A.twist g)
    have hL := bisectorEulerSection_unitary (A.left g)
    have hR := bisectorEulerSection_unitary (A.right g)
    have hT := bisectorTwistDiagonal_unitary (A.twist g)
    have h1 : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ = L * (D * D) * Lᴴ := by
      rw [A.decomposition g hp]
      calc (L * D * T * Rᴴ) * (L * D * T * Rᴴ)ᴴ
          = L * D * T * (Rᴴ * R) * Tᴴ * Dᴴ * Lᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = L * D * (T * Tᴴ) * Dᴴ * Lᴴ := by
            rw [hR.2, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = L * (D * D) * Lᴴ := by
            rw [hT.1, Matrix.mul_one, bisectorCartanDiagonal_conjTranspose]
            (simp only [Matrix.mul_assoc]; dsimp only [Kontorovich.ApollonianLocalGlobal.bisectorCartanDiagonal]; rfl)
    have hD : D * D = (Real.exp (A.radial g) : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-A.radial g) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
      rw [bisectorCartanDiagonal_sq]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h1, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL.1, bisectorEulerSection_projector,
      spinLine_neg]
  · have hr : A.radial g = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg g)
    have hgu : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 := by
      by_contra hn
      exact hp ((A.radial_pos g).2 hn)
    have hinv : (g : BisectorMatrix)ᴴ = ((g⁻¹ : BisectorSL2) : BisectorMatrix) := by
      have h := congrArg (fun M => M * ((g⁻¹ : BisectorSL2) : BisectorMatrix)) hgu
      have hgmul : (g : BisectorMatrix) * ((g⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
        change ((g * g⁻¹ : BisectorSL2) : BisectorMatrix) = 1
        simp
      rwa [Matrix.mul_assoc, hgmul, Matrix.mul_one, Matrix.one_mul] at h
    have hgg : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ = 1 := by
      rw [hinv]
      change ((g * g⁻¹ : BisectorSL2) : BisectorMatrix) = 1
      simp
    rw [hgg, hr, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, one_smul,
      spinLine_neg, add_sub_cancel]

theorem bisectorCartan_right_gram (A : BisectorCartan) (g : BisectorSL2) :
    (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.right g) +
        (Real.exp (-A.radial g) : ℂ) • spinLine (sphereNeg (A.right g)) := by
  by_cases hp : 0 < A.radial g
  · let L := bisectorEulerSection (A.left g)
    let R := bisectorEulerSection (A.right g)
    let D := bisectorCartanDiagonal (A.radial g)
    let T := bisectorTwistDiagonal (A.twist g)
    have hL := bisectorEulerSection_unitary (A.left g)
    have hR := bisectorEulerSection_unitary (A.right g)
    have hT := bisectorTwistDiagonal_unitary (A.twist g)
    have hTD : Tᴴ * (D * D) * T = D * D := by
      have hcomm : Tᴴ * (D * D) = (D * D) * Tᴴ := by
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [T, D, bisectorTwistDiagonal, bisectorCartanDiagonal, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm]
      rw [hcomm, Matrix.mul_assoc, hT.2, Matrix.mul_one]
    have h1 : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = R * (D * D) * Rᴴ := by
      rw [A.decomposition g hp]
      calc (L * D * T * Rᴴ)ᴴ * (L * D * T * Rᴴ)
          = R * Tᴴ * Dᴴ * (Lᴴ * L) * D * T * Rᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = R * (Tᴴ * (D * D) * T) * Rᴴ := by
            rw [hL.2, Matrix.mul_one, bisectorCartanDiagonal_conjTranspose]
            (simp only [Matrix.mul_assoc]; dsimp only [Kontorovich.ApollonianLocalGlobal.bisectorCartanDiagonal]; rfl)
        _ = R * (D * D) * Rᴴ := by rw [hTD]
    have hD : D * D = (Real.exp (A.radial g) : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-A.radial g) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
      rw [bisectorCartanDiagonal_sq]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h1, hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR.1, bisectorEulerSection_projector,
      spinLine_neg]
  · have hr : A.radial g = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg g)
    have hgu : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = 1 := by
      by_contra hn
      exact hp ((A.radial_pos g).2 hn)
    rw [hgu, hr, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, one_smul,
      spinLine_neg, add_sub_cancel]

private lemma bisectorCartan_conj_south (A : BisectorCartan) (g : BisectorSL2)
    (hp : 0 < A.radial g) :
    (g : BisectorMatrix)ᴴ * spinLine (sphereNeg (A.left g)) * (g : BisectorMatrix) =
      (Real.exp (-A.radial g) : ℂ) • spinLine (sphereNeg (A.right g)) := by
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let D := bisectorCartanDiagonal (A.radial g)
  let T := bisectorTwistDiagonal (A.twist g)
  have hL := bisectorEulerSection_unitary (A.left g)
  have hR := bisectorEulerSection_unitary (A.right g)
  have hT := bisectorTwistDiagonal_unitary (A.twist g)
  have hS : spinLine (sphereNeg (A.left g)) = L * !![0, 0; 0, 1] * Lᴴ := by
    rw [spinLine_neg, ← bisectorEulerSection_projector (A.left g)]
    rw [show (!![0, 0; 0, 1] : BisectorMatrix) = 1 - !![1, 0; 0, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL.1]
  have hS' : spinLine (sphereNeg (A.right g)) = R * !![0, 0; 0, 1] * Rᴴ := by
    rw [spinLine_neg, ← bisectorEulerSection_projector (A.right g)]
    rw [show (!![0, 0; 0, 1] : BisectorMatrix) = 1 - !![1, 0; 0, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR.1]
  have hJ : Tᴴ * D * !![0, 0; 0, 1] * D * T =
      (Real.exp (-A.radial g) : ℂ) • (!![0, 0; 0, 1] : BisectorMatrix) := by
    have hz : Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I)) = 1 := by
      rw [Complex.mul_conj',
        show (2 : ℂ) * (Real.pi : ℂ) * (A.twist g : ℂ) = ((2 * Real.pi * A.twist g : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I]
      simp
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [T, D, bisectorTwistDiagonal, bisectorCartanDiagonal, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two]
    calc Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I) *
          Complex.exp (-(A.radial g : ℂ) / 2) * Complex.exp (-(A.radial g : ℂ) / 2) *
          (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I))
        = (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I) *
            (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (A.twist g : ℂ) * Complex.I))) *
          (Complex.exp (-(A.radial g : ℂ) / 2) * Complex.exp (-(A.radial g : ℂ) / 2)) := by ring
      _ = Complex.exp (-(A.radial g : ℂ)) := by
          rw [hz, one_mul, ← Complex.exp_add]
          congr 1; ring
  have hD : Dᴴ = D := bisectorCartanDiagonal_conjTranspose (A.radial g)
  rw [A.decomposition g hp, hS, hS']
  calc (L * D * T * Rᴴ)ᴴ * (L * !![0, 0; 0, 1] * Lᴴ) * (L * D * T * Rᴴ)
      = R * (Tᴴ * D * (Lᴴ * L) * !![0, 0; 0, 1] * (Lᴴ * L) * D * T) * Rᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
    _ = R * (Tᴴ * D * !![0, 0; 0, 1] * D * T) * Rᴴ := by
        rw [hL.2, Matrix.mul_one, Matrix.mul_one]
    _ = (Real.exp (-A.radial g) : ℂ) • (R * !![0, 0; 0, 1] * Rᴴ) := by
        rw [hJ, Matrix.mul_smul, Matrix.smul_mul]

/-- Geodesic ray element starting at `(0, 1)` toward `z` at hyperbolic distance `t`. -/
def boundaryRaySpin (z : BisectorSphere) (t : ℝ) : BisectorSL2 :=
  Matrix.SpecialLinearGroup.mk
    (bisectorEulerSection z * bisectorCartanDiagonal t) (by
      have hU : (bisectorEulerSection z).det = 1 := by
        have h1 : (bisectorEulerSection z * (bisectorEulerSection z)ᴴ).det = 1 := by
          rw [(bisectorEulerSection_unitary z).1, Matrix.det_one]
        have hd := congrArg (fun M : BisectorMatrix => M 0 0) (bisectorEulerSection_unitary z).1
        let a := (bisectorEulerSection z) 0 0
        let b := (bisectorEulerSection z) 1 0
        have heq01 : (bisectorEulerSection z) 0 1 = -star b := by
          simp [bisectorEulerSection, b]
        have heq11 : (bisectorEulerSection z) 1 1 = star a := by
          simp [bisectorEulerSection, a]
        have hd' : a * star a + (-star b) * star (-star b) = 1 := by
          simpa [a, b, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
            heq01] using hd
        rw [Matrix.det_fin_two]
        change a * (bisectorEulerSection z) 1 1 - (bisectorEulerSection z) 0 1 * b = 1
        rw [heq01, heq11]
        have hd'' : a * star a + b * star b = 1 := by
          simpa [star_neg, star_star, mul_comm] using hd'
        linear_combination hd''
      have hD : (bisectorCartanDiagonal t).det = 1 := by
        rw [Matrix.det_fin_two]
        simp [bisectorCartanDiagonal]
        rw [← Complex.exp_add, show (t : ℂ) / 2 + -(t : ℂ) / 2 = 0 by ring, Complex.exp_zero]
      rw [Matrix.det_mul, hU, hD, mul_one])

/-- Point on the geodesic ray from `(0, 1)` toward `z` at hyperbolic distance `t`. -/
def boundaryRayPoint (z : BisectorSphere) (t : ℝ) : BKH3Coordinates :=
  bkH3Act (boundaryRaySpin z t) (0, 1)

theorem boundaryRayPoint_mem (z : BisectorSphere) (t : ℝ) : boundaryRayPoint z t ∈ bkH3 :=
  bkH3Act_mem _ (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)

theorem h3Chart_boundaryRayPoint (z : BisectorSphere) (t : ℝ) :
    h3Chart (boundaryRayPoint z t) =
      (Real.exp t : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • spinLine (sphereNeg z) := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have h₀ : h3Chart (0, 1) = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  rw [boundaryRayPoint, h3Chart_action _ ho, h₀]
  change (bisectorEulerSection z * bisectorCartanDiagonal t) * 1 *
      (bisectorEulerSection z * bisectorCartanDiagonal t)ᴴ = _
  rw [Matrix.mul_one, Matrix.conjTranspose_mul, bisectorCartanDiagonal_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (bisectorCartanDiagonal t), bisectorCartanDiagonal_sq]
  have hD : !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)] =
      (Real.exp t : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-t) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, bisectorEulerSection_projector,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (bisectorEulerSection_unitary z).1,
    ← Matrix.mul_assoc, bisectorEulerSection_projector, spinLine_neg]

theorem boundaryRayPoint_continuous (z : BisectorSphere) : Continuous (boundaryRayPoint z) := by
  let M (t : ℝ) : BisectorMatrix :=
    (Real.exp t : ℂ) • spinLine z + (Real.exp (-t) : ℂ) • spinLine (sphereNeg z)
  have hM : Continuous M := by unfold M; fun_prop
  have heq (t : ℝ) : boundaryRayPoint z t =
      (M t 0 1 * ((1 / (M t 1 1).re : ℝ) : ℂ), 1 / (M t 1 1).re) := by
    have hm := h3Chart_boundaryRayPoint z t
    change h3Chart (boundaryRayPoint z t) = M t at hm
    have hy : 0 < (boundaryRayPoint z t).2 := boundaryRayPoint_mem z t
    have h11 : (M t 1 1).re = 1 / (boundaryRayPoint z t).2 := by
      rw [← hm]; rfl
    have h01 : M t 0 1 = (boundaryRayPoint z t).1 / ((boundaryRayPoint z t).2 : ℂ) := by
      rw [← hm]; rfl
    apply Prod.ext
    · rw [h11, h01, one_div_one_div, div_mul_cancel₀]
      exact_mod_cast hy.ne'
    · rw [h11, one_div_one_div]
  have h11_ne (t : ℝ) : (M t 1 1).re ≠ 0 := by
    have hm := h3Chart_boundaryRayPoint z t
    change h3Chart (boundaryRayPoint z t) = M t at hm
    rw [← hm]
    change 1 / (boundaryRayPoint z t).2 ≠ 0
    exact (one_div_pos.mpr (boundaryRayPoint_mem z t)).ne'
  rw [show boundaryRayPoint z = fun t =>
      (M t 0 1 * ((1 / (M t 1 1).re : ℝ) : ℂ), 1 / (M t 1 1).re) from funext heq]
  have h01c : Continuous (fun t => M t 0 1) := by
    change Continuous (fun t => (fun A : BisectorMatrix => A 0 1) (M t))
    exact (continuous_apply 1 |>.comp (continuous_apply 0)).comp hM
  have h11c : Continuous (fun t => (M t 1 1).re) := by
    change Continuous (fun t => Complex.re ((fun A : BisectorMatrix => A 1 1) (M t)))
    exact Continuous.comp Complex.continuous_re (Continuous.matrix_elem hM 1 1)
  exact (h01c.mul (Complex.continuous_ofReal.comp (continuous_const.div h11c h11_ne))).prodMk
    (continuous_const.div h11c h11_ne)

theorem orbitalPair_boundaryRayPoint (z w : BisectorSphere) (t : ℝ) :
    orbitalPair (boundaryRayPoint z t) (spinLine w) =
      Real.exp t * (dist z w ^ 2 / 4) + Real.exp (-t) * (1 - dist z w ^ 2 / 4) := by
  have hdneg : dist (sphereNeg z) (sphereNeg w) = dist z w := by
    change dist (-z.val) (-w.val) = dist z.val w.val
    exact dist_neg_neg _ _
  rw [orbitalPair_eq_trace_mul_spinLine_neg, h3Chart_boundaryRayPoint, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    spinLine_mul_neg_trace_re, spinLine_mul_trace_re, hdneg]

private lemma app_orbitalPair_covariant (z : BKH3Coordinates) (hz : z ∈ bkH3)
    (g : BKH3Spin) (X : BisectorMatrix) :
    orbitalPair (bkH3Act g z) (bisectorHyperbolicAction g X) = orbitalPair z X := by
  have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction g Y).det = Y.det := by
    simp [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose, g.det_coe]
  have add : bisectorHyperbolicAction g (h3Chart z) + bisectorHyperbolicAction g X =
      bisectorHyperbolicAction g (h3Chart z + X) := by
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  rw [orbitalPair, h3Chart_action g hz, add, hd, hd, hd, orbitalPair]

theorem orbitalPair_boundaryRayPoint_covariant (z : BisectorSphere) (t : ℝ)
    (g : BisectorSL2) (v : BisectorSphere) :
    orbitalPair (bkH3Act g⁻¹ (boundaryRayPoint z t)) (spinLine v) =
      orbitalPair (bkH3Act g⁻¹ (0, 1)) (spinLine v) *
        orbitalPair (boundaryRayPoint z t) (spinLine (boundarySphereAction g v)) := by
  have hp := boundaryRayPoint_mem z t
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  let X := bisectorHyperbolicAction g (spinLine v)
  let c := X.trace.re
  have htr := boundaryProjectorAction_trace_pos g v
  have hc : c = orbitalPair (bkH3Act g⁻¹ (0, 1)) (spinLine v) := by
    have hcov := app_orbitalPair_covariant (bkH3Act g⁻¹ (0, 1)) (bkH3Act_mem _ ho) g (spinLine v)
    rw [← bkH3Act_mul _ _ ho, mul_inv_cancel, bkH3Act_one ho, orbitalPair_origin_eq_trace] at hcov
    (expose_names; exact Eq.symm (Real.ext_cauchy (congrArg Real.cauchy (id (Eq.symm hcov)))))
  have hHerm : Xᴴ = X := by
    simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      spinLine_hermitian v]
  have hIm : X.trace.im = 0 := by
    have he0 : (X 0 0).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm
      simp at h; linarith
    have he1 : (X 1 1).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm
      simp at h; linarith
    simp [Matrix.trace_fin_two, he0, he1]
  have hXc : X.trace = (c : ℂ) := Complex.ext rfl hIm
  have hline : spinLine (boundarySphereAction g v) = (c⁻¹ : ℂ) • X := by
    rw [spinLine_boundarySphereAction, boundaryProjectorAction, hXc]
  rw [hline, show (c⁻¹ : ℂ) = ((c⁻¹ : ℝ) : ℂ) by push_cast; rfl, orbitalPair_scale]
  have hcov2 := app_orbitalPair_covariant (bkH3Act g⁻¹ (boundaryRayPoint z t)) (bkH3Act_mem _ hp)
    g (spinLine v)
  rw [← bkH3Act_mul _ _ hp, mul_inv_cancel, bkH3Act_one hp] at hcov2
  change _ = orbitalPair (bkH3Act g⁻¹ (0, 1)) (spinLine v) *
    (c⁻¹ * orbitalPair (boundaryRayPoint z t) X)
  rw [hcov2, ← hc, mul_inv_cancel_left₀ htr.1.ne']

/-- Ray-Shadow Upper Bound for any conformal probability measure. -/
theorem conformal_ray_cap_le {Γ : Subgroup BisectorSL2} {δ : ℝ} (hδ : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (z : BisectorSphere) {t : ℝ} (_ht : 0 < t)
    (g : Γ) :
    (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
      (5 / 4 : ℝ) ^ δ * Real.exp (-t * δ) *
        psPoissonIntegral δ ν (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) := by
  let E := bisectorCap z (Real.exp (-t))
  let F := boundarySphereAction g.val⁻¹ '' E
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hF : MeasurableSet F := by
    have hpre : F = (boundarySphereAction g.val) ⁻¹' E := by
      ext v
      simp only [F, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
      · intro hv
        exact ⟨boundarySphereAction g.val v, hv, by
          rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]⟩
    rw [hpre]
    exact (boundarySphereAction_continuous g.val).measurable hE
  have hconf := boundary_conformal_set hν g⁻¹ hF
  have him : boundarySphereAction (g⁻¹).val⁻¹ '' F = E := by
    rw [Subgroup.coe_inv, inv_inv]
    ext w
    simp only [F, Set.mem_image]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      rwa [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
    · intro hw
      exact ⟨boundarySphereAction g.val⁻¹ w, ⟨w, hw, rfl⟩, by
        rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]⟩
  rw [him] at hconf
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hp := boundaryRayPoint_mem z t
  have hpw : ∀ v ∈ F, psKernel δ (boundaryShiftPoint g⁻¹.val) v.val ≤
      (5 / 4 : ℝ) ^ δ * Real.exp (-t * δ) *
        psKernel δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) v.val := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hgw : boundarySphereAction g.val (boundarySphereAction g.val⁻¹ w) = w := by
      rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
    have hpair := orbitalPair_boundaryRayPoint_covariant z t g.val (boundarySphereAction g.val⁻¹ w)
    rw [hgw] at hpair
    have h1 : 0 < orbitalPair (bkH3Act g.val⁻¹ (0, 1))
        (spinLine (boundarySphereAction g.val⁻¹ w)) := by
      rw [orbitalPair_line _ (bkH3Act_mem _ ho)]
      exact div_pos (ps_q_pos _ (bkH3Act_mem _ ho)) (bkH3Act_mem _ ho)
    have h2 : 0 < orbitalPair (bkH3Act g.val⁻¹ (boundaryRayPoint z t))
        (spinLine (boundarySphereAction g.val⁻¹ w)) := by
      rw [orbitalPair_line _ (bkH3Act_mem _ hp)]
      exact div_pos (ps_q_pos _ (bkH3Act_mem _ hp)) (bkH3Act_mem _ hp)
    have h3 : orbitalPair (boundaryRayPoint z t) (spinLine w) ≤ (5 / 4 : ℝ) * Real.exp (-t) := by
      rw [orbitalPair_boundaryRayPoint]
      have hdist : dist z w < Real.exp (-t) := by simpa [E, bisectorCap, dist_comm] using hw
      have hsq : dist z w ^ 2 ≤ Real.exp (-t) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdist.le 2
      have hlin : Real.exp t * (dist z w ^ 2 / 4) ≤ Real.exp (-t) / 4 := by
        calc Real.exp t * (dist z w ^ 2 / 4)
            ≤ Real.exp t * (Real.exp (-t) ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num))
                (Real.exp_pos _).le
          _ = Real.exp (-t) / 4 := by
              rw [pow_two, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, one_mul]
      have hneg : Real.exp (-t) * (1 - dist z w ^ 2 / 4) ≤ Real.exp (-t) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity))
      linarith
    have hpos3 : 0 < orbitalPair (boundaryRayPoint z t) (spinLine w) := by
      rw [orbitalPair_line _ hp]
      exact div_pos (ps_q_pos _ hp) hp
    have hratio : (orbitalPair (bkH3Act g.val⁻¹ (0, 1))
        (spinLine (boundarySphereAction g.val⁻¹ w))) ^ (-δ) =
        (orbitalPair (boundaryRayPoint z t) (spinLine w)) ^ δ *
        (orbitalPair (bkH3Act g.val⁻¹ (boundaryRayPoint z t))
          (spinLine (boundarySphereAction g.val⁻¹ w))) ^ (-δ) := by
      rw [hpair, Real.mul_rpow h1.le hpos3.le, Real.rpow_neg hpos3.le,
        mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos3 δ).ne', mul_one]
    change psKernel δ (bkH3Act g.val⁻¹ (0, 1)) (boundarySphereAction g.val⁻¹ w).val ≤ _
    rw [← orbitalPair_ratio _ (bkH3Act_mem _ ho), ← orbitalPair_ratio _ (bkH3Act_mem _ hp),
      abs_of_pos h1, abs_of_pos h2, hratio]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h2.le _)
    calc (orbitalPair (boundaryRayPoint z t) (spinLine w)) ^ δ
        ≤ ((5 / 4 : ℝ) * Real.exp (-t)) ^ δ := Real.rpow_le_rpow hpos3.le h3 hδ.le
      _ = (5 / 4 : ℝ) ^ δ * Real.exp (-t * δ) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
  have hmono : ν E ≤ ENNReal.ofReal ((5 / 4 : ℝ) ^ δ * Real.exp (-t * δ)) *
      ∫⁻ v, ENNReal.ofReal (psKernel δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) v.val) ∂ν := by
    rw [hconf, ← lintegral_const_mul _
      (boundary_poisson_continuous δ _ (bkH3Act_mem _ hp)).measurable.ennreal_ofReal]
    refine (setLIntegral_mono' hF fun v hv => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpw v hv)
  have hpi : (∫⁻ v, ENNReal.ofReal (psKernel δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) v.val) ∂ν) =
      ENNReal.ofReal (psPoissonIntegral δ ν (bkH3Act g.val⁻¹ (boundaryRayPoint z t))) := by
    have hc := boundary_poisson_continuous δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t))
      (bkH3Act_mem g.val⁻¹ hp)
    have hint : Integrable (fun v : BisectorSphere =>
        psKernel δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) v.val) ν :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hnn : ∀ v : BisectorSphere,
        0 ≤ psKernel δ (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) v.val :=
      fun _ => (Real.exp_pos _).le
    rw [psPoissonIntegral]
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm
  rw [hpi, ← ENNReal.ofReal_mul (by positivity)] at hmono
  have hpi_nn : 0 ≤ psPoissonIntegral δ ν (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono).trans
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) hpi_nn)).le

/-- Direct Cartan Shadow Upper Bound for any conformal probability measure. -/
theorem conformal_cartan_shadow_le {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    {δ : ℝ} (hδ : 0 < δ) {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (g : Γ) {R : ℝ} (_hR : 0 ≤ R) :
    (ν (bisectorCap (A.left g.val) (R * Real.exp (-A.radial g.val)))).toReal ≤
      (1 + R ^ 2 / 4) ^ δ * Real.exp (-δ * A.radial g.val) := by
  let E := bisectorCap (A.left g.val) (R * Real.exp (-A.radial g.val))
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hconf := boundary_conformal_set hν g hE
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hlow : ∀ w ∈ E, (1 + R ^ 2 / 4) ^ (-δ) * Real.exp (δ * A.radial g.val) ≤
      psKernel δ (boundaryShiftPoint g.val) w.val := by
    intro w hw
    have hcov := app_orbitalPair_covariant (bkH3Act g.val (0, 1)) (bkH3Act_mem _ ho)
      g.val⁻¹ (spinLine w)
    rw [← bkH3Act_mul _ _ ho, inv_mul_cancel, bkH3Act_one ho,
      orbitalPair_origin_eq_trace] at hcov
    have hcyc : (bisectorHyperbolicAction g.val⁻¹ (spinLine w)).trace =
        (((g.val⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
          ((g.val⁻¹ : BisectorSL2) : BisectorMatrix) * spinLine w).trace := by
      rw [bisectorHyperbolicAction, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hgram : ((g.val⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
        ((g.val⁻¹ : BisectorSL2) : BisectorMatrix) =
        (Real.exp (-A.radial g.val) : ℂ) • spinLine (A.left g.val) +
          (Real.exp (A.radial g.val) : ℂ) • spinLine (sphereNeg (A.left g.val)) := by
      have hinv : ((g.val⁻¹ : BisectorSL2) : BisectorMatrix) * (g.val : BisectorMatrix) = 1 := by
        change ((g.val⁻¹ * g.val : BisectorSL2) : BisectorMatrix) = 1; simp
      have hprod : ((g.val⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
          ((g.val⁻¹ : BisectorSL2) : BisectorMatrix) *
          ((g.val : BisectorMatrix) * (g.val : BisectorMatrix)ᴴ) = 1 := by
        calc _ = ((g.val⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ *
              (((g.val⁻¹ : BisectorSL2) : BisectorMatrix) * (g.val : BisectorMatrix)) *
              (g.val : BisectorMatrix)ᴴ := by simp [Matrix.mul_assoc]
          _ = ((g.val⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ * (g.val : BisectorMatrix)ᴴ := by
              rw [hinv, Matrix.mul_one]
          _ = ((g.val : BisectorMatrix) * ((g.val⁻¹ : BisectorSL2) : BisectorMatrix))ᴴ := by
              rw [Matrix.conjTranspose_mul]
          _ = 1 := by
              rw [show (g.val : BisectorMatrix) * ((g.val⁻¹ : BisectorSL2) : BisectorMatrix) = 1 by
                change ((g.val * g.val⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp,
                Matrix.conjTranspose_one]
      have hid : ((Real.exp (-A.radial g.val) : ℂ) • spinLine (A.left g.val) +
          (Real.exp (A.radial g.val) : ℂ) • spinLine (sphereNeg (A.left g.val))) *
          ((g.val : BisectorMatrix) * (g.val : BisectorMatrix)ᴴ) = 1 := by
        rw [bisectorCartan_left_gram A g.val]
        have hs1 : spinLine (A.left g.val) * spinLine (A.left g.val) = spinLine (A.left g.val) := by
          rw [← bisectorEulerSection_projector (A.left g.val)]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (bisectorEulerSection (A.left g.val))ᴴ,
            (bisectorEulerSection_unitary _).2, Matrix.one_mul]
          have hJ : (!![1, 0; 0, 0] : BisectorMatrix) * !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [← Matrix.mul_assoc (!![1, 0; 0, 0] : BisectorMatrix) (!![1, 0; 0, 0] : BisectorMatrix), hJ]
        have hs12 : spinLine (A.left g.val) * spinLine (sphereNeg (A.left g.val)) = 0 := by
          rw [spinLine_neg, mul_sub, mul_one, hs1, sub_self]
        have hs21 : spinLine (sphereNeg (A.left g.val)) * spinLine (A.left g.val) = 0 := by
          rw [spinLine_neg, sub_mul, one_mul, hs1, sub_self]
        have hs2 : spinLine (sphereNeg (A.left g.val)) * spinLine (sphereNeg (A.left g.val)) =
            spinLine (sphereNeg (A.left g.val)) := by
          rw [spinLine_neg, sub_mul, one_mul, mul_sub, mul_one, hs1, sub_self, sub_zero]
        rw [add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs1, hs12, smul_zero, add_zero,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hs21, smul_zero, zero_add, hs2]
        rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one, one_smul, one_smul, spinLine_neg, add_sub_cancel]
      have hdet : IsUnit ((g.val : BisectorMatrix) * (g.val : BisectorMatrix)ᴴ) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, g.val.det_coe,
          Matrix.det_conjTranspose, g.val.det_coe, star_one, mul_one]
        exact isUnit_one
      exact hdet.mul_left_inj.mp (hprod.trans hid.symm)
    have hval : orbitalPair (bkH3Act g.val (0, 1)) (spinLine w) =
        Real.exp (-A.radial g.val) * (1 - dist (A.left g.val) w ^ 2 / 4) +
          Real.exp (A.radial g.val) * (dist (A.left g.val) w ^ 2 / 4) := by
      rw [← hcov, hcyc, hgram, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, spinLine_mul_trace_re,
        show (spinLine (sphereNeg (A.left g.val)) * spinLine w).trace.re =
          dist (A.left g.val) w ^ 2 / 4 by
          rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm]]
    have hdist : dist (A.left g.val) w < R * Real.exp (-A.radial g.val) := by
      simpa [E, bisectorCap, dist_comm] using hw
    have hle : orbitalPair (bkH3Act g.val (0, 1)) (spinLine w) ≤
        (1 + R ^ 2 / 4) * Real.exp (-A.radial g.val) := by
      rw [hval]
      have hsq : dist (A.left g.val) w ^ 2 ≤ (R * Real.exp (-A.radial g.val)) ^ 2 :=
        pow_le_pow_left₀ dist_nonneg hdist.le 2
      have h1 : Real.exp (-A.radial g.val) * (1 - dist (A.left g.val) w ^ 2 / 4) ≤
          Real.exp (-A.radial g.val) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity))
      have h2 : Real.exp (A.radial g.val) * (dist (A.left g.val) w ^ 2 / 4) ≤
          (R ^ 2 / 4) * Real.exp (-A.radial g.val) := by
        calc Real.exp (A.radial g.val) * (dist (A.left g.val) w ^ 2 / 4)
            ≤ Real.exp (A.radial g.val) * ((R * Real.exp (-A.radial g.val)) ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num))
                (Real.exp_pos _).le
          _ = (R ^ 2 / 4) * Real.exp (-A.radial g.val) := by
              rw [mul_pow, pow_two (Real.exp _)]
              calc Real.exp (A.radial g.val) *
                    (R ^ 2 * (Real.exp (-A.radial g.val) * Real.exp (-A.radial g.val)) / 4)
                  = (R ^ 2 / 4) * ((Real.exp (A.radial g.val) * Real.exp (-A.radial g.val)) *
                      Real.exp (-A.radial g.val)) := by ring
                _ = (R ^ 2 / 4) * Real.exp (-A.radial g.val) := by
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      linarith
    have hpos : 0 < orbitalPair (bkH3Act g.val (0, 1)) (spinLine w) := by
      rw [orbitalPair_line _ (bkH3Act_mem _ ho)]
      exact div_pos (ps_q_pos _ (bkH3Act_mem _ ho)) (bkH3Act_mem _ ho)
    change _ ≤ psKernel δ (bkH3Act g.val (0, 1)) w.val
    rw [← orbitalPair_ratio _ (bkH3Act_mem _ ho), abs_of_pos hpos]
    calc (1 + R ^ 2 / 4) ^ (-δ) * Real.exp (δ * A.radial g.val)
        = ((1 + R ^ 2 / 4) * Real.exp (-A.radial g.val)) ^ (-δ) := by
          rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, neg_mul, mul_neg,
            neg_neg, mul_comm (A.radial g.val) δ]
      _ ≤ (orbitalPair (bkH3Act g.val (0, 1)) (spinLine w)) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hδ.le)
  have hc_pos : 0 ≤ (1 + R ^ 2 / 4) ^ (-δ) * Real.exp (δ * A.radial g.val) := by positivity
  have hset : ENNReal.ofReal ((1 + R ^ 2 / 4) ^ (-δ) * Real.exp (δ * A.radial g.val)) * ν E ≤
      ν (boundarySphereAction g.val⁻¹ '' E) := by
    rw [hconf, ← setLIntegral_const E]
    refine setLIntegral_mono' hE fun w hw => ENNReal.ofReal_le_ofReal (hlow w hw)
  have hle1 : ν (boundarySphereAction g.val⁻¹ '' E) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top (hset.trans hle1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos, ENNReal.toReal_one] at hreal
  have hinv_pos : 0 < (1 + R ^ 2 / 4) ^ (-δ) * Real.exp (δ * A.radial g.val) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hreal (show 0 ≤ ((1 + R ^ 2 / 4) ^ (-δ) *
      Real.exp (δ * A.radial g.val))⁻¹ by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul, mul_one,
    mul_inv, ← Real.rpow_neg (by positivity), neg_neg, ← Real.exp_neg, ← neg_mul] at hmul
  exact hmul

/-- Direct Cartan Shadow Lower Bound for any conformal probability measure. -/
theorem conformal_cartan_shadow_ge {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    {δ : ℝ} (hδ : 0 < δ) {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (g : Γ) {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (-δ) * (ν (Set.univ \ bisectorCap (sphereNeg (A.right g.val)) ε)).toReal *
        Real.exp (-δ * A.radial g.val) ≤
      (ν (bisectorCap (A.left g.val) ((4 / ε + 1) * Real.exp (-A.radial g.val)))).toReal := by
  let E := Set.univ \ bisectorCap (sphereNeg (A.right g.val)) ε
  have hE : MeasurableSet E := MeasurableSet.univ.diff Metric.isOpen_ball.measurableSet
  have hconf := boundary_conformal_set hν g⁻¹ hE
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have him : boundarySphereAction (g⁻¹).val⁻¹ '' E ⊆
      bisectorCap (A.left g.val) ((4 / ε + 1) * Real.exp (-A.radial g.val)) := by
    rintro w ⟨v, hv, rfl⟩
    rw [Subgroup.coe_inv, inv_inv]
    change dist (boundarySphereAction g.val v) (A.left g.val) <
      (4 / ε + 1) * Real.exp (-A.radial g.val)
    by_cases hp : 0 < A.radial g.val
    · have hv' : ε ≤ dist v (sphereNeg (A.right g.val)) := by
        simpa [E, bisectorCap] using hv.2
      have htr : ((bisectorHyperbolicAction g.val (spinLine v)).trace).re =
          Real.exp (A.radial g.val) * (dist (sphereNeg (A.right g.val)) v ^ 2 / 4) +
            Real.exp (-A.radial g.val) * (1 - dist (sphereNeg (A.right g.val)) v ^ 2 / 4) := by
        have hcyc : (bisectorHyperbolicAction g.val (spinLine v)).trace =
            ((g.val : BisectorMatrix)ᴴ * (g.val : BisectorMatrix) * spinLine v).trace := by
          rw [bisectorHyperbolicAction, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        rw [hcyc, bisectorCartan_right_gram A g.val, Matrix.add_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          spinLine_mul_trace_re,
          show (spinLine (sphereNeg (A.right g.val)) * spinLine v).trace.re =
            dist (A.right g.val) v ^ 2 / 4 by
            rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm],
          dist_sphereNeg_sq]
        ring
      have htr_ge : Real.exp (A.radial g.val) * (ε ^ 2 / 4) ≤
          ((bisectorHyperbolicAction g.val (spinLine v)).trace).re := by
        rw [htr]
        have h1 : 0 ≤ 1 - dist (sphereNeg (A.right g.val)) v ^ 2 / 4 := by
          have hd := bisectorSphere_dist_le_two (sphereNeg (A.right g.val)) v
          nlinarith [dist_nonneg (x := sphereNeg (A.right g.val)) (y := v)]
        have hsq : ε ^ 2 ≤ dist (sphereNeg (A.right g.val)) v ^ 2 :=
          pow_le_pow_left₀ hε.le (by simpa [dist_comm] using hv') 2
        nlinarith [Real.exp_pos (A.radial g.val), Real.exp_pos (-A.radial g.val)]
      have hnum : (bisectorHyperbolicAction g.val (spinLine v) *
          spinLine (sphereNeg (A.left g.val))).trace.re ≤ Real.exp (-A.radial g.val) := by
        have hcyc : (bisectorHyperbolicAction g.val (spinLine v) *
            spinLine (sphereNeg (A.left g.val))).trace =
            (spinLine v * ((g.val : BisectorMatrix)ᴴ * spinLine (sphereNeg (A.left g.val)) *
              (g.val : BisectorMatrix))).trace := by
          rw [bisectorHyperbolicAction, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
            Matrix.mul_assoc, Matrix.mul_assoc]
        rw [hcyc, bisectorCartan_conj_south A g.val hp, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.re_ofReal_mul, spinLine_mul_trace_re,
          show dist v (sphereNeg (A.right g.val)) ^ 2 =
            4 - dist v (A.right g.val) ^ 2 by rw [dist_comm, dist_sphereNeg_sq, dist_comm]]
        have hd0 := dist_nonneg (x := v) (y := A.right g.val)
        have hd2 := bisectorSphere_dist_le_two v (A.right g.val)
        have hsq4 : dist v (A.right g.val) ^ 2 ≤ 4 := by nlinarith
        nlinarith [Real.exp_pos (-A.radial g.val), sq_nonneg (dist v (A.right g.val))]
      let X := bisectorHyperbolicAction g.val (spinLine v)
      let c := X.trace.re
      have hHerm : Xᴴ = X := by
        simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          spinLine_hermitian v]
      have hIm : X.trace.im = 0 := by
        have he0 : (X 0 0).im = 0 := by
          have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm
          simp at h; linarith
        have he1 : (X 1 1).im = 0 := by
          have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm
          simp at h; linarith
        simp [Matrix.trace_fin_two, he0, he1]
      have hXc : X.trace = (c : ℂ) := Complex.ext rfl hIm
      have hd_eq : dist (boundarySphereAction g.val v) (A.left g.val) ^ 2 / 4 =
          (X * spinLine (sphereNeg (A.left g.val))).trace.re / c := by
        rw [← spinLine_mul_neg_trace_re, spinLine_boundarySphereAction, boundaryProjectorAction,
          hXc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
          Complex.re_ofReal_mul, inv_mul_eq_div]
      have hd_le : dist (boundarySphereAction g.val v) (A.left g.val) ^ 2 ≤
          ((4 / ε) * Real.exp (-A.radial g.val)) ^ 2 := by
        have hc_ge : Real.exp (A.radial g.val) * (ε ^ 2 / 4) ≤ c := htr_ge
        have hc_pos_r : 0 < Real.exp (A.radial g.val) * (ε ^ 2 / 4) := by positivity
        have hdiv : (X * spinLine (sphereNeg (A.left g.val))).trace.re / c ≤
            Real.exp (-A.radial g.val) / (Real.exp (A.radial g.val) * (ε ^ 2 / 4)) :=
          div_le_div₀ (Real.exp_pos _).le hnum hc_pos_r hc_ge
        have heq : Real.exp (-A.radial g.val) / (Real.exp (A.radial g.val) * (ε ^ 2 / 4)) =
            ((4 / ε) * Real.exp (-A.radial g.val)) ^ 2 / 4 := by
          rw [Real.exp_neg (A.radial g.val)]
          field_simp [hε.ne', (Real.exp_pos (A.radial g.val)).ne']
        linarith
      have hdl := (sq_le_sq₀ dist_nonneg (by positivity)).mp hd_le
      linarith [Real.exp_pos (-A.radial g.val)]
    · have hr : A.radial g.val = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg g.val)
      rw [hr, neg_zero, Real.exp_zero, mul_one]
      have hv' : ε ≤ dist v (sphereNeg (A.right g.val)) := by
        simpa [E, bisectorCap] using hv.2
      have hle2 : ε ≤ 2 := hv'.trans (bisectorSphere_dist_le_two _ _)
      have h4e : 2 ≤ 4 / ε := by rw [le_div_iff₀ hε]; linarith
      have hd2 := bisectorSphere_dist_le_two (boundarySphereAction g.val v) (A.left g.val)
      linarith
  have hlow : ∀ v ∈ E, (2 : ℝ) ^ (-δ) * Real.exp (-δ * A.radial g.val) ≤
      psKernel δ (boundaryShiftPoint g⁻¹.val) v.val := by
    intro v _
    have hcov := app_orbitalPair_covariant (bkH3Act g.val⁻¹ (0, 1)) (bkH3Act_mem _ ho)
      g.val (spinLine v)
    rw [← bkH3Act_mul _ _ ho, mul_inv_cancel, bkH3Act_one ho,
      orbitalPair_origin_eq_trace] at hcov
    have hcyc : (bisectorHyperbolicAction g.val (spinLine v)).trace =
        ((g.val : BisectorMatrix)ᴴ * (g.val : BisectorMatrix) * spinLine v).trace := by
      rw [bisectorHyperbolicAction, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hle : orbitalPair (bkH3Act g.val⁻¹ (0, 1)) (spinLine v) ≤
        2 * Real.exp (A.radial g.val) := by
      rw [← hcov, hcyc, bisectorCartan_right_gram A g.val, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        spinLine_mul_trace_re,
        show (spinLine (sphereNeg (A.right g.val)) * spinLine v).trace.re =
          dist (A.right g.val) v ^ 2 / 4 by
          rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm]]
      have h1 : 1 - dist (A.right g.val) v ^ 2 / 4 ≤ 1 := sub_le_self _ (by positivity)
      have h2 : dist (A.right g.val) v ^ 2 / 4 ≤ 1 := by
        have hd := bisectorSphere_dist_le_two (A.right g.val) v
        nlinarith [dist_nonneg (x := A.right g.val) (y := v)]
      have hexp : Real.exp (-A.radial g.val) ≤ Real.exp (A.radial g.val) :=
        Real.exp_le_exp.mpr (by linarith [A.radial_nonneg g.val])
      nlinarith [Real.exp_pos (A.radial g.val), Real.exp_pos (-A.radial g.val)]
    have hpos : 0 < orbitalPair (bkH3Act g.val⁻¹ (0, 1)) (spinLine v) := by
      rw [orbitalPair_line _ (bkH3Act_mem _ ho)]
      exact div_pos (ps_q_pos _ (bkH3Act_mem _ ho)) (bkH3Act_mem _ ho)
    change _ ≤ psKernel δ (bkH3Act g.val⁻¹ (0, 1)) v.val
    rw [← orbitalPair_ratio _ (bkH3Act_mem _ ho), abs_of_pos hpos]
    calc (2 : ℝ) ^ (-δ) * Real.exp (-δ * A.radial g.val)
        = (2 * Real.exp (A.radial g.val)) ^ (-δ) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
            mul_comm (A.radial g.val) (-δ)]
      _ ≤ (orbitalPair (bkH3Act g.val⁻¹ (0, 1)) (spinLine v)) ^ (-δ) :=
          Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hδ.le)
  have hc_nonneg : 0 ≤ (2 : ℝ) ^ (-δ) * Real.exp (-δ * A.radial g.val) := by positivity
  have h1 : ENNReal.ofReal ((2 : ℝ) ^ (-δ) * Real.exp (-δ * A.radial g.val)) * ν E ≤
      ν (boundarySphereAction (g⁻¹).val⁻¹ '' E) := by
    rw [hconf, ← setLIntegral_const E]
    exact setLIntegral_mono' hE fun v hv => ENNReal.ofReal_le_ofReal (hlow v hv)
  have h2 := h1.trans (measure_mono him)
  have hreal := ENNReal.toReal_mono (measure_ne_top ν _) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg] at hreal
  nlinarith [hreal]

private lemma trace_hermitian_bounds {X : BisectorMatrix} (hX : bisectorHyperbolicPoint X)
    {H : ℝ} (hH : (X 0 0).re + (X 1 1).re ≤ H) (hH1 : 1 ≤ H) (v : BisectorSphere) :
    H⁻¹ ≤ (X * spinLine v).trace.re ∧ (X * spinLine v).trace.re ≤ H := by
  have he (i j : Fin 2) : star (X j i) = X i j := congrArg (fun M : BisectorMatrix => M i j) hX.1
  have h00im : (X 0 0).im = 0 := by
    have h := congrArg Complex.im (he 0 0); simp at h; linarith
  have h11im : (X 1 1).im = 0 := by
    have h := congrArg Complex.im (he 1 1); simp at h; linarith
  have h10 : X 1 0 = star (X 0 1) := (he 1 0).symm
  have hdetre : (X 0 0).re * (X 1 1).re - ((X 0 1).re ^ 2 + (X 0 1).im ^ 2) = 1 := by
    have h := congrArg Complex.re hX.2.2
    rw [Matrix.det_fin_two, h10] at h
    simp [Complex.sub_re, Complex.mul_re, h00im, h11im] at h
    linarith
  let m := ((X 0 0).re + (X 1 1).re) / 2
  let d := ((X 0 0).re - (X 1 1).re) / 2
  let a := (X 0 1).re
  let b := (X 0 1).im
  have hmr : m ^ 2 - (d ^ 2 + a ^ 2 + b ^ 2) = 1 := by
    dsimp [m, d, a, b]
    nlinarith [hdetre]
  have hmpos : 0 < m := by
    have h11pos : 0 < (X 1 1).re := by
      apply pos_of_mul_pos_left _ hX.2.1.le
      nlinarith [hdetre, sq_nonneg a, sq_nonneg b]
    dsimp [m]; linarith [hX.2.1, h11pos]
  let r := Real.sqrt (d ^ 2 + a ^ 2 + b ^ 2)
  have hr2 : r ^ 2 = d ^ 2 + a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hdot : |d * v.val 2 + a * v.val 0 + b * v.val 1| ≤ r := by
    have hv := bisectorSphere_coord_sq v
    have hcs : (d * v.val 2 + a * v.val 0 + b * v.val 1) ^ 2 ≤
        (d ^ 2 + a ^ 2 + b ^ 2) * (v.val 2 ^ 2 + v.val 0 ^ 2 + v.val 1 ^ 2) := by
      nlinarith [sq_nonneg (d * v.val 0 - a * v.val 2),
        sq_nonneg (d * v.val 1 - b * v.val 2),
        sq_nonneg (a * v.val 1 - b * v.val 0)]
    rw [show v.val 2 ^ 2 + v.val 0 ^ 2 + v.val 1 ^ 2 = 1 by linarith, mul_one, ← hr2] at hcs
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa [sq_abs] using hcs)
  have htr : (X * spinLine v).trace.re = m + (d * v.val 2 + a * v.val 0 + b * v.val 1) := by
    norm_num [spinLine, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.div_re, h10, h00im, h11im]
    dsimp [m, d, a, b]; ring
  rw [htr]
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdot
  have h2m : 2 * m ≤ H := by dsimp [m]; linarith
  have hm_r : r < m := by
    have hlt : r ^ 2 < m ^ 2 := by rw [hr2]; linarith
    nlinarith [Real.sqrt_nonneg (d ^ 2 + a ^ 2 + b ^ 2)]
  have hplus : m + r ≤ H := by linarith
  have hminus : H⁻¹ ≤ m - r := by
    have hmr1 : (m - r) * (m + r) = 1 := by linarith [hmr, hr2]
    have hm_pos : 0 < m + r := by linarith [Real.sqrt_nonneg (d ^ 2 + a ^ 2 + b ^ 2)]
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← hmr1]
    exact mul_le_mul_of_nonneg_left hplus (by linarith)
  constructor <;> linarith

/-- Height-bounded return comparison: if `g⁻¹ · ray(z, t)` has bounded chart height `≤ H`,
then `exp(A.radial g)` is within `2H` of `exp(t)` and `dist z (A.left g) ≤ 3 H exp(-t)`. -/
theorem height_return_cartan_compare (A : BisectorCartan) {z : BisectorSphere} {t H : ℝ}
    (ht : 0 ≤ t) (hH1 : 1 ≤ H) (g : BisectorSL2)
    (hw : h3Height (bkH3Act g⁻¹ (boundaryRayPoint z t)) ≤ H) :
    Real.exp (A.radial g) ≤ 2 * H * Real.exp t ∧
      Real.exp t ≤ 2 * H * Real.exp (A.radial g) ∧
      dist z (A.left g) ≤ 3 * H * Real.exp (-t) := by
  let p := boundaryRayPoint z t
  let w := bkH3Act g⁻¹ p
  have hp := boundaryRayPoint_mem z t
  have hwp : w ∈ bkH3 := bkH3Act_mem _ hp
  let X := h3Chart w
  have hX : bisectorHyperbolicPoint X := h3Chart_point hwp
  have hXH : (X 0 0).re + (X 1 1).re ≤ H := by rwa [← h3Height_eq_chart_trace]
  have hgp : h3Chart p = bisectorHyperbolicAction g X := by
    change h3Chart p = bisectorHyperbolicAction g (h3Chart (bkH3Act g⁻¹ p))
    rw [← h3Chart_action g hwp, ← bkH3Act_mul _ _ hp, mul_inv_cancel, bkH3Act_one hp]
  have hcomp (u : BisectorSphere) :
      H⁻¹ * ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ * spinLine u).trace.re ≤
        (h3Chart p * spinLine u).trace.re ∧
      (h3Chart p * spinLine u).trace.re ≤
        H * ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ * spinLine u).trace.re := by
    have hcyc : (h3Chart p * spinLine u).trace.re =
        (X * ((g : BisectorMatrix)ᴴ * spinLine u * (g : BisectorMatrix))).trace.re := by
      rw [hgp, bisectorHyperbolicAction]
      congr 1
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc]
    let Y := (g : BisectorMatrix)ᴴ * spinLine u * (g : BisectorMatrix)
    have hY_herm : Yᴴ = Y := by
      simp [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian u]
    have hY_det : Y.det = 0 := by simp [Y, Matrix.det_mul, spinLine_det u]
    have hY_tr : (Y.trace).re = ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ * spinLine u).trace.re := by
      dsimp only [Y]
      congr 1
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hY_pos : 0 < (Y.trace).re := by
      rw [hY_tr, bisectorCartan_left_gram A g, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, spinLine_mul_trace_re,
        show (spinLine (sphereNeg (A.left g)) * spinLine u).trace.re = dist (A.left g) u ^ 2 / 4 by
          rw [Matrix.trace_mul_comm, spinLine_mul_neg_trace_re, dist_comm]]
      have h1 : 0 ≤ 1 - dist (A.left g) u ^ 2 / 4 := by
        have hd := bisectorSphere_dist_le_two (A.left g) u
        nlinarith [dist_nonneg (x := A.left g) (y := u)]
      have h2 : 0 ≤ dist (A.left g) u ^ 2 / 4 := by positivity
      have hexp : Real.exp (-A.radial g) ≤ Real.exp (A.radial g) :=
        Real.exp_le_exp.mpr (by linarith [A.radial_nonneg g])
      nlinarith [Real.exp_pos (-A.radial g)]
    have hY_im : (Y.trace).im = 0 := by
      have he0 : (Y 0 0).im = 0 := by
        have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hY_herm
        simp at h; linarith
      have he1 : (Y 1 1).im = 0 := by
        have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hY_herm
        simp at h; linarith
      simp [Matrix.trace_fin_two, he0, he1]
    let c := Y.trace.re
    have hYc : Y.trace = (c : ℂ) := Complex.ext rfl hY_im
    let P := (c⁻¹ : ℂ) • Y
    have hPH : Pᴴ = P := by
      dsimp only [P]
      rw [Matrix.conjTranspose_smul, hY_herm]
      simp [Complex.conj_ofReal]
    have hPT : P.trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, hYc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hY_pos.ne', Complex.ofReal_one]
    have hPD : P.det = 0 := by rw [Matrix.det_smul, Fintype.card_fin, hY_det, mul_zero]
    obtain ⟨w', hw'⟩ := spinLine_of_projector hPH hPT hPD
    have hYeq : Y = (c : ℂ) • spinLine w' := by
      rw [hw']
      dsimp only [P]
      rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hY_pos.ne',
        Complex.ofReal_one, one_smul]
    have hmain : (X * Y).trace.re = c * (X * spinLine w').trace.re := by
      rw [hYeq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hb := trace_hermitian_bounds hX hXH hH1 w'
    rw [hcyc, hmain, ← hY_tr]
    constructor
    · rw [mul_comm H⁻¹ c]
      exact mul_le_mul_of_nonneg_left hb.1 hY_pos.le
    · rw [mul_comm H c]
      exact mul_le_mul_of_nonneg_left hb.2 hY_pos.le
  have htrp : (h3Chart p).trace.re = Real.exp t + Real.exp (-t) := by
    rw [h3Chart_boundaryRayPoint, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, spinLine_trace, spinLine_trace, mul_one, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have htrg : ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ).trace.re =
      Real.exp (A.radial g) + Real.exp (-A.radial g) := by
    rw [bisectorCartan_left_gram A g, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, spinLine_trace, spinLine_trace, mul_one, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hsum (M : BisectorMatrix) : (M * spinLine z).trace.re + (M * spinLine (sphereNeg z)).trace.re =
      M.trace.re := by
    have hm : (M * spinLine z).trace + (M * spinLine (sphereNeg z)).trace = M.trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, spinLine_neg, add_sub_cancel, Matrix.mul_one]
    exact (congrArg Complex.re hm)
  have h1 := hcomp z
  have h2 := hcomp (sphereNeg z)
  have htot_lo : H⁻¹ * (Real.exp (A.radial g) + Real.exp (-A.radial g)) ≤ Real.exp t + Real.exp (-t) := by
    rw [← htrp, ← htrg, ← hsum (h3Chart p), ← hsum ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ),
      mul_add]
    exact add_le_add h1.1 h2.1
  have htot_hi : Real.exp t + Real.exp (-t) ≤ H * (Real.exp (A.radial g) + Real.exp (-A.radial g)) := by
    rw [← htrp, ← htrg, ← hsum (h3Chart p), ← hsum ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ),
      mul_add]
    exact add_le_add h1.2 h2.2
  have hrad_le : Real.exp (A.radial g) ≤ 2 * H * Real.exp t := by
    have h' : Real.exp (A.radial g) ≤ H * (Real.exp t + Real.exp (-t)) := by
      have hh := mul_le_mul_of_nonneg_left htot_lo (show 0 ≤ H by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hh
      linarith [Real.exp_pos (-A.radial g)]
    have he : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have ht_le : Real.exp t ≤ 2 * H * Real.exp (A.radial g) := by
    have he : Real.exp (-A.radial g) ≤ Real.exp (A.radial g) :=
      Real.exp_le_exp.mpr (by linarith [A.radial_nonneg g])
    nlinarith [Real.exp_pos (-t)]
  have hdist : dist z (A.left g) ≤ 3 * H * Real.exp (-t) := by
    have hps : (h3Chart p * spinLine (sphereNeg z)).trace.re = Real.exp (-t) := by
      rw [← orbitalPair_eq_trace_mul_spinLine_neg, orbitalPair_boundaryRayPoint, dist_self]
      ring
    have hgs : ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ * spinLine (sphereNeg z)).trace.re =
        Real.exp (A.radial g) * (dist (A.left g) z ^ 2 / 4) +
          Real.exp (-A.radial g) * (1 - dist (A.left g) z ^ 2 / 4) := by
      rw [bisectorCartan_left_gram A g, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, spinLine_mul_neg_trace_re,
        show (spinLine (sphereNeg (A.left g)) * spinLine (sphereNeg z)).trace.re =
          1 - dist (A.left g) z ^ 2 / 4 by
          rw [spinLine_mul_trace_re, show dist (sphereNeg (A.left g)) (sphereNeg z) =
            dist (A.left g) z by
            change dist (-(A.left g).val) (-z.val) = dist (A.left g).val z.val
            exact dist_neg_neg _ _]]
    have hlo2 : H⁻¹ * (Real.exp (A.radial g) * (dist (A.left g) z ^ 2 / 4)) ≤ Real.exp (-t) := by
      have hnonneg : 0 ≤ Real.exp (-A.radial g) * (1 - dist (A.left g) z ^ 2 / 4) := by
        have hd := bisectorSphere_dist_le_two (A.left g) z
        have hdn := dist_nonneg (x := A.left g) (y := z)
        have hsq : dist (A.left g) z ^ 2 ≤ 4 := by nlinarith
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hh := h2.1
      rw [hps, hgs] at hh
      nlinarith [show 0 ≤ H⁻¹ by positivity]
    have hsq : dist z (A.left g) ^ 2 ≤ (3 * H * Real.exp (-t)) ^ 2 := by
      have hm1 : Real.exp (A.radial g) * (dist (A.left g) z ^ 2 / 4) ≤ H * Real.exp (-t) := by
        have hh := mul_le_mul_of_nonneg_left hlo2 (show 0 ≤ H by positivity)
        rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hh
      have hm2 : Real.exp t * (dist (A.left g) z ^ 2 / 4) ≤
          2 * H * (Real.exp (A.radial g) * (dist (A.left g) z ^ 2 / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht_le (by positivity)
      have hm3 : Real.exp t * (dist (A.left g) z ^ 2 / 4) ≤ 2 * H ^ 2 * Real.exp (-t) :=
        hm2.trans ((mul_le_mul_of_nonneg_left hm1 (by positivity)).trans_eq (by ring))
      have hm4 : dist (A.left g) z ^ 2 ≤ 8 * H ^ 2 * Real.exp (-t) ^ 2 := by
        have hh := mul_le_mul_of_nonneg_left hm3 (Real.exp_pos (-t)).le
        have hcan : Real.exp (-t) * Real.exp t = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc dist (A.left g) z ^ 2
            = 4 * ((Real.exp (-t) * Real.exp t) * (dist (A.left g) z ^ 2 / 4)) := by
              rw [hcan, one_mul]; ring
          _ = 4 * (Real.exp (-t) * (Real.exp t * (dist (A.left g) z ^ 2 / 4))) := by ring
          _ ≤ 4 * (Real.exp (-t) * (2 * H ^ 2 * Real.exp (-t))) :=
              mul_le_mul_of_nonneg_left hh (by norm_num)
          _ = 8 * H ^ 2 * Real.exp (-t) ^ 2 := by ring
      rw [dist_comm]
      nlinarith [sq_nonneg (H * Real.exp (-t))]
    exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq
  exact ⟨hrad_le, ht_le, hdist⟩

/-- Any parabolic element `g` fixing `z` (`g * spinLine z = spinLine z`) attracts
all points `w ≠ z` to `z` under forward iteration. -/
theorem parabolic_attracts {g : BisectorSL2} (hg : g.val ≠ 1) (hg2 : (g.val - 1) ^ 2 = 0)
    {z : BisectorSphere} (hz : g.val * spinLine z = spinLine z) :
    boundarySphereAction g z = z ∧
      ∀ w : BisectorSphere, w ≠ z →
        Tendsto (fun n : ℕ => boundarySphereAction (g ^ n) w) atTop (𝓝 z) := by
  have hfix : boundarySphereAction g z = z := by
    apply spinLine_injective
    rw [spinLine_boundarySphereAction, boundaryProjectorAction]
    have hadj : spinLine z * g.valᴴ = spinLine z := by
      have h := congrArg Matrix.conjTranspose hz
      simpa [Matrix.conjTranspose_mul, spinLine_hermitian z] using h
    have hact : bisectorHyperbolicAction g (spinLine z) = spinLine z := by
      change g.val * spinLine z * g.valᴴ = spinLine z
      rw [hz, hadj]
    rw [hact, spinLine_trace, inv_one, one_smul]
  refine ⟨hfix, fun w hw => ?_⟩
  let E := bisectorEulerSection z
  have hE := bisectorEulerSection_unitary z
  have hEz : E * !![1, 0; 0, 0] * Eᴴ = spinLine z := bisectorEulerSection_projector z
  let N := Eᴴ * ((g : BisectorMatrix) - 1) * E
  have hN0 : N * !![1, 0; 0, 0] = 0 := by
    have hE1 : E * !![1, 0; 0, 0] = spinLine z * E := by
      calc E * !![1, 0; 0, 0] = E * !![1, 0; 0, 0] * (Eᴴ * E) := by
            rw [hE.2, Matrix.mul_one]
        _ = (E * !![1, 0; 0, 0] * Eᴴ) * E := by simp only [Matrix.mul_assoc]
        _ = spinLine z * E := by rw [hEz]
    calc Eᴴ * ((g : BisectorMatrix) - 1) * E * !![1, 0; 0, 0]
        = Eᴴ * (((g : BisectorMatrix) - 1) * (E * !![1, 0; 0, 0])) := by simp only [Matrix.mul_assoc]
      _ = Eᴴ * (((g : BisectorMatrix) - 1) * spinLine z * E) := by rw [hE1, Matrix.mul_assoc]
      _ = 0 := by rw [sub_mul, one_mul, hz, sub_self, Matrix.zero_mul, Matrix.mul_zero]
  have hN2 : N ^ 2 = 0 := by
    rw [pow_two]
    calc (Eᴴ * ((g : BisectorMatrix) - 1) * E) * (Eᴴ * ((g : BisectorMatrix) - 1) * E)
        = Eᴴ * (((g : BisectorMatrix) - 1) * (E * Eᴴ) * ((g : BisectorMatrix) - 1)) * E := by
          simp only [Matrix.mul_assoc]
      _ = Eᴴ * ((g : BisectorMatrix) - 1) ^ 2 * E := by
          rw [hE.1, Matrix.mul_one, ← pow_two]
      _ = 0 := by rw [hg2, Matrix.mul_zero, Matrix.zero_mul]
  have hN00 : N 0 0 = 0 := by
    have h := congrArg (fun M : BisectorMatrix => M 0 0) hN0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hN10 : N 1 0 = 0 := by
    have h := congrArg (fun M : BisectorMatrix => M 1 0) hN0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
  have hN11 : N 1 1 = 0 := by
    have h := congrArg (fun M : BisectorMatrix => M 1 1) hN2
    rw [pow_two] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two, hN10] at h
    exact sq_eq_zero_iff.mp (by simpa [sq] using h)
  let α : ℂ := N 0 1
  have hNmat : N = !![0, α; 0, 0] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [α, hN00, hN10, hN11]
  have hα : α ≠ 0 := by
    intro h0
    have hN0' : N = 0 := by rw [hNmat, h0]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hg0 : (g : BisectorMatrix) - 1 = 0 := by
      calc (g : BisectorMatrix) - 1 = (E * Eᴴ) * ((g : BisectorMatrix) - 1) * (E * Eᴴ) := by
            rw [hE.1, Matrix.one_mul, Matrix.mul_one]
        _ = E * N * Eᴴ := by simp only [N, Matrix.mul_assoc]
        _ = 0 := by rw [hN0', Matrix.mul_zero, Matrix.zero_mul]
    exact hg (sub_eq_zero.mp hg0)
  have hconj : Eᴴ * (g : BisectorMatrix) * E = !![1, α; 0, 1] := by
    have h1 : Eᴴ * ((g : BisectorMatrix) - 1) * E = Eᴴ * (g : BisectorMatrix) * E - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hE.2]
    have h2 : Eᴴ * (g : BisectorMatrix) * E = 1 + N := by
      calc Eᴴ * (g : BisectorMatrix) * E = (Eᴴ * (g : BisectorMatrix) * E - 1) + 1 := by abel
        _ = N + 1 := by rw [← h1]
        _ = 1 + N := add_comm _ _
    rw [h2, hNmat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hpow (n : ℕ) : Eᴴ * ((g ^ n : BisectorSL2) : BisectorMatrix) * E =
      !![1, (n : ℂ) * α; 0, 1] := by
    induction n with
    | zero =>
      rw [pow_zero, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, hE.2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul]
      calc Eᴴ * (((g ^ n : BisectorSL2) : BisectorMatrix) * (g : BisectorMatrix)) * E
          = (Eᴴ * ((g ^ n : BisectorSL2) : BisectorMatrix) * E) *
              (Eᴴ * (g : BisectorMatrix) * E) := by
            simp only [Matrix.mul_assoc]
            conv_rhs => rw [← Matrix.mul_assoc E Eᴴ, hE.1, Matrix.one_mul]
        _ = !![1, (n : ℂ) * α; 0, 1] * !![1, α; 0, 1] := by rw [ih, hconj]
        _ = !![1, ((n + 1 : ℕ) : ℂ) * α; 0, 1] := by
            ext i j
            fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
            ring
  let W := Eᴴ * spinLine w * E
  have hWH : Wᴴ = W := by
    simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian w]
  have hWT : W.trace = 1 := by
    dsimp only [W]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE.1, Matrix.one_mul, spinLine_trace]
  have hWD : W.det = 0 := by simp [W, Matrix.det_mul, spinLine_det]
  obtain ⟨u, hu⟩ := spinLine_of_projector hWH hWT hWD
  have huN : u ≠ spinNorth := by
    intro h
    apply hw
    apply spinLine_injective
    calc spinLine w = E * W * Eᴴ := by
          simp only [W, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc E Eᴴ, hE.1, Matrix.one_mul, Matrix.mul_one]
      _ = E * spinLine spinNorth * Eᴴ := by rw [← hu, h]
      _ = spinLine z := by rw [spinLine_spinNorth]; exact hEz
  have hu11 : 0 < (spinLine u 1 1).re := by
    have h2 : u.val 2 < 1 := by
      have hlt : u.val 2 ≤ 1 := by
        have := bisectorSphere_coord_sq u
        nlinarith [sq_nonneg (u.val 0), sq_nonneg (u.val 1)]
      refine lt_of_le_of_ne hlt fun h => huN ?_
      have hs := bisectorSphere_coord_sq u
      rw [h] at hs
      have h0 : u.val 0 = 0 := by nlinarith [sq_nonneg (u.val 1)]
      have h1 : u.val 1 = 0 := by nlinarith
      apply Subtype.ext
      ext i; fin_cases i <;> simp [spinNorth, h0, h1, h]
    change 0 < (((1 : ℂ) - (u.val 2 : ℂ)) / 2).re
    norm_num [Complex.div_re, Complex.sub_re]
    linarith
  let A_mat (n : ℕ) : BisectorMatrix :=
    !![1, (n : ℂ) * α; 0, 1] * spinLine u * !![1, (n : ℂ) * α; 0, 1]ᴴ
  have htr_eq (n : ℕ) :
      bisectorHyperbolicAction (g ^ n) (spinLine w) = E * A_mat n * Eᴴ := by
    change ((g ^ n : BisectorSL2) : BisectorMatrix) * spinLine w *
        ((g ^ n : BisectorSL2) : BisectorMatrix)ᴴ = _
    have hpowL : ((g ^ n : BisectorSL2) : BisectorMatrix) * E = E * !![1, (n : ℂ) * α; 0, 1] := by
      calc ((g ^ n : BisectorSL2) : BisectorMatrix) * E
          = (E * Eᴴ) * ((g ^ n : BisectorSL2) : BisectorMatrix) * E := by rw [hE.1, Matrix.one_mul]
        _ = E * (Eᴴ * ((g ^ n : BisectorSL2) : BisectorMatrix) * E) := by simp only [Matrix.mul_assoc]
        _ = E * !![1, (n : ℂ) * α; 0, 1] := by rw [hpow n]
    have hpowR : Eᴴ * ((g ^ n : BisectorSL2) : BisectorMatrix)ᴴ =
        !![1, (n : ℂ) * α; 0, 1]ᴴ * Eᴴ := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hpowL
    have hWE : spinLine w = E * spinLine u * Eᴴ := by
      rw [hu]
      calc spinLine w = (E * Eᴴ) * spinLine w * (E * Eᴴ) := by rw [hE.1, Matrix.one_mul, Matrix.mul_one]
        _ = E * W * Eᴴ := by simp only [W, Matrix.mul_assoc]
    calc ((g ^ n : BisectorSL2) : BisectorMatrix) * spinLine w *
          ((g ^ n : BisectorSL2) : BisectorMatrix)ᴴ
        = (((g ^ n : BisectorSL2) : BisectorMatrix) * E) * spinLine u *
            (Eᴴ * ((g ^ n : BisectorSL2) : BisectorMatrix)ᴴ) := by
          rw [hWE]; simp only [Matrix.mul_assoc]
      _ = E * A_mat n * Eᴴ := by
          rw [hpowL, hpowR]
          simp only [A_mat, Matrix.mul_assoc]
  have hA11 (n : ℕ) : A_mat n 1 1 = spinLine u 1 1 := by
    simp only [A_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  have hA00 (n : ℕ) : (A_mat n 0 0).re =
      (spinLine u 0 0).re + 2 * (n : ℝ) * (α * spinLine u 1 0).re +
        (n : ℝ) ^ 2 * Complex.normSq α * (spinLine u 1 1).re := by
    have hu10 : spinLine u 0 1 = star (spinLine u 1 0) :=
      (congrArg (fun M : BisectorMatrix => M 0 1) (spinLine_hermitian u)).symm
    have hz (x : ℂ) : x * star x = (Complex.normSq x : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj x
    have h00_val : A_mat n 0 0 =
        spinLine u 0 0 + ((n : ℝ) : ℂ) * (α * spinLine u 1 0) +
        ((n : ℝ) : ℂ) * ((starRingEnd ℂ) α * spinLine u 0 1) +
        (((n : ℝ) ^ 2 * Complex.normSq α : ℝ) : ℂ) * spinLine u 1 1 := by
      simp only [A_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      norm_num
      have hαsq : α * (starRingEnd ℂ) α = (Complex.normSq α : ℂ) := by
        simpa [Complex.star_def] using hz α
      calc spinLine u 0 0 + (n : ℂ) * α * spinLine u 1 0 +
            (spinLine u 0 1 + (n : ℂ) * α * spinLine u 1 1) * ((n : ℂ) * (starRingEnd ℂ) α)
          = spinLine u 0 0 + (n : ℂ) * (α * spinLine u 1 0) +
            (n : ℂ) * ((starRingEnd ℂ) α * spinLine u 0 1) +
            (n : ℂ) ^ 2 * (α * (starRingEnd ℂ) α) * spinLine u 1 1 := by ring
        _ = spinLine u 0 0 + (n : ℂ) * (α * spinLine u 1 0) +
            (n : ℂ) * ((starRingEnd ℂ) α * spinLine u 0 1) +
            (n : ℂ) ^ 2 * (Complex.normSq α : ℂ) * spinLine u 1 1 := by rw [hαsq]
    have hconj_re : ((starRingEnd ℂ) α * spinLine u 0 1).re = (α * spinLine u 1 0).re := by
      rw [hu10, Complex.star_def, ← map_mul, Complex.conj_re]
    rw [h00_val, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hconj_re]
    ring
  have htr_tendsto : Tendsto (fun n : ℕ => ((bisectorHyperbolicAction (g ^ n) (spinLine w)).trace).re)
      atTop atTop := by
    have heq (n : ℕ) : ((bisectorHyperbolicAction (g ^ n) (spinLine w)).trace).re =
        (A_mat n 0 0).re + (spinLine u 1 1).re := by
      rw [htr_eq n, Matrix.trace_mul_cycle, hE.2, Matrix.one_mul, Matrix.trace_fin_two,
        Complex.add_re, hA11 n]
    simp_rw [heq, hA00]
    have hlead : 0 < Complex.normSq α * (spinLine u 1 1).re :=
      mul_pos (Complex.normSq_pos.mpr hα) hu11
    refine tendsto_atTop_mono (f := fun n : ℕ =>
        (n : ℝ) ^ 2 * (Complex.normSq α * (spinLine u 1 1).re) -
        2 * (n : ℝ) * |(α * spinLine u 1 0).re| + (spinLine u 0 0).re + (spinLine u 1 1).re) ?_ ?_
    · intro n
      have hab : -(2 * (n : ℝ) * |(α * spinLine u 1 0).re|) ≤
          2 * (n : ℝ) * (α * spinLine u 1 0).re := by
        have := neg_abs_le (α * spinLine u 1 0).re
        nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      linarith
    · let c := Complex.normSq α * (spinLine u 1 1).re
      let b := 2 * |(α * spinLine u 1 0).re|
      have hquad : Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) * c - b)) atTop atTop := by
        refine Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop ?_
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const hlead).atTop_add tendsto_const_nhds
      refine (hquad.atTop_add
        (tendsto_const_nhds (x := (spinLine u 0 0).re + (spinLine u 1 1).re))).congr fun n => ?_
      dsimp [c, b]; ring
  have h11_zero : Tendsto (fun n : ℕ =>
      ((Eᴴ * spinLine (boundarySphereAction (g ^ n) w) * E) 1 1).re) atTop (𝓝 0) := by
    have heq (n : ℕ) : ((Eᴴ * spinLine (boundarySphereAction (g ^ n) w) * E) 1 1).re =
        (spinLine u 1 1).re / ((bisectorHyperbolicAction (g ^ n) (spinLine w)).trace).re := by
      let X := bisectorHyperbolicAction (g ^ n) (spinLine w)
      have hHerm : Xᴴ = X := by
        simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          spinLine_hermitian w]
      have hIm : X.trace.im = 0 := by
        have he0 : (X 0 0).im = 0 := by
          have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm
          simp at h; linarith
        have he1 : (X 1 1).im = 0 := by
          have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm
          simp at h; linarith
        simp [Matrix.trace_fin_two, he0, he1]
      have hXc : X.trace = (X.trace.re : ℂ) := Complex.ext rfl hIm
      rw [spinLine_boundarySphereAction, boundaryProjectorAction]
      change ((Eᴴ * (X.trace⁻¹ • X) * E) 1 1).re = _
      rw [hXc, Matrix.mul_smul, Matrix.smul_mul]
      have hEX : Eᴴ * X * E = A_mat n := by
        rw [show X = E * A_mat n * Eᴴ from htr_eq n]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Eᴴ E, hE.2, Matrix.one_mul, Matrix.mul_one]
      rw [hEX, Matrix.smul_apply, smul_eq_mul, hA11 n, ← Complex.ofReal_inv,
        Complex.re_ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
    simp_rw [heq]
    exact tendsto_const_nhds.div_atTop htr_tendsto
  have hdist_lim : Tendsto (fun n : ℕ => dist (boundarySphereAction (g ^ n) w) z) atTop (𝓝 0) := by
    have hun (n : ℕ) : ∃ u_n : BisectorSphere,
        spinLine u_n = Eᴴ * spinLine (boundarySphereAction (g ^ n) w) * E := by
      apply spinLine_of_projector
      · simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
      · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hE.1, Matrix.one_mul, spinLine_trace]
      · simp [Matrix.det_mul, spinLine_det]
    choose u_n hu_n using hun
    have hdu : Tendsto (fun n : ℕ => dist (u_n n) spinNorth) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => dist (u_n n) spinNorth ^ 2) atTop (𝓝 0) := by
        have heq (n : ℕ) : dist (u_n n) spinNorth ^ 2 =
            4 * ((Eᴴ * spinLine (boundarySphereAction (g ^ n) w) * E) 1 1).re := by
          rw [← hu_n n]
          have hns : (spinLine (u_n n) 1 1).re = (1 - (u_n n).val 2) / 2 := by
            norm_num [spinLine, Complex.div_re, Complex.sub_re]
          have hd : dist (u_n n) spinNorth ^ 2 = 2 * (1 - (u_n n).val 2) := by
            change dist (u_n n).val spinNorth.val ^ 2 = _
            rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
            have hs := bisectorSphere_coord_sq (u_n n)
            simp [spinNorth, Real.dist_eq, sq_abs]
            linarith
          linarith
        simp_rw [heq]
        simpa using h11_zero.const_mul 4
      have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq
      simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
      exact hsqrt.congr fun n => Real.sqrt_sq dist_nonneg
    have hnorm_lim : Tendsto (fun n : ℕ =>
        ‖spinLine (boundarySphereAction (g ^ n) w) - spinLine z‖) atTop (𝓝 0) := by
      have hmul : Tendsto (fun n : ℕ => ‖E‖ * ‖spinLine (u_n n) - spinLine spinNorth‖ * ‖Eᴴ‖)
          atTop (𝓝 (‖E‖ * 0 * ‖Eᴴ‖)) := by
        refine ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds)
        have hlip : Tendsto (fun n : ℕ => 4 * dist (u_n n) spinNorth) atTop (𝓝 0) := by
          simpa using hdu.const_mul 4
        exact squeeze_zero (fun _ => norm_nonneg _)
          (fun n => spinLine_sub_norm_le _ _) hlip
      simp only [mul_zero, zero_mul] at hmul
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hmul
      have hsub : spinLine (boundarySphereAction (g ^ n) w) - spinLine z =
          E * (spinLine (u_n n) - spinLine spinNorth) * Eᴴ := by
        have h1 : spinLine (boundarySphereAction (g ^ n) w) = E * spinLine (u_n n) * Eᴴ := by
          rw [hu_n n]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc E Eᴴ, hE.1, Matrix.one_mul, Matrix.mul_one]
        have h2 : spinLine z = E * spinLine spinNorth * Eᴴ := by
          rw [spinLine_spinNorth]; exact hEz.symm
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
      rw [hsub]
      exact (Matrix.frobenius_norm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
    have hsq_lim : Tendsto (fun n : ℕ => dist (boundarySphereAction (g ^ n) w) z ^ 2)
        atTop (𝓝 0) := by
      have heq (n : ℕ) : dist (boundarySphereAction (g ^ n) w) z ^ 2 =
          2 * ‖spinLine (boundarySphereAction (g ^ n) w) - spinLine z‖ ^ 2 := by
        rw [spinLine_sq_dist]; ring
      simp_rw [heq]
      simpa using (hnorm_lim.pow 2).const_mul 2
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt 0).comp hsq_lim
    simp only [Real.sqrt_zero, Function.comp_def] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq dist_nonneg
  exact Metric.tendsto_nhds.mpr fun ε hε => Metric.tendsto_nhds.mp hdist_lim ε hε |>.mono
    fun n hn => by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hn

theorem conformal_not_dirac_complement_pos {δ : ℝ} (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν) :
    (∀ x : BisectorSphere, ν {x} < 1) ∧
      ∃ ε₀ c₀ : ℝ, 0 < ε₀ ∧ 0 < c₀ ∧
        ∀ w : BisectorSphere, c₀ ≤ (ν (Set.univ \ bisectorCap w ε₀)).toReal := by
  have hnot1 : ∀ x : BisectorSphere, ν {x} < 1 := by
    intro x
    by_contra! hge
    have h1 : ν {x} = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hge
    obtain ⟨g, hg, hgn, hg2, hgz⟩ := exists_spin_pole_cusp spinNorth (Or.inl rfl)
    obtain ⟨h, hh, hhn, hh2, hhz⟩ := exists_spin_pole_cusp spinSouth (Or.inr rfl)
    have hne : spinNorth ≠ spinSouth := by
      intro he
      have h2 := congrArg (fun v : BisectorSphere => v.val 2) he
      norm_num [spinNorth, spinSouth] at h2
    have hact (u : bkAppendixH3Subgroup 1) : boundarySphereAction u.val x = x := by
      have hset := boundary_conformal_set hν u (MeasurableSet.singleton x)
      have hpos : 0 < psKernel δ (boundaryShiftPoint u.val) x.val := Real.exp_pos _
      have hsing : ν (boundarySphereAction u.val⁻¹ '' {x}) =
          ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) x.val) := by
        rw [hset, Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, h1, one_smul]
      have him : boundarySphereAction u.val⁻¹ '' {x} = {boundarySphereAction u.val⁻¹ x} :=
        Set.image_singleton
      rw [him] at hsing
      have hpos' : 0 < ν {boundarySphereAction u.val⁻¹ x} := by
        rw [hsing]
        exact ENNReal.ofReal_pos.mpr hpos
      by_contra hneq
      have hdisj : Disjoint ({x} : Set BisectorSphere) {boundarySphereAction u.val⁻¹ x} := by
        rw [Set.disjoint_singleton]
        intro he
        apply hneq
        calc boundarySphereAction u.val x
            = boundarySphereAction u.val (boundarySphereAction u.val⁻¹ x) := by rw [← he]
          _ = x := by rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
      have hsum := measure_union (μ := ν) hdisj (MeasurableSet.singleton _)
      have hle : ν ({x} ∪ {boundarySphereAction u.val⁻¹ x}) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      rw [hsum, h1] at hle
      have h0 : ν {boundarySphereAction u.val⁻¹ x} = 0 := by
        have hle' : 1 + (ν {boundarySphereAction u.val⁻¹ x}).toReal ≤ 1 := by
          have := ENNReal.toReal_mono ENNReal.one_ne_top hle
          rwa [ENNReal.toReal_add ENNReal.one_ne_top (measure_ne_top ν _),
            ENNReal.toReal_one] at this
        have hreal0 : (ν {boundarySphereAction u.val⁻¹ x}).toReal = 0 :=
          le_antisymm (by linarith) ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top ν _)
      exact hpos'.ne' h0
    have hxg : x = spinNorth := by
      by_contra hxn
      have ht := (parabolic_attracts hgn hg2 hgz).2 x hxn
      have hc : (fun n : ℕ => boundarySphereAction (g ^ n) x) = fun _ => x := by
        funext n
        induction n with
        | zero => simp [boundarySphereAction_one]
        | succ n ih => rw [pow_succ, boundarySphereAction_mul, hact ⟨g, hg⟩, ih]
      rw [hc] at ht
      exact hxn (tendsto_nhds_unique (tendsto_const_nhds (x := x)) ht)
    have hxh : x = spinSouth := by
      by_contra hxs
      have ht := (parabolic_attracts hhn hh2 hhz).2 x hxs
      have hc : (fun n : ℕ => boundarySphereAction (h ^ n) x) = fun _ => x := by
        funext n
        induction n with
        | zero => simp [boundarySphereAction_one]
        | succ n ih => rw [pow_succ, boundarySphereAction_mul, hact ⟨h, hh⟩, ih]
      rw [hc] at ht
      exact hxs (tendsto_nhds_unique (tendsto_const_nhds (x := x)) ht)
    exact hne (hxg.symm.trans hxh)
  refine ⟨hnot1, ?_⟩
  have hsmall (x : BisectorSphere) : ∃ r d : ℝ, 0 < r ∧ 0 < d ∧
      (ν (bisectorCap x (2 * r))).toReal ≤ 1 - d := by
    have ht : Tendsto (fun n : ℕ => ν (bisectorCap x (2 * ((1 : ℝ) / (n + 1))))) atTop
        (𝓝 (ν (⋂ n : ℕ, bisectorCap x (2 * ((1 : ℝ) / (n + 1)))))) := by
      apply tendsto_measure_iInter_atTop (fun _ => Metric.isOpen_ball.nullMeasurableSet)
      · intro i j hij
        apply Metric.ball_subset_ball
        have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
        have hdiv : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le hpos hle
        linarith
      · exact ⟨0, measure_ne_top ν _⟩
    have hinter : (⋂ n : ℕ, bisectorCap x (2 * ((1 : ℝ) / (n + 1)))) = {x} := by
      ext y
      simp only [Set.mem_iInter, Set.mem_singleton_iff, bisectorCap]
      constructor
      · intro h
        rw [← dist_eq_zero]
        apply le_antisymm _ dist_nonneg
        by_contra! hd
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hd)
        have h' : dist y x < 2 * (1 / ((n : ℝ) + 1)) := h n
        linarith
      · rintro rfl n
        simp only [Set.mem_ofPred_eq, dist_self]
        positivity
    rw [hinter] at ht
    have hlt : ν {x} < 1 := hnot1 x
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds hlt)).exists
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hreal : (ν (bisectorCap x (2 * (1 / ((n : ℝ) + 1))))).toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hn
    exact ⟨1 / ((n : ℝ) + 1), (1 - (ν (bisectorCap x (2 * (1 / ((n : ℝ) + 1))))).toReal) / 2,
      hr, by linarith, by linarith⟩
  choose r d hr hd hbound using hsmall
  have hcov : (Set.univ : Set BisectorSphere) ⊆ ⋃ x : BisectorSphere, bisectorCap x (r x) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨S, hS⟩ := (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere)).elim_finite_subcover
    (fun x => bisectorCap x (r x)) (fun _ => Metric.isOpen_ball) hcov
  have hSne : S.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hS
    have hmem := hS (Set.mem_univ spinNorth)
    simp at hmem
  let ε₀ := S.inf' hSne r
  let c₀ := S.inf' hSne d
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff hSne).mpr fun x _ => hr x
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hSne).mpr fun x _ => hd x
  refine ⟨ε₀, c₀, hε₀, hc₀, fun w => ?_⟩
  have hw := hS (Set.mem_univ w)
  simp only [Set.mem_iUnion, exists_prop] at hw
  obtain ⟨x, hxS, hwx⟩ := hw
  have hsub : bisectorCap w ε₀ ⊆ bisectorCap x (2 * r x) := by
    intro y hy
    change dist y w < ε₀ at hy
    change dist w x < r x at hwx
    change dist y x < 2 * r x
    have hεx : ε₀ ≤ r x := Finset.inf'_le r hxS
    linarith [dist_triangle y w x]
  have hc_le : c₀ ≤ d x := Finset.inf'_le d hxS
  have hcompl : (ν (Set.univ \ bisectorCap w ε₀)).toReal =
      1 - (ν (bisectorCap w ε₀)).toReal := by
    change (ν (Set.univ \ Metric.ball w ε₀)).toReal = 1 - (ν (Metric.ball w ε₀)).toReal
    rw [measure_sdiff (Set.subset_univ _) Metric.isOpen_ball.nullMeasurableSet (measure_ne_top ν _),
      measure_univ,
      ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        ENNReal.one_ne_top,
      ENNReal.toReal_one]
  rw [hcompl]
  have hm := ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
  linarith [hbound x]

/-- Every parabolic fixed point lies in the support of every conformal probability measure. -/
theorem conformal_parabolic_cap_pos {Γ : Subgroup BisectorSL2} {δ : ℝ}
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (z : BisectorSphere)
    (hz : ∃ g ∈ Γ, g.val ≠ 1 ∧ (g.val - 1) ^ 2 = 0 ∧ g.val * spinLine z = spinLine z)
    {r : ℝ} (hr : 0 < r) : 0 < (ν (bisectorCap z r)).toReal := by
  obtain ⟨g, hg, hgn, hg2, hgz⟩ := hz
  have hsupp_ne : ν.support.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    have h0 : ν Set.univ = 0 := by
      have hm := Measure.support_mem_ae (μ := ν)
      rw [he] at hm
      exact measure_mono_null (fun x _ => Set.notMem_empty x) (ae_iff.mp hm)
    simp [measure_univ] at h0
  obtain ⟨w, hw⟩ := hsupp_ne
  have hz_supp : z ∈ ν.support := by
    by_cases hwz : w = z
    · rwa [← hwz]
    have hlim := (parabolic_attracts hgn hg2 hgz).2 w hwz
    refine (Measure.isClosed_support (μ := ν)).mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨U₀, hU₀_sub, hU₀_open, hw_mem⟩ := mem_nhds_iff.mp hU
    let gn : Γ := ⟨g ^ n, Subgroup.pow_mem _ hg n⟩
    have hopen : IsOpen (boundarySphereAction gn.val⁻¹ '' U₀) := by
      have hpre : boundarySphereAction gn.val⁻¹ '' U₀ =
          (boundarySphereAction gn.val) ⁻¹' U₀ := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rwa [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
        · intro hy
          exact ⟨boundarySphereAction gn.val y, hy, by
            rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]⟩
      rw [hpre]
      exact hU₀_open.preimage (boundarySphereAction_continuous gn.val)
    have hw_in : w ∈ boundarySphereAction gn.val⁻¹ '' U₀ :=
      ⟨boundarySphereAction gn.val w, hw_mem, by
        rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one]⟩
    have hpos : 0 < ν (boundarySphereAction gn.val⁻¹ '' U₀) :=
      (Measure.mem_support_iff_forall w).mp hw _ (hopen.mem_nhds hw_in)
    have hset := boundary_conformal_set hν gn hU₀_open.measurableSet
    have hnz : ν U₀ ≠ 0 := by
      intro h0
      have hi : (∫⁻ y in U₀, ENNReal.ofReal (psKernel δ (boundaryShiftPoint gn.val) y.val) ∂ν) = 0 := by
        rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
      rw [← hset] at hi
      exact hpos.ne' hi
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hnz) (measure_mono hU₀_sub)
  have hpos := (Measure.mem_support_iff_forall z).mp hz_supp (bisectorCap z r)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top ν _)

end Kontorovich.ApollonianLocalGlobal
