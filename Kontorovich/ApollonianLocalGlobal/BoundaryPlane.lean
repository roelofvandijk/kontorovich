module

public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
public import Kontorovich.ApollonianLocalGlobal.PSL2CuspCoordinates
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Sullivan (1984), §5. Change from the spherical Patterson–Sullivan
measure to the Euclidean measure based at a parabolic fixed point. -/
noncomputable section
public section
open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Kontorovich.ApollonianLocalGlobal

private def boundaryPlaneCoord (P : BisectorMatrix) : ℝ × ℝ :=
  ((P 0 1 / P 1 1).re, (P 0 1 / P 1 1).im)

private def boundaryPlaneInverseTerm (δ a b : ℝ) (x : ℝ × ℝ) : ℝ :=
  (psL2CuspTerm δ 1 ((a - x.1) ^ 2 + (b - x.2) ^ 2))⁻¹

private theorem boundary_plane_shiftPoint
    (u : BisectorSL2) (a b : ℝ)
    (hu : (u : BisectorMatrix) = !![1, (a : ℂ) + Complex.I * b; 0, 1]) :
    boundaryShiftPoint u = ((a : ℂ) + Complex.I * b, 1) := by
  have h00 : u 0 0 = 1 := by simpa using congrArg (fun M : BisectorMatrix => M 0 0) hu
  have h01 : u 0 1 = (a : ℂ) + Complex.I * b := by
    simpa using congrArg (fun M : BisectorMatrix => M 0 1) hu
  have h10 : u 1 0 = 0 := by simpa using congrArg (fun M : BisectorMatrix => M 1 0) hu
  have h11 : u 1 1 = 1 := by simpa using congrArg (fun M : BisectorMatrix => M 1 1) hu
  simp [boundaryShiftPoint, bkH3Act, h00, h01, h10, h11]

private theorem boundary_plane_spinLine_bot_pos
    (v : BisectorSphere) (hv : v.val 2 < 1) : 0 < ((spinLine v) 1 1).re := by
  change 0 < (((1 : ℂ) - (v.val 2 : ℂ)) / 2).re
  norm_num [Complex.div_re, Complex.sub_re]
  linarith

private theorem boundary_plane_coord_spinLine (v : BisectorSphere) :
    boundaryPlaneCoord (spinLine v) = psL2BoundaryPlane v := by
  let d : ℝ := 1 - v.val 2
  have he : (spinLine v) 0 1 / (spinLine v) 1 1 =
      ((v.val 0 : ℂ) + Complex.I * (v.val 1 : ℂ)) / (d : ℂ) := by
    change (((v.val 0 : ℂ) + Complex.I * (v.val 1 : ℂ)) / 2) /
      ((1 - (v.val 2 : ℂ)) / 2) = _
    rw [show (d : ℂ) = 1 - (v.val 2 : ℂ) from by simp [d]]
    exact div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0) _ _
  have hf : ((v.val 0 : ℂ) + Complex.I * (v.val 1 : ℂ)) / (d : ℂ) =
      ((v.val 0 / d : ℝ) : ℂ) + Complex.I * ((v.val 1 / d : ℝ) : ℂ) := by
    push_cast
    rw [add_div, mul_div_assoc]
  rw [boundaryPlaneCoord, he, hf]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero,
    sub_zero, zero_add, add_zero]
  rfl

private theorem boundary_plane_projector_translate
    (u : BisectorSL2) (a b : ℝ)
    (hu : (u : BisectorMatrix) = !![1, (a : ℂ) + Complex.I * b; 0, 1])
    (v : BisectorSphere) (hv : v.val 2 < 1) :
    boundaryPlaneCoord (boundaryProjectorAction u (spinLine v)) =
      boundaryPlaneCoord (spinLine v) + (a, b) := by
  let c : ℂ := (a : ℂ) + Complex.I * b
  let P := spinLine v
  let Q := bisectorHyperbolicAction u P
  have hU (i j : Fin 2) : (u : BisectorMatrix) i j =
      (!![1, (a : ℂ) + Complex.I * b; 0, 1] : BisectorMatrix) i j := congrFun (congrFun hu i) j
  have h01 : Q 0 1 = P 0 1 + c * P 1 1 := by
    simp only [Q, bisectorHyperbolicAction, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hU]
    simp [c]
  have h11 : Q 1 1 = P 1 1 := by
    simp only [Q, bisectorHyperbolicAction, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hU]
    simp
  have h00 : 0 ≤ (Q 0 0).re := by
    let B := (u : BisectorMatrix) * bisectorEulerSection v
    let J : BisectorMatrix := !![1, 0; 0, 0]
    have hQ : Q = B * J * Bᴴ := by
      dsimp only [Q, P]
      rw [← bisectorEulerSection_projector v]
      simp [bisectorHyperbolicAction, B, J, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hm (x : ℂ) : x * (starRingEnd ℂ) x = (Complex.normSq x : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj x
    have he : (B * J * Bᴴ) 0 0 = (Complex.normSq (B 0 0) : ℂ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      simp [J, hm]
    rw [hQ, he, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hp : 0 < (P 1 1).re := boundary_plane_spinLine_bot_pos v hv
  have hden : P 1 1 ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl 0 hp)
  have ht : Q.trace ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [Matrix.trace_fin_two, Complex.add_re, h11, Complex.zero_re] at hh
    linarith
  have hshift :
      (boundaryProjectorAction u P) 0 1 / (boundaryProjectorAction u P) 1 1 =
        P 0 1 / P 1 1 + c := by
    change (Q.trace⁻¹ * Q 0 1) / (Q.trace⁻¹ * Q 1 1) = P 0 1 / P 1 1 + c
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_div_div_cancel_right₀ ht, h01, h11,
      add_div, mul_div_cancel_right₀ _ hden]
  change boundaryPlaneCoord (boundaryProjectorAction u P) = boundaryPlaneCoord P + (a,b)
  simp [boundaryPlaneCoord, hshift, c, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

private theorem boundary_plane_inverse_mul_kernel
    (δ a b : ℝ) (v : BisectorSphere) (hv : v.val 2 < 1) :
    psKernel δ ((a : ℂ) + Complex.I * b, 1) v.val *
      boundaryPlaneInverseTerm δ a b (psL2BoundaryPlane v) = psL2CuspWeight δ v := by
  let z : BKH3Coordinates := ((a : ℂ) + Complex.I * b, 1)
  have hz : z ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have h₀ : z.1.re = a := by simp [z, Complex.add_re, Complex.mul_re]
  have h₁ : z.1.im = b := by simp [z, Complex.add_im, Complex.mul_im]
  have hy : z.2 = 1 := rfl
  change psKernel δ z v.val * _ = _
  rw [ps_l2_cusp_coordinates_kernel δ v hv hz, h₀, h₁, hy, boundaryPlaneInverseTerm, mul_assoc]
  have hp : 0 < psL2CuspTerm δ 1
      ((a - (psL2BoundaryPlane v).1) ^ 2 + (b - (psL2BoundaryPlane v).2) ^ 2) := by
    unfold psL2CuspTerm
    positivity
  rw [mul_inv_cancel₀ hp.ne', mul_one]

private theorem boundary_plane_inverse_translate
    (δ a b : ℝ) (v : BisectorSphere) (hv : v.val 2 < 1) :
    boundaryPlaneInverseTerm δ a b (psL2BoundaryPlane v + (a, b)) = psL2CuspWeight δ v := by
  have hbase : psQ ((0 : ℂ), 1) v.val = 1 := by
    norm_num [psQ, psCoord]
    ring
  have hK : psKernel δ ((0 : ℂ) + Complex.I * (0 : ℝ), 1) v.val = 1 := by
    simp [psKernel, psLogKernel, hbase]
  have H := boundary_plane_inverse_mul_kernel δ 0 0 v hv
  erw [hK, one_mul] at H
  rw [← H]
  unfold boundaryPlaneInverseTerm
  congr 2
  simp only [Prod.fst_add, Prod.snd_add]
  ring

private theorem boundary_plane_inverse_continuous (δ a b : ℝ) :
    Continuous (boundaryPlaneInverseTerm δ a b) := by
  have hbase : Continuous (fun x : ℝ × ℝ =>
      (1 : ℝ) / (((a - x.1) ^ 2 + (b - x.2) ^ 2) + 1 ^ 2)) :=
    continuous_const.div (by fun_prop) (fun _ => ne_of_gt (by positivity))
  unfold boundaryPlaneInverseTerm psL2CuspTerm
  exact (hbase.rpow_const (fun _ => Or.inl (ne_of_gt (by positivity)))).inv₀
    (fun _ => ne_of_gt (by positivity))

private theorem boundary_plane_coord_measurable :
    let _ : MeasurableSpace BisectorMatrix := borel _
    Measurable boundaryPlaneCoord := by
  let _ : MeasurableSpace BisectorMatrix := borel _
  let _ : BorelSpace BisectorMatrix := ⟨rfl⟩
  have he (i j : Fin 2) : Continuous (fun x : BisectorMatrix => x i j) := by
    fun_prop
  have h := (he 0 1).measurable.div (he 1 1).measurable
  exact (Complex.continuous_re.measurable.comp h).prodMk (Complex.continuous_im.measurable.comp h)

/-- Sullivan's Euclidean cusp measure is invariant under every upper
unipotent translation in the group. The reciprocal finite-coordinate kernel
transfers the spherical conformal identity to the plane. -/
theorem ps_cusp_measure_translate
    {Γ : Subgroup BisectorSL2} {δ : ℝ} {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν)
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (u : Γ) (a b : ℝ)
    (hu : (u.val : BisectorMatrix) = !![1, (a : ℂ) + Complex.I * b; 0, 1]) :
    Measure.map (fun x => x + (a, b)) (psL2CuspMeasure δ ν) = psL2CuspMeasure δ ν := by
  let _ : MeasurableSpace BisectorMatrix := borel _
  let _ : BorelSpace BisectorMatrix := ⟨rfl⟩
  let T (x : ℝ × ℝ) := x + (a, b)
  let A (v : BisectorSphere) := boundaryProjectorAction u.val (spinLine v)
  let K (v : BisectorSphere) := psKernel δ (boundaryShiftPoint u.val) v.val
  let w (v : BisectorSphere) := ENNReal.ofReal (psL2CuspWeight δ v)
  let W := boundaryPlaneInverseTerm δ a b
  have hT : Measurable T := measurable_id.add measurable_const
  have hP := boundary_plane_coord_measurable
  have hspin : Measurable spinLine := boundary_spinLine_continuous.measurable
  have hplane : Measurable psL2BoundaryPlane := by
    unfold psL2BoundaryPlane
    fun_prop
  have hA : Measurable A := by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (boundary_projector_action_continuousAt_line u.val v).comp
      boundary_spinLine_continuous.continuousAt
  have hp : boundaryShiftPoint u.val ∈ bkH3 :=
    bkH3Act_mem u.val (show (0, 1) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  have hK : Measurable (fun v => ENNReal.ofReal (K v)) :=
    (boundary_poisson_continuous δ (boundaryShiftPoint u.val) hp).measurable.ennreal_ofReal
  have hw : Measurable w := by
    unfold w psL2CuspWeight
    have hv : Measurable (fun v : BisectorSphere => v.val 2) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable.comp continuous_subtype_val.measurable
    exact ((measurable_const.mul (measurable_const.div (measurable_const.sub hv)).log).exp).ennreal_ofReal
  have hW : Measurable (fun x => ENNReal.ofReal (W x)) :=
    (boundary_plane_inverse_continuous δ a b).measurable.ennreal_ofReal
  ext s hs
  let I : (ℝ × ℝ) → ENNReal := s.indicator 1
  let F (P : BisectorMatrix) := ENNReal.ofReal (W (boundaryPlaneCoord P)) * I (boundaryPlaneCoord P)
  have hI : Measurable I := measurable_const.indicator hs
  have hF : Measurable F := (hW.comp hP).mul (hI.comp hP)
  have hmap := congrArg (fun μ : Measure BisectorMatrix => ∫⁻ P, F P ∂μ)
    (boundary_conformal_map_eq hν u)
  change (∫⁻ P, F P ∂Measure.map A ν) =
    ∫⁻ P, F P ∂Measure.map spinLine (ν.withDensity (fun v => ENNReal.ofReal (K v))) at hmap
  rw [lintegral_map hF hA, lintegral_map hF hspin] at hmap
  have hFs : Measurable (fun v => F (spinLine v)) := hF.comp hspin
  rw [lintegral_withDensity_eq_lintegral_mul ν hK hFs] at hmap
  have hleft : (∫⁻ v, F (A v) ∂ν) =
      ∫⁻ v, w v * I (T (psL2BoundaryPlane v)) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hn] with v hv
    change ENNReal.ofReal (W (boundaryPlaneCoord (boundaryProjectorAction u.val (spinLine v)))) *
        I (boundaryPlaneCoord (boundaryProjectorAction u.val (spinLine v))) = _
    rw [boundary_plane_projector_translate u.val a b hu v hv, boundary_plane_coord_spinLine]
    change ENNReal.ofReal (boundaryPlaneInverseTerm δ a b (psL2BoundaryPlane v + (a, b))) *
        I (T (psL2BoundaryPlane v)) = _
    rw [boundary_plane_inverse_translate δ a b v hv]
  have hright : (∫⁻ v, (fun v => ENNReal.ofReal (K v)) v * F (spinLine v) ∂ν) =
      ∫⁻ v, w v * I (psL2BoundaryPlane v) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hn] with v hv
    change ENNReal.ofReal (K v) *
        (ENNReal.ofReal (W (boundaryPlaneCoord (spinLine v))) * I (boundaryPlaneCoord (spinLine v))) = _
    rw [boundary_plane_coord_spinLine, ← mul_assoc,
      ← ENNReal.ofReal_mul (show 0 ≤ K v from (Real.exp_pos _).le)]
    change ENNReal.ofReal (psKernel δ (boundaryShiftPoint u.val) v.val *
      boundaryPlaneInverseTerm δ a b (psL2BoundaryPlane v)) * I (psL2BoundaryPlane v) = _
    rw [boundary_plane_shiftPoint u.val a b hu, boundary_plane_inverse_mul_kernel δ a b v hv]
  have h₁ : Measure.map T (psL2CuspMeasure δ ν) s =
      ∫⁻ v, w v * I (T (psL2BoundaryPlane v)) ∂ν := by
    calc
      _ = ∫⁻ x, I x ∂Measure.map T (psL2CuspMeasure δ ν) := (lintegral_indicator_one hs).symm
      _ = _ := by
        rw [lintegral_map hI hT, psL2CuspMeasure]
        erw [lintegral_map (hI.comp hT) hplane,
          lintegral_withDensity_eq_lintegral_mul ν hw ((hI.comp hT).comp hplane)]
        rfl
  have h₂ : psL2CuspMeasure δ ν s =
      ∫⁻ v, w v * I (psL2BoundaryPlane v) ∂ν := by
    calc
      _ = ∫⁻ x, I x ∂psL2CuspMeasure δ ν := (lintegral_indicator_one hs).symm
      _ = _ := by
        rw [psL2CuspMeasure, lintegral_map hI hplane]
        erw [lintegral_withDensity_eq_lintegral_mul ν hw (hI.comp hplane)]
        rfl
  change Measure.map T (psL2CuspMeasure δ ν) s = psL2CuspMeasure δ ν s
  rw [h₁, h₂]
  exact hleft.symm.trans (hmap.trans hright)

end Kontorovich.ApollonianLocalGlobal
