module

public import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.RayleighHilbert
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The boundary Jacobian for BK (4.10). The normalized parameter-two Poisson
kernel is an approximate identity on the chordal sphere. Its cocycle and
Fubini give the Jacobian without choosing a differentiable angular section.
Polarizing the determinant gives the exact chordal rescaling. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped Matrix

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem bjRayFormula (x y : BisectorSphere) (t : ℝ) :
    psKernel 2 (boundaryRayPoint x t) y.val =
      ((Real.exp t * (dist x y ^ 2 / 4) + Real.exp (-t) * (1 - dist x y ^ 2 / 4)) ^ 2)⁻¹ := by
  rw [← orbitalPair_ratio _ (boundaryRayPoint_mem _ _), orbitalPair_boundaryRayPoint,
    Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs]

private theorem bjRayContinuous (t : ℝ) :
    Continuous (fun p : BisectorSphere × BisectorSphere =>
      psKernel 2 (boundaryRayPoint p.1 t) p.2.val) := by
  simp_rw [bjRayFormula]
  apply Continuous.inv₀
  · fun_prop
  · intro p
    have h : 0 < orbitalPair (boundaryRayPoint p.1 t) (spinLine p.2) := by
      rw [orbitalPair_line _ (boundaryRayPoint_mem _ _)]
      exact div_pos (ps_q_pos _ (boundaryRayPoint_mem _ _)) (boundaryRayPoint_mem _ _)
    rw [orbitalPair_boundaryRayPoint] at h
    exact (sq_pos_of_pos h).ne'

private theorem bjRaySmall {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ t : ℝ, ∀ x y : BisectorSphere, r ≤ dist x y →
      psKernel 2 (boundaryRayPoint x t) y.val ≤ ε := by
  let L := 1 + ε⁻¹
  have hL : 0 < L := by unfold L; positivity
  refine ⟨Real.log (L / (r ^ 2 / 4)), ?_⟩
  intro x y hxy
  rw [bjRayFormula, Real.exp_log (by positivity)]
  have hs : dist x y ^ 2 / 4 ≤ 1 := by
    nlinarith [bisectorSphere_dist_le_two x y, dist_nonneg (x := x) (y := y)]
  have hbound : L ≤ L / (r ^ 2 / 4) * (dist x y ^ 2 / 4) := by
    calc
      _ = L / (r ^ 2 / 4) * (r ^ 2 / 4) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hlin := hbound.trans (le_add_of_nonneg_right
    (mul_nonneg (Real.exp_pos (-(Real.log (L / (r ^ 2 / 4))))).le (sub_nonneg.mpr hs)))
  apply (inv_le_comm₀ (sq_pos_of_pos (hL.trans_le hlin)) he).mpr
  exact le_trans (show ε⁻¹ ≤ L ^ 2 by unfold L; nlinarith [inv_pos.mpr he]) (pow_le_pow_left₀ hL.le hlin _)

private theorem bjMass (g : BKSpinGroup) :
    (∫ x : BisectorSphere, psKernel 2 (spinFoot g) x.val ∂bkSphereArea) = 1 := by
  have h := bkSphericalCoefficient_eq_poisson (show (2 : ℝ) ≠ 1 by norm_num) g
  rw [bk_spherical_coefficient_parameter_two] at h
  exact_mod_cast h.symm

private theorem bjCoupling (g : BKSpinGroup) (t : ℝ) (y : BisectorSphere) :
    (∫ x : BisectorSphere, psKernel 2 (spinFoot g) x.val *
        psKernel 2 (boundaryRayPoint y t) (bkBoundaryAction g⁻¹ x).val ∂bkSphereArea) = 1 := by
  have h := bjMass (g * boundaryRaySpin y t)
  simp_rw [psKernel_cocycle] at h
  exact h

private theorem bjApprox (F : BisectorSphere → ℂ) (hF : Continuous F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, ∀ x : BisectorSphere,
      ‖F x - ∫ y : BisectorSphere,
        F y * (psKernel 2 (boundaryRayPoint y t) x.val : ℂ) ∂bkSphereArea‖ ≤ ε := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  let L := 2 * |M| + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hF) (ε / 2) (by positivity)
  obtain ⟨t, ht⟩ := bjRaySmall hr (show 0 < (ε / 2) / L by positivity)
  refine ⟨t, fun x => ?_⟩
  let P (y : BisectorSphere) := psKernel 2 (boundaryRayPoint y t) x.val
  have hP := (bjRayContinuous t).comp (show Continuous (fun y : BisectorSphere => (y,x)) by fun_prop)
  change Continuous P at hP
  have hp (y) : 0 < P y := Real.exp_pos _
  have hI : (∫ y, P y ∂bkSphereArea) = 1 := by
    refine Eq.trans ?_ (bjMass (boundaryRaySpin x t))
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change psKernel 2 (boundaryRayPoint y t) x.val = psKernel 2 (boundaryRayPoint x t) y.val
    rw [bjRayFormula, bjRayFormula, dist_comm x y]
  have hPc := Complex.continuous_ofReal.comp hP
  change Continuous (fun y => (P y : ℂ)) at hPc
  have hfar (y) (h : r ≤ dist y x) : P y ≤ (ε / 2) / L := ht y x h
  change ‖F x - ∫ y, F y * (P y : ℂ) ∂bkSphereArea‖ ≤ ε
  clear_value P
  have hi := hP.integrable_of_hasCompactSupport (μ := bkSphereArea) (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ y, F x * (P y : ℂ) ∂bkSphereArea) = F x := by
    rw [integral_const_mul, integral_complex_ofReal, hI, Complex.ofReal_one, mul_one]
  change ‖F x - ∫ y, F y * (P y : ℂ) ∂bkSphereArea‖ ≤ ε
  have hi1 : Integrable (fun y => F x * (P y : ℂ)) bkSphereArea :=
    ((continuous_const (y := F x)).mul hPc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y => F y * (P y : ℂ)) bkSphereArea :=
    (hF.mul hPc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← h1, ← integral_sub hi1 hi2]
  apply le_trans (b := ∫ y, ε / 2 * P y + ε / 2 ∂bkSphereArea)
  · apply norm_integral_le_of_norm_le ((hi.const_mul (ε / 2)).add (integrable_const (ε / 2)))
    filter_upwards with y
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp y)]
    by_cases h : dist x y < r
    · have hxy := hc h
      rw [dist_eq_norm] at hxy
      exact (mul_le_mul_of_nonneg_right hxy.le (hp y).le).trans (le_add_of_nonneg_right (by positivity))
    · have hb : ‖F x - F y‖ ≤ L :=
        (norm_sub_le _ _).trans (by unfold L; linarith [hM x (mem_univ _), hM y (mem_univ _), le_abs_self M])
      refine le_trans (mul_le_mul hb (hfar y (by rw [dist_comm]; exact le_of_not_gt h)) (hp y).le hL.le) ?_
      rw [mul_div_cancel₀ _ hL.ne']
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hp y).le)
  · rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hI]
    simp

private theorem bjChange (g : BKSpinGroup) (F : BisectorSphere → ℂ) (hF : Continuous F) :
    (∫ x : BisectorSphere, F (bkBoundaryAction g⁻¹ x) *
        (psKernel 2 (spinFoot g) x.val : ℂ) ∂bkSphereArea) =
      ∫ x : BisectorSphere, F x ∂bkSphereArea := by
  let T := bkBoundaryAction g⁻¹
  let J (x : BisectorSphere) := psKernel 2 (spinFoot g) x.val
  have hJ : Continuous J := boundary_poisson_continuous 2 _ (spinFoot_mem g)
  have hT : Continuous T := bkBoundaryAction_continuous _
  have hJp (x) : 0 < J x := Real.exp_pos _
  have hmass : (∫ x, J x ∂bkSphereArea) = 1 := bjMass g
  have hcoup (t : ℝ) (y : BisectorSphere) :
      (∫ x, J x * psKernel 2 (boundaryRayPoint y t) (T x).val ∂bkSphereArea) = 1 := bjCoupling g t y
  change (∫ x, F (T x) * (J x : ℂ) ∂bkSphereArea) = ∫ y, F y ∂bkSphereArea
  clear_value T J
  have hJi := hJ.integrable_of_hasCompactSupport (μ := bkSphereArea) (HasCompactSupport.of_compactSpace _)
  have hA : Integrable (fun x => F (T x) * (J x : ℂ)) bkSphereArea :=
    ((hF.comp hT).mul (Complex.continuous_ofReal.comp hJ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  obtain ⟨t, ht⟩ := bjApprox F hF he
  let K (p : BisectorSphere × BisectorSphere) := psKernel 2 (boundaryRayPoint p.1 t) p.2.val
  have hK : Continuous K := bjRayContinuous t
  specialize hcoup t
  change ∀ y, (∫ x, J x * K (y, T x) ∂bkSphereArea) = 1 at hcoup
  change ∀ x, ‖F x - ∫ y, F y * (K (y,x) : ℂ) ∂bkSphereArea‖ ≤ ε at ht
  clear_value K
  let B (x y : BisectorSphere) :=
    F y * ((J x * K (y, T x) : ℝ) : ℂ)
  have hC : Continuous (Function.uncurry B) := by
    have hP : Continuous (fun p : BisectorSphere × BisectorSphere => (p.2, T p.1)) :=
      continuous_snd.prodMk (hT.comp continuous_fst)
    have hW : Continuous (fun p : BisectorSphere × BisectorSphere =>
        J p.1 * K (p.2,T p.1)) :=
      (hJ.comp continuous_fst).mul (hK.comp hP)
    have hF' : Continuous (fun z : BisectorSphere × BisectorSphere => F z.2) := hF.comp continuous_snd
    exact hF'.mul (Complex.continuous_ofReal.comp hW)
  have hi := hC.integrable_of_hasCompactSupport (μ := bkSphereArea.prod bkSphereArea)
    (HasCompactSupport.of_compactSpace _)
  have hB : (∫ x, ∫ y, B x y ∂bkSphereArea ∂bkSphereArea) =
      ∫ y, F y ∂bkSphereArea := by
    rw [integral_integral_swap (f := B) hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [B]
    rw [integral_const_mul, integral_complex_ofReal, hcoup, Complex.ofReal_one, mul_one]
  have hBi : Integrable (fun x => ∫ y, B x y ∂bkSphereArea) bkSphereArea := hi.integral_prod_left
  change ‖(∫ x, F (T x) * (J x : ℂ) ∂bkSphereArea) - ∫ y, F y ∂bkSphereArea‖ ≤ ε
  rw [← hB, ← integral_sub hA hBi]
  refine (norm_integral_le_of_norm_le (hJi.const_mul ε) ?_).trans ?_
  · filter_upwards with x
    have hfactor (y) : B x y = F y * (K (y, T x) : ℂ) * (J x : ℂ) := by
      dsimp only [B]
      push_cast
      ring
    change ‖F (T x) * (J x : ℂ) - ∫ y, B x y ∂bkSphereArea‖ ≤ ε * J x
    simp_rw [hfactor]
    rw [integral_mul_const, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hJp x)]
    exact mul_le_mul_of_nonneg_right (ht (T x)) (hJp x).le
  · rw [integral_const_mul]
    rw [hmass, mul_one]

private theorem bjLine (g : BKSpinGroup) (u : BisectorSphere) :
    spinLine (bkBoundaryAction g⁻¹ u) =
      (psKernel 1 (spinFoot g) u.val : ℂ) • bisectorHyperbolicAction g⁻¹ (spinLine u) := by
  let X := bisectorHyperbolicAction g⁻¹ (spinLine u)
  have ht : 0 < orbitalPair (spinFoot g) (spinLine u) := by
    rw [orbitalPair_line _ (spinFoot_mem g)]
    exact div_pos (ps_q_pos u (spinFoot_mem g)) (spinFoot_mem g)
  have hH : Xᴴ = X := by
    simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian]
  have htr : X.trace = (orbitalPair (spinFoot g) (spinLine u) : ℂ) := by
    have h0 : (X 0 0).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hH
      simp at h
      linarith
    have h1 : (X 1 1).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hH
      simp at h
      linarith
    exact Complex.ext (orbitalPair_eq_trace_inv g u).symm (by simp [Matrix.trace_fin_two, h0, h1])
  rw [spinLine_bkBoundaryAction, boundaryProjectorAction, htr,
    ← orbitalPair_ratio _ (spinFoot_mem g), abs_of_pos ht, Real.rpow_neg ht.le,
    Real.rpow_one, Complex.ofReal_inv]

private theorem bjChord (g : BKSpinGroup) (ξ η : BisectorSphere) :
    dist (bkBoundaryAction g⁻¹ ξ) (bkBoundaryAction g⁻¹ η) ^ 2 / 4 =
      psKernel 1 (spinFoot g) ξ.val * psKernel 1 (spinFoot g) η.val * (dist ξ η ^ 2 / 4) := by
  let c₁ := psKernel 1 (spinFoot g) ξ.val
  let c₂ := psKernel 1 (spinFoot g) η.val
  let a := g⁻¹
  have hsp (u : BisectorSphere) : spinLine (bkBoundaryAction a u) =
      (psKernel 1 (spinFoot g) u.val : ℂ) • ((a : BisectorMatrix) * spinLine u * (a : BisectorMatrix)ᴴ) :=
    bjLine g u
  have hdet_sum (A B : BisectorMatrix) :
      (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hsum : spinLine (bkBoundaryAction a ξ) + spinLine (bkBoundaryAction a η) =
      (a : BisectorMatrix) * ((c₁ : ℂ) • spinLine ξ + (c₂ : ℂ) • spinLine η) * (a : BisectorMatrix)ᴴ := by
    rw [hsp ξ, hsp η, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hdet1 : (spinLine (bkBoundaryAction a ξ) + spinLine (bkBoundaryAction a η)).det =
      1 - (spinLine (bkBoundaryAction a ξ) * spinLine (bkBoundaryAction a η)).trace := by
    rw [hdet_sum, spinLine_det, spinLine_det, spinLine_trace, spinLine_trace]; ring
  have hdet2 : (spinLine (bkBoundaryAction a ξ) + spinLine (bkBoundaryAction a η)).det =
      ((c₁ * c₂ : ℝ) : ℂ) * (1 - (spinLine ξ * spinLine η).trace) := by
    rw [hsum, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, a.det_coe, star_one, one_mul, mul_one,
      hdet_sum, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, spinLine_det, spinLine_det,
      Matrix.trace_smul, Matrix.trace_smul, spinLine_trace, spinLine_trace,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    simp only [mul_zero, zero_add, smul_eq_mul, mul_one, Complex.ofReal_mul]; ring
  have hre := congrArg Complex.re (hdet1.symm.trans hdet2)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  rw [spinLine_mul_trace_re, spinLine_mul_trace_re] at hre
  dsimp only [c₁, c₂, a] at hre
  linarith

theorem bcr_sph_change_of_variables_and_cocycle (g : BKSpinGroup) :
    (∀ ξ η : BisectorSphere,
      dist (bkBoundaryAction g⁻¹ ξ) (bkBoundaryAction g⁻¹ η) ^ 2 / 4 =
        psKernel 1 (spinFoot g) ξ.val * psKernel 1 (spinFoot g) η.val * (dist ξ η ^ 2 / 4)) ∧
    (∀ {F : BisectorSphere → ℂ}, Continuous F →
      (∫ ξ : BisectorSphere, F (bkBoundaryAction g⁻¹ ξ) * (psKernel 2 (spinFoot g) ξ.val : ℂ) ∂bkSphereArea) =
        ∫ ξ : BisectorSphere, F ξ ∂bkSphereArea) := by
  exact ⟨bjChord g, fun {_} h => bjChange g _ h⟩

end Kontorovich.ApollonianLocalGlobal

