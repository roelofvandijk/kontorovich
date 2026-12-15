module

public import Kontorovich.ApollonianLocalGlobal.BisectorModelPair
public import Kontorovich.ApollonianLocalGlobal.SpinKernel
import all Kontorovich.ApollonianLocalGlobal.BisectorCountBump
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.BoundaryProjector
import Kontorovich.ApollonianLocalGlobal.BisectorConcentration
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extend the ground model pairing from Poisson kernels to all continuous tests. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix Topology

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem bcr_model_test_joint {s : ℝ} (f : C(BisectorSphere, ℂ)) :
    Continuous (fun p : BKSpinGroup × BisectorSphere =>
      (psKernel s (spinFoot p.1) p.2.val : ℂ) * f (bkBoundaryAction p.1⁻¹ p.2)) := by
  let A (p : BKSpinGroup × BisectorSphere) : BisectorMatrix :=
    ((p.1⁻¹ : BKSpinGroup) : BisectorMatrix) * spinLine p.2 * ((p.1⁻¹ : BKSpinGroup) : BisectorMatrix)ᴴ
  have hg : Continuous (fun p : BKSpinGroup × BisectorSphere => ((p.1⁻¹ : BKSpinGroup) : BisectorMatrix)) :=
    continuous_subtype_val.comp
      (show Continuous (fun p : BKSpinGroup × BisectorSphere => (p.1⁻¹ : BKSpinGroup)) from
        continuous_fst.inv)
  have hA : Continuous A :=
    (hg.mul (boundary_spinLine_continuous.comp continuous_snd)).mul hg.matrix_conjTranspose
  have ht (p : BKSpinGroup × BisectorSphere) : 0 < (A p).trace.re := by
    simpa [A, bisectorHyperbolicAction] using (bk_projector_trace_pos p.1⁻¹ p.2).1
  have hK (p : BKSpinGroup × BisectorSphere) : psKernel s (spinFoot p.1) p.2.val =
      (A p).trace.re ^ (-s) := by
    rw [← orbitalPair_ratio _ (spinFoot_mem p.1), orbitalPair_eq_trace_inv]
    exact congrArg (fun u : ℝ => u ^ (-s)) (abs_of_pos (ht p))
  have hk : Continuous (fun p : BKSpinGroup × BisectorSphere => psKernel s (spinFoot p.1) p.2.val) := by
    simp_rw [hK]
    exact (Complex.continuous_re.comp hA.matrix_trace).rpow_const (fun p => Or.inl (ht p).ne')
  have ha : Continuous (fun p : BKSpinGroup × BisectorSphere => bkBoundaryAction p.1⁻¹ p.2) := by
    apply Continuous.subtype_mk
    refine bkProjVec_continuous.comp ?_
    unfold boundaryProjectorAction bisectorHyperbolicAction
    change Continuous (fun p => (A p).trace⁻¹ • A p)
    have hn (p : BKSpinGroup × BisectorSphere) : (A p).trace ≠ 0 := by
      simpa [A, bisectorHyperbolicAction] using (bk_projector_trace_pos p.1⁻¹ p.2).2
    exact (hA.matrix_trace.inv₀ hn).smul hA
  exact (Complex.continuous_ofReal.comp hk).mul (f.continuous.comp ha)

private theorem bcr_model_test_inner_continuous {s : ℝ} (ν : Measure BisectorSphere)
    [IsFiniteMeasure ν] (f : C(BisectorSphere, ℂ)) :
    Continuous (fun y : BKSpinGroup =>
      ∫ ξ : BisectorSphere, (psKernel s (spinFoot y) ξ.val : ℂ) *
        f (bkBoundaryAction y⁻¹ ξ) ∂ν) := by
  let : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  let : FirstCountableTopology BisectorMatrix :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  let : FirstCountableTopology BKSpinGroup :=
    Topology.IsEmbedding.subtypeVal.firstCountableTopology
  let p (y : BKSpinGroup) (ξ : BisectorSphere) :=
    (psKernel s (spinFoot y) ξ.val : ℂ) * f (bkBoundaryAction y⁻¹ ξ)
  have hc : Continuous p.uncurry := bcr_model_test_joint f
  simpa only [Measure.restrict_univ, p] using
    (continuous_parametric_integral_of_continuous (μ := ν) hc isCompact_univ)

private theorem bcr_model_test_bump_integrable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    (K : SpinKernel μ) :
    Integrable (fun y => K.F (bkSpinEntries y)) μ := by
  have hc : Continuous (fun y => K.F (bkSpinEntries y)) :=
    K.smooth.continuous.comp spinEntries_closed.continuous
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact K.compact (fun y hy => K.support y hy))

public theorem bcr_model_test_all {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) {e v : V} {s : ℝ}
    {F : C(BisectorSphere, ℂ)} (hs : 1 < s) (hs' : s < 2)
    (hdense : (Submodule.span ℂ (Set.range (bcrOrbitFunction s))).topologicalClosure = ⊤)
    (hcoeff : ∀ g, ⟪ρ.operator g e,e⟫_ℂ = bkSphericalCoefficient s g)
    (hv : (v,F) ∈ bcrOrbitGraph ρ e s)
    {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν] (d : ℝ)
    (htest : ∀ g, ⟪ρ.operator g e,v⟫_ℂ =
      ∫ y, K.ψ y * ((d * ∫ ξ : BisectorSphere, psKernel s (spinFoot y) ξ.val *
        psKernel s (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ) :
    ∀ f : C(BisectorSphere, ℂ),
      (∫ x, f x * bcrRiesz s F x ∂bkSphereArea) =
        ∫ y, K.ψ y * ((d : ℂ) * ∫ ξ : BisectorSphere, (psKernel s (spinFoot y) ξ.val : ℂ) *
          f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ := by
  let W (y : BKSpinGroup) (ξ : BisectorSphere) : ℂ := psKernel s (spinFoot y) ξ.val
  let J (f : C(BisectorSphere, ℂ)) (y : BKSpinGroup) : ℂ :=
    ∫ ξ, W y ξ * f (bkBoundaryAction y⁻¹ ξ) ∂ν
  let P (f : C(BisectorSphere, ℂ)) (y : BKSpinGroup) : ℂ := K.ψ y * ((d : ℂ) * J f y)
  let A (x : BisectorSphere) := bcrRiesz s F x
  have ha : Continuous A := bcrRiesz_continuous hs hs' F.continuous
  have hli (f : C(BisectorSphere, ℂ)) : Integrable (fun x => f x * A x) bkSphereArea :=
    (f.continuous.mul ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hji (f : C(BisectorSphere, ℂ)) (y : BKSpinGroup) :
      Integrable (fun ξ => W y ξ * f (bkBoundaryAction y⁻¹ ξ)) ν :=
    ((bcr_model_test_joint f).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : Continuous K.ψ :=
    Complex.continuous_ofReal.comp (K.smooth.continuous.comp spinEntries_closed.continuous)
  have hi (f : C(BisectorSphere, ℂ)) : Integrable (P f) μ :=
    (hb.mul (continuous_const.mul (bcr_model_test_inner_continuous ν f))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact K.compact (fun y hy => by
        apply K.support y
        intro h
        exact hy (by simp [SpinKernel.ψ, h])))
  let L : C(BisectorSphere, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ x, f x * A x ∂bkSphereArea
    map_add' := fun f g => by
      simp only [ContinuousMap.add_apply, add_mul, integral_add (hli f) (hli g)]
    map_smul' := fun a f => by
      simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_assoc, integral_const_mul] }
  have hPadd (f g : C(BisectorSphere, ℂ)) (y : BKSpinGroup) :
      P (f+g) y = P f y + P g y := by
    simp only [P, J, ContinuousMap.add_apply, mul_add, integral_add (hji f y) (hji g y)]
  have hPsmul (a : ℂ) (f : C(BisectorSphere, ℂ)) (y : BKSpinGroup) :
      P (a • f) y = a * P f y := by
    have hJ : J (a • f) y = a * J f y := by
      dsimp only [J]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        ring)
    change K.ψ y * ((d : ℂ) * J (a • f) y) = a * (K.ψ y * ((d : ℂ) * J f y))
    rw [hJ]
    ring
  let R : C(BisectorSphere, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ y, P f y ∂μ
    map_add' := fun f g => by simp only [hPadd, integral_add (hi f) (hi g)]
    map_smul' := fun a f => by simp only [hPsmul, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hL (f : C(BisectorSphere, ℂ)) : ‖L f‖ ≤ ‖F‖ * ‖f‖ := by
    change ‖∫ x, f x * A x ∂bkSphereArea‖ ≤ _
    simpa using (norm_integral_le_of_norm_le_const (μ := bkSphereArea)
      (f := fun x => f x * A x) (C := ‖F‖ * ‖f‖) (Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm ‖F‖]
        exact mul_le_mul (f.norm_coe_le_norm x)
          (bcrRiesz_norm_le hs hs' F.continuous F.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)))
  have hw : Continuous (Function.uncurry W) := by
    change Continuous (fun p : BKSpinGroup × BisectorSphere => (psKernel s (spinFoot p.1) p.2.val : ℂ))
    simpa only [ContinuousMap.one_apply, mul_one] using
      bcr_model_test_joint (s := s) (1 : C(BisectorSphere, ℂ))
  obtain ⟨M, hM⟩ := (K.compact.prod (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere))).exists_bound_of_continuousOn hw.continuousOn
  let C := ‖(d : ℂ)‖ * max M 0
  have hR (f : C(BisectorSphere, ℂ)) : ‖R f‖ ≤ C * ‖f‖ := by
    have hp (y : BKSpinGroup) : ‖P f y‖ ≤ K.F (bkSpinEntries y) * (C * ‖f‖) := by
      by_cases hy : y ∈ K.B
      · have hj : ‖J f y‖ ≤ max M 0 * ‖f‖ := by
          simpa using (norm_integral_le_of_norm_le_const (μ := ν)
            (f := fun ξ => W y ξ * f (bkBoundaryAction y⁻¹ ξ)) (C := max M 0 * ‖f‖)
            (Eventually.of_forall fun ξ => by
              rw [norm_mul]
              exact mul_le_mul ((hM (y, ξ) ⟨hy, mem_univ _⟩).trans (le_max_left _ _))
                (f.norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)))
        have hK0 := K.nonneg (bkSpinEntries y)
        change ‖K.ψ y * ((d : ℂ) * J f y)‖ ≤ _
        rw [norm_mul, norm_mul, SpinKernel.ψ, Complex.norm_real, Real.norm_of_nonneg hK0]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) hK0).trans_eq (by
          dsimp only [C]
          ring)
      · have hz : K.F (bkSpinEntries y) = 0 := not_ne_iff.mp (fun h => hy (K.support y h))
        simp [P, SpinKernel.ψ, hz]
    change ‖∫ y, P f y ∂μ‖ ≤ _
    calc
      _ ≤ ∫ y, K.F (bkSpinEntries y) * (C * ‖f‖) ∂μ :=
        norm_integral_le_of_norm_le ((bcr_model_test_bump_integrable K).mul_const _) (Eventually.of_forall hp)
      _ = _ := by rw [integral_mul_const, K.mass, one_mul]
  let T := L.mkContinuous ‖F‖ hL - R.mkContinuous C hR
  have hz : (Submodule.span ℂ (Set.range (bcrOrbitFunction s))).topologicalClosure ≤ T.ker := by
    apply Submodule.topologicalClosure_minimal _ _ T.isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    change L (bcrOrbitFunction s g) - R (bcrOrbitFunction s g) = 0
    apply sub_eq_zero.mpr
    change (∫ x, (psKernel s (spinFoot g) x.val : ℂ) * bcrRiesz s F x ∂bkSphereArea) = ∫ y, P (bcrOrbitFunction s g) y ∂μ
    rw [← bcr_model_test ρ hs hs' hcoeff hv g, htest g]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [P, J, W, bcrOrbitFunction, ContinuousMap.coe_mk]
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [hdense] at hz
  intro f
  exact sub_eq_zero.mp (show T f = 0 from hz (show f ∈ ⊤ from trivial))

public theorem bcr_model_test_real {s : ℝ} {F : C(BisectorSphere, ℂ)}
    (hs : 1 < s) (hs' : s < 2)
    {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)
    (ν : Measure BisectorSphere) (d : ℝ)
    (htest : ∀ f : C(BisectorSphere, ℂ),
      (∫ x, f x * bcrRiesz s F x ∂bkSphereArea) =
        ∫ y, K.ψ y * ((d : ℂ) * ∫ ξ : BisectorSphere, (psKernel s (spinFoot y) ξ.val : ℂ) *
          f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ) :
    (∀ f : C(BisectorSphere, ℝ),
      (∫ x, f x * (bcrRiesz s F x).re ∂bkSphereArea) =
        ∫ y, K.F (bkSpinEntries y) * (d * ∫ ξ : BisectorSphere,
          psKernel s (spinFoot y) ξ.val * f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ) ∧
      ∀ᵐ x ∂bkSphereArea, (bcrRiesz s F x).im = 0 := by
  let A (x : BisectorSphere) := bcrRiesz s F x
  have ha : Continuous A := bcrRiesz_continuous hs hs' F.continuous
  let fc (f : C(BisectorSphere, ℝ)) : C(BisectorSphere, ℂ) :=
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfi (f : C(BisectorSphere, ℝ)) : Integrable (fun x => fc f x * A x) bkSphereArea :=
    ((fc f).continuous.mul ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (f : C(BisectorSphere, ℝ)) :
      (∫ x, fc f x * A x ∂bkSphereArea) =
        ((∫ y, K.F (bkSpinEntries y) * (d * ∫ ξ : BisectorSphere,
          psKernel s (spinFoot y) ξ.val * f (bkBoundaryAction y⁻¹ ξ) ∂ν) ∂μ : ℝ) : ℂ) := by
    rw [htest (fc f), ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [fc, ContinuousMap.coe_mk, SpinKernel.ψ, Complex.ofReal_mul]
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  constructor
  · intro f
    have h := congrArg Complex.re (hc f)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hfi f)] at h
    simpa only [Complex.reCLM_apply, fc, ContinuousMap.coe_mk, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, A] using h
  · let I : C(BisectorSphere, ℝ) := ⟨fun x => (A x).im, Complex.continuous_im.comp ha⟩
    have h := congrArg Complex.im (hc I)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hfi I)] at h
    have hz : (∫ x, (A x).im ^ 2 ∂bkSphereArea) = 0 := by
      simpa only [Complex.imCLM_apply, fc, I, ContinuousMap.coe_mk, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, pow_two] using h
    have hi : Integrable (fun x => (A x).im ^ 2) bkSphereArea :=
      ((Complex.continuous_im.comp ha).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz' := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (A x).im) hi).1 hz
    filter_upwards [hz'] with x hx
    exact eq_zero_of_pow_eq_zero (show (A x).im ^ 2 = 0 from hx)

end Kontorovich.ApollonianLocalGlobal
