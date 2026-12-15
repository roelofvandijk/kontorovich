module

public import Kontorovich.ApollonianLocalGlobal.BisectorModelTransfer
public import Kontorovich.ApollonianLocalGlobal.BisectorRiesz
public import Kontorovich.ApollonianLocalGlobal.BisectorSphereAverage
import all Kontorovich.ApollonianLocalGlobal.BisectorModelTransfer
import all Kontorovich.ApollonianLocalGlobal.BisectorRiesz
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Compact averaging in the cyclic complementary model for BK (4.10). -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
local instance (priority := low) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W

private theorem bcr_average_boundary_eq (g : BKSpinGroup) (x : BisectorSphere) :
    boundarySphereAction g x = bkBoundaryAction g x := by
  apply spinLine_injective
  rw [spinLine_boundarySphereAction, spinLine_bkBoundaryAction]

private theorem bcr_average_action_continuous :
    Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere =>
      boundarySphereAction p.1.val p.2) := by
  have hc := (liftKAction_continuous_prod 1).comp
    (show Continuous (fun p : bkRayleighCompactSubgroup × BisectorSphere => (p.2, p.1⁻¹)) from
      continuous_snd.prodMk continuous_fst.inv)
  simpa only [Function.comp_def, inv_one, boundarySphereAction_one, Subgroup.coe_inv, inv_inv] using hc

private theorem bcr_average_south (k : bkRayleighCompactSubgroup) :
    bkBoundaryAction k.val bkSouthPole = sphereNeg (bkBoundaryAction k.val bkNorthPole) := by
  have hp : sphereNeg bkNorthPole = bkSouthPole := by
    apply Subtype.ext
    apply (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).injective
    ext i
    fin_cases i <;> norm_num [sphereNeg, bkNorthPole, bkSouthPole]
  rw [← hp, ← bcr_average_boundary_eq, ← bcr_average_boundary_eq,
    liftBoundaryAction_su2_eq_rotation, liftBoundaryAction_su2_eq_rotation]
  apply Subtype.ext
  exact map_neg (liftSU2SphereIso k) _

private theorem bcr_average_orbit_law (m : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure m] [m.IsMulLeftInvariant] (x : BisectorSphere) :
    Measure.map (fun k : bkRayleighCompactSubgroup => bkBoundaryAction k.val x) m =
      bkSphereArea := by
  let : m.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior m univ
    isCompact_univ (by simp)
    (by simp) (by simp)
  have hm : m = liftKHaar := MeasureTheory.Measure.isHaarMeasure_eq_of_isProbabilityMeasure m liftKHaar
  subst m
  have hc : Continuous (fun k : bkRayleighCompactSubgroup => bkBoundaryAction k.val x) := by
    simpa only [Function.comp_def, id_eq, bcr_average_boundary_eq] using
      bcr_average_action_continuous.comp (continuous_id.prodMk continuous_const :
        Continuous (fun k : bkRayleighCompactSubgroup => (k,x)))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  rw [← integral_inv_eq_self (fun k : bkRayleighCompactSubgroup => f (bkBoundaryAction k.val x)) liftKHaar]
  exact bcr_k_avg_eq_sphere liftKHaar f.continuous x

private theorem bcr_average_riesz_clm {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    (x : BisectorSphere) :
    ∃ L : C(BisectorSphere, ℂ) →L[ℂ] ℂ, ∀ F, L F = bcrRiesz s F x := by
  let K (y : BisectorSphere) : ℝ :=
    (s - 1) * ((1 - inner ℝ x.val y.val) / 2) ^ ((s - 1) - 1)
  have hK : Integrable K liftSphereProb := compIntertwiner_kernel_integrable hs hs' x
  have hi (F : C(BisectorSphere, ℂ)) :
      Integrable (fun y => (K y : ℂ) * F y) liftSphereProb :=
    (hK.norm.mul_const ‖F‖).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable).mul
        F.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (norm_nonneg _))
  let L : C(BisectorSphere, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F => compIntertwiner s F x
      map_add' := fun F G => by
        change (∫ y, (K y : ℂ) * (F y + G y) ∂liftSphereProb) = _
        simp_rw [mul_add]
        exact integral_add (hi F) (hi G)
      map_smul' := fun c F => by
        change (∫ y, (K y : ℂ) * (c * F y) ∂liftSphereProb) =
          c * (∫ y, (K y : ℂ) * F y ∂liftSphereProb)
        simp_rw [mul_left_comm (↑(K _) : ℂ) c]
        rw [integral_const_mul] }
  have hb (F : C(BisectorSphere, ℂ)) : ‖L F‖ ≤ 1 * ‖F‖ := by
    change ‖compIntertwiner s F x‖ ≤ 1 * ‖F‖
    rw [← bcrRiesz_eq_compIntertwiner, one_mul]
    exact bcrRiesz_norm_le hs hs' F.continuous F.norm_coe_le_norm x
  exact ⟨L.mkContinuous 1 hb, fun F => (bcrRiesz_eq_compIntertwiner s F x).symm⟩

/-- Averaging inverse rotations of a graph vector averages its Riesz transform
over the cap and the antipodal cap at the two respective poles. -/
public theorem bcr_model_angular_average
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (m : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
    {e v : V} {s : ℝ} {F : C(BisectorSphere, ℂ)}
    (hs : 1 < s) (hs' : s < 2) (h : (v,F) ∈ bcrOrbitGraph ρ e s)
    {Φ : Set BisectorSphere} (hΦ : IsOpen Φ) :
    ∃ G : C(BisectorSphere, ℂ),
      ((∫ k in {k : bkRayleighCompactSubgroup | bkBoundaryAction k.val bkNorthPole ∈ Φ},
        ρ.operator k⁻¹.val v ∂m), G) ∈ bcrOrbitGraph ρ e s ∧ ‖G‖ ≤ ‖F‖ ∧
      bcrRiesz s G bkNorthPole = (∫ x in Φ, bcrRiesz s F x ∂bkSphereArea) ∧
      bcrRiesz s G bkSouthPole = (∫ x in sphereNeg ⁻¹' Φ, bcrRiesz s F x ∂bkSphereArea) := by
  let P : Set bkRayleighCompactSubgroup := {k | bkBoundaryAction k.val bkNorthPole ∈ Φ}
  let R (k : bkRayleighCompactSubgroup) :=
    F.comp (⟨boundarySphereAction k.val, boundarySphereAction_continuous _⟩ :
      C(BisectorSphere, BisectorSphere))
  have hR : Continuous R := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact F.continuous.comp bcr_average_action_continuous
  have hc' (x : BisectorSphere) :
      Continuous (fun k : bkRayleighCompactSubgroup => bkBoundaryAction k.val x) := by
    simpa only [Function.comp_def, id_eq, bcr_average_boundary_eq] using
      bcr_average_action_continuous.comp (continuous_id.prodMk continuous_const :
        Continuous (fun k : bkRayleighCompactSubgroup => (k,x)))
  have hPm : MeasurableSet P := hΦ.measurableSet.preimage (hc' bkNorthPole).measurable
  let Y (k : bkRayleighCompactSubgroup) := (ρ.operator k⁻¹.val v, R k)
  have hc : Continuous Y :=
    ((ρ.strong_continuous v).comp (continuous_subtype_val.comp continuous_inv)).prodMk hR
  have hi : IntegrableOn Y P m :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hg (k : bkRayleighCompactSubgroup) : Y k ∈ bcrOrbitGraph ρ e s := by
    simpa [Y, R] using bcr_rotate_graph ρ h k⁻¹
  have hh : (∫ k in P, Y k ∂m) ∈ bcrOrbitGraph ρ e s := by
    rw [← integral_indicator hPm]
    refine ((bcrOrbitGraph ρ e s).restrictScalars ℝ).convex.integral_mem
      (Submodule.isClosed_topologicalClosure _) (Eventually.of_forall fun k => ?_)
      (hi.integrable_indicator hPm)
    by_cases hk : k ∈ P
    · simpa [hk] using hg k
    · simp [hk]
  let G := ∫ k in P, R k ∂m
  have he : (∫ k in P, Y k ∂m) = ((∫ k in P, ρ.operator k⁻¹.val v ∂m), G) :=
    Prod.ext (fst_integral hi) (snd_integral hi)
  rw [he] at hh
  have hmass : (m.restrict P).real univ ≤ 1 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    have hm : m P ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hm
  have hn : ‖G‖ ≤ ‖F‖ := by
    refine (norm_integral_le_of_norm_le_const
      (μ := m.restrict P) (f := R) (C := ‖F‖) (Eventually.of_forall fun k => ?_)).trans
        (mul_le_of_le_one_right (norm_nonneg F) hmass)
    exact (ContinuousMap.norm_le _ (norm_nonneg F)).2 fun z => F.norm_coe_le_norm _
  have hEval (x : BisectorSphere) :
      bcrRiesz s G x = ∫ k in P, bcrRiesz s F (bkBoundaryAction k.val x) ∂m := by
    obtain ⟨L,hL⟩ := bcr_average_riesz_clm hs hs' x
    have hRi : Integrable R (m.restrict P) := hi.snd
    rw [← hL, show G = ∫ k in P, R k ∂m from rfl, ← L.integral_comp_comm hRi]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    have hRot : ⇑(R k) = psActSph (s : ℂ) k⁻¹.val F := by
      funext z
      rw [psActSph_k]
      simp [R]
    change L (R k) = bcrRiesz s F (bkBoundaryAction k.val x)
    rw [hL, bcrRiesz_eq_compIntertwiner, hRot, compIntertwiner_intertwine hs hs' _ F.continuous,
      psActSph_k, ← bcrRiesz_eq_compIntertwiner]
    simp [bcr_average_boundary_eq]
  have hCap (x : BisectorSphere) {Ω : Set BisectorSphere} (hΩ : IsOpen Ω) :
      (∫ k in {k : bkRayleighCompactSubgroup | bkBoundaryAction k.val x ∈ Ω},
        bcrRiesz s F (bkBoundaryAction k.val x) ∂m) =
      ∫ z in Ω, bcrRiesz s F z ∂bkSphereArea := by
    have hm := setIntegral_map (μ := m) hΩ.measurableSet
      (bcrRiesz_continuous hs hs' F.continuous).aestronglyMeasurable (hc' x).measurable.aemeasurable
    rw [bcr_average_orbit_law] at hm
    exact hm.symm
  refine ⟨G,hh,hn,(hEval _).trans (hCap _ hΦ),?_⟩
  have hneg : Continuous sphereNeg := continuous_subtype_val.neg.subtype_mk _
  have hP : P = {k : bkRayleighCompactSubgroup |
      bkBoundaryAction k.val bkSouthPole ∈ sphereNeg ⁻¹' Φ} := by
    ext k
    change bkBoundaryAction k.val bkNorthPole ∈ Φ ↔
      sphereNeg (bkBoundaryAction k.val bkSouthPole) ∈ Φ
    rw [bcr_average_south, sphereNeg_invol]
  rw [hEval, hP]
  exact hCap _ (hΦ.preimage hneg)

end Kontorovich.ApollonianLocalGlobal
