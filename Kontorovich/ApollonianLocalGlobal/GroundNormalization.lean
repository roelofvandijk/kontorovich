module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

/-! BK (4.1). Normalization on any measurable scalar fundamental domain. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff

private theorem h3_fundamental_positive {Γ : Subgroup BKH3Spin}
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D) :
    0 < volume D := by

  have ct : Set.Countable (Γ : Set BKH3Spin) := by
    refine (Set.countable_iUnion (fun n : ℕ ↦ (hfinite n).countable)).mono ?_
    intro g hg
    obtain ⟨n,hn⟩ := exists_nat_gt (bisectorFrobeniusSq g)
    exact Set.mem_iUnion.mpr ⟨n,hg,hn⟩
  let _ : Countable Γ := ct.to_subtype
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hn := ho.measure_pos volume ⟨(0,1),show (0:ℝ) < 1 from zero_lt_one⟩
  let _ : NeZero ((volume : Measure BKH3Coordinates).restrict bkH3) :=
    ⟨by intro h; exact hn.ne' (by simpa using congrArg (fun m : Measure BKH3Coordinates => m Set.univ) h)⟩
  by_contra! h
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have null (g : Γ) : volume (bkH3Act g.val '' D) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (nonpos_iff_eq_zero.mp h)
    intro z hz
    have hd := (bkH3_denom_pos g.val (hD.2.1 hz)).ne'
    have hc := Complex.ofReal_ne_zero.mpr hd
    apply DifferentiableAt.differentiableWithinAt
    have dr : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦ (w.2 : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z differentiableAt_snd
    have dbb : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
        g.val 1 0 * w.1 + g.val 1 1) z := by fun_prop
    have dd : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
        ‖g.val 1 0 * w.1 + g.val 1 1‖^2 + ‖g.val 1 0‖^2 * w.2^2) z :=
      (dbb.norm_sq ℂ).add
        ((differentiableAt_snd.pow 2).const_mul _)
    have dc := Complex.ofRealCLM.differentiableAt.comp z dd
    unfold bkH3Act
    simp only [div_eq_mul_inv]
    refine DifferentiableAt.prodMk ?_ ?_
    · refine DifferentiableAt.mul ?_ (dc.inv hc)
      simp only [Complex.star_def]
      have db : DifferentiableAt ℝ (fun w : BKH3Coordinates ↦
          (starRingEnd ℂ) (g.val 1 0 * w.1 + g.val 1 1)) z :=
        Complex.conjCLE.differentiableAt.comp z dbb
      exact (((differentiableAt_fst.const_mul (g.val 0 0)).add_const (g.val 0 1)).mul db).add
        ((dr.pow 2).const_mul _)
    · exact differentiableAt_snd.mul (dd.inv hd)
  have he : ∀ᵐ z ∂volume.restrict bkH3, z ∉ ⋃ g : Γ, bkH3Act g.val '' D :=
    ae_restrict_of_ae (ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact measure_iUnion_null null))
  obtain ⟨z,hz,hrep,hout⟩ := ((ae_restrict_mem ho.measurableSet).and (hD.2.2.and he)).exists
  obtain ⟨w,⟨hw,g,rfl⟩,_⟩ := hrep
  exact hout (Set.mem_iUnion.mpr ⟨g⁻¹, _, hw, by
    rw [Subgroup.coe_inv, ← bkH3Act_mul _ _ hz, inv_mul_cancel, bkH3Act_one hz]⟩)

theorem h3_laplace_smul (c : ℝ) (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) :
    bkH3Laplace (c • f) z = c * bkH3Laplace f z := by
  have he (j : Fin 3) : bkH3Partial j (c • f) = c • bkH3Partial j f := by
    funext w
    simp [bkH3Partial, fderiv_const_smul_field]
  simp only [bkH3Laplace, he, bkH3Partial, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- A positive, square-integrable Poisson transform admits the normalization
in Theorem 4.1, independently of the choice of transversal. -/
theorem normalize_h3_ground {Γ : Subgroup BKH3Spin}
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    {eig : ℝ} (f : BKH3Coordinates → ℝ) (hs : ContDiffOn ℝ ∞ f bkH3)
    (hi : bkH3Invariant Γ f) (hp : ∀ z ∈ bkH3, 0 < f z)
    (hL : IntegrableOn (fun z => f z * f z / z.2^3) D)
    (he : ∀ z ∈ bkH3, bkH3Laplace f z = eig*f z) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧ bkH3Invariant Γ φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D φ φ = 1 ∧
      ∀ z ∈ bkH3, bkH3Laplace φ z = eig*φ z := by
  have pos (z : BKH3Coordinates) (hz : z ∈ D) : 0 < f z * f z / z.2^3 :=
    div_pos (mul_pos (hp z (hD.2.1 hz)) (hp z (hD.2.1 hz))) (pow_pos (hD.2.1 hz) _)
  have hnorm : 0 < bkH3ScalarProduct D f f := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hL).mpr
    · refine lt_of_lt_of_le ?_ (measure_mono (show D ⊆ Function.support
        (fun z : BKH3Coordinates => f z * f z / z.2^3) from fun z hz => (pos z hz).ne'))
      rw [Measure.restrict_apply hD.1, Set.inter_self]
      exact h3_fundamental_positive hfinite hD
    · filter_upwards [ae_restrict_mem hD.1] with z hz using (pos z hz).le
  let c := (Real.sqrt (bkH3ScalarProduct D f f))⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c • f, contDiffOn_const.smul hs, ?_, ?_, ?_, ?_⟩
  · intro g z hz
    simp only [Pi.smul_apply, hi g z hz]
  · exact fun z hz ↦ mul_pos hc (hp z hz)
  · have eq (z : BKH3Coordinates) :
        (c • f) z * (c • f) z / z.2^3 = c^2 * (f z * f z / z.2^3) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [bkH3ScalarProduct, eq, integral_const_mul]
    change c^2 * bkH3ScalarProduct D f f = 1
    unfold c
    rw [inv_pow, Real.sq_sqrt hnorm.le, inv_mul_cancel₀ hnorm.ne']
  · intro z hz
    rw [h3_laplace_smul, he z hz, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end Kontorovich.ApollonianLocalGlobal
