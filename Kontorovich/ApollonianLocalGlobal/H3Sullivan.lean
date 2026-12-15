module
public import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
import Kontorovich.ApollonianLocalGlobal.H3Jacobian
import Kontorovich.ApollonianLocalGlobal.H3CoverTransfer
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

public import Kontorovich.ApollonianLocalGlobal.PSL2Normal
public import Kontorovich.ApollonianLocalGlobal.PSL2Sullivan
public import Kontorovich.ApollonianLocalGlobal.H3EndChart
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped ENNReal

/-- The two principal curvatures bound the normal area factor. The supporting
normal controls the same Poisson integral at the foot of the normal ray. -/
theorem ps_l2_normal_chart (E : H3EndChart) {δ : ℝ} (hd : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (q : E.X → BKH3Coordinates) (W : E.X → BisectorMatrix)
    (hbase : Integrable (fun x => psPoissonIntegral δ ν (q x) ^ 2) E.μ)
    (K : ℝ)
    (hn : ∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
      0 ≤ z.2 ∧ E.point z ∈ bkH3 ∧ q z.1 ∈ bkH3 ∧
      h3Chart (E.point z) = (Real.cosh z.2 : ℂ) • h3Chart (q z.1) +
        (Real.sinh z.2 : ℂ) • W z.1 ∧
      (∀ᵐ v : BisectorSphere ∂ν, 0 ≤ psL2NormalPair (W z.1) (spinLine v)) ∧
      ∃ k l : ℝ, 0 ≤ k ∧ 0 ≤ l ∧ k ≤ K ∧ l ≤ K ∧
        (E.jac z : ℝ) = (Real.cosh z.2 + k * Real.sinh z.2) *
          (Real.cosh z.2 + l * Real.sinh z.2)) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      E.region := by
  let A (x : E.X) := (2 : ℝ) ^ δ * psPoissonIntegral δ ν (q x)
  have ha : Integrable (fun x => A x ^ 2) E.μ := by
    simpa only [A, mul_pow] using hbase.const_mul (((2 : ℝ)^δ)^2)
  refine ps_l2_sullivan_chart E.μ E.measurable E.inside (ps_poisson_measurable δ ν)
    E.point_measurable E.jac_measurable E.volume_eq ha (sq_nonneg (1 + K))
    (a := -δ) (b := 2) (by linarith) ?_ ?_
  · filter_upwards [hn] with z hz
    obtain ⟨ht,hp,hq,he,hs,_⟩ := hz
    have h := ps_l2_from_supporting_normal (zero_lt_one.trans hd).le ht ν hp hq (W z.1) he hs
    rw [abs_of_pos (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) hp)]
    refine h.trans ?_
    unfold A
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  · filter_upwards [hn] with z hz
    obtain ⟨ht,_,_,_,_,k,l,hk,hl,hk',hl',he⟩ := hz
    rw [he]
    exact ps_l2_normal_area_bound ht hk hl hk' hl'

/-- The cusp part of the same volume computation. For ranks one and two
the integrated exponent is r − 2δ. -/
theorem ps_l2_cusp_chart (E : H3EndChart) {δ r : ℝ} (hd : 1 < δ) (hr : r ≤ 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (A : E.X → ℝ) (ha : Integrable (fun x => A x ^ 2) E.μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
      |psPoissonIntegral δ ν (E.point z)| ≤ |A z.1| * Real.exp ((r - δ) * z.2))
    (hj : ∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
      (E.jac z : ℝ) ≤ C * Real.exp (-r * z.2)) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      E.region := by
  exact ps_l2_sullivan_chart E.μ E.measurable E.inside (ps_poisson_measurable δ ν)
    E.point_measurable E.jac_measurable E.volume_eq ha hC (a := r - δ) (b := -r)
    (by linarith) hu hj

/-- Sullivan §5 applied to the orbital probability in BK (4.3).
The chart construction is explicit in the hypotheses. The test domain is
arbitrary and no disjointness among the covering charts is required. -/
theorem ps_l2_of_sullivan_cover (Γ : Subgroup BKH3Spin) (A : BisectorCartan)
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ : ℝ} (hδ : δ = bisectorCriticalExponent Γ A) (hd : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hν : bisectorPattersonSullivan Γ A δ ν)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val)))
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hH : K ⊆ bkH3)
    {ι : Type} [Finite ι] (charts : ι → H3EndChart)
    (hcov : ∀ z ∈ bkH3, ∃ g : Γ, bkH3Act g.val z ∈ K ∪ ⋃ i, (charts i).region)
    (ends : ∀ i, let E := charts i
      (∃ (r : ℝ) (A : E.X → ℝ) (C : ℝ), r ≤ 2 ∧
        Integrable (fun x => A x ^ 2) E.μ ∧ 0 ≤ C ∧
        (∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
          |psPoissonIntegral δ ν (E.point z)| ≤ |A z.1| * Real.exp ((r - δ) * z.2)) ∧
        (∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
          (E.jac z : ℝ) ≤ C * Real.exp (-r * z.2))) ∨
      (∃ (q : E.X → BKH3Coordinates) (W : E.X → BisectorMatrix) (B : ℝ),
        Integrable (fun x => psPoissonIntegral δ ν (q x) ^ 2) E.μ ∧
        ∀ᵐ z ∂E.μ.prod (volume.restrict (Ioi (0 : ℝ))),
          0 ≤ z.2 ∧ E.point z ∈ bkH3 ∧ q z.1 ∈ bkH3 ∧
          h3Chart (E.point z) = (Real.cosh z.2 : ℂ) • h3Chart (q z.1) +
            (Real.sinh z.2 : ℂ) • W z.1 ∧
          (∀ᵐ v : BisectorSphere ∂ν, 0 ≤ psL2NormalPair (W z.1) (spinLine v)) ∧
          ∃ k l : ℝ, 0 ≤ k ∧ 0 ≤ l ∧ k ≤ B ∧ l ≤ B ∧
            (E.jac z : ℝ) = (Real.cosh z.2 + k * Real.sinh z.2) *
              (Real.cosh z.2 + l * Real.sinh z.2))) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) D := by
  let _ := boundary_orbit_countable Γ A hfinite
  have hi := ps_invariant_of_orbital_limit Γ A hfinite hδ (zero_lt_one.trans hd) hdiv
    le_rfl hν
  have hm := hK.measurableSet.union (MeasurableSet.iUnion fun i => (charts i).measurable)
  refine h3_integrable_of_cover hD hm hcov (ps_poisson_integral_smooth δ ν).continuousOn hi
    bkH3Act_differentiable bkH3Act_abs_det ?_
  refine (ps_l2_compact (ps_poisson_integral_smooth δ ν).continuousOn hK hH).union
    (integrableOn_finite_iUnion.mpr ?_)
  intro i
  rcases ends i with ⟨r,A,C,hr,ha,hC,hu,hj⟩ | ⟨q,W,B,hq,hn⟩
  · exact ps_l2_cusp_chart _ hd hr ν A ha hC hu hj
  · exact ps_l2_normal_chart _ hd ν q W hq B hn

end Kontorovich.ApollonianLocalGlobal
