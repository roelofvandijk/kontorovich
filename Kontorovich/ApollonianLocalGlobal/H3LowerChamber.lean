module
public import Kontorovich.ApollonianLocalGlobal.H3NorthWalls
import Kontorovich.ApollonianLocalGlobal.H3CoverTransfer
import Kontorovich.ApollonianLocalGlobal.H3Jacobian
import Kontorovich.ApollonianLocalGlobal.ChamberMoves
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Sullivan §5 applied to the six-faced chamber used by BK. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped Matrix

theorem h3_closed_chamber_measurable :
    MeasurableSet {z : BKH3Coordinates | z ∈ bkH3 ∧
      ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0} := by
  have hh : MeasurableSet bkH3 := measurableSet_lt measurable_const measurable_snd
  rw [Set.ofPred_and]
  refine hh.inter ?_
  simp only [Set.ofPred_forall]
  refine chamberFaces.measurableSet_biInter ?_
  intro N _
  apply measurableSet_le _ measurable_const
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h3Chart]
  fun_prop

theorem ps_l2_of_lower_chamber (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (hlow : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      {z : BKH3Coordinates | z ∈ bkH3 ∧ z.2 ≤ 1 ∧
        ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0})
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) D := by
  have hpos := zero_lt_one.trans hp
  have hdv := ps_divergence_of_cap _ A hd hpos hμ hk hcap
  have hi := ps_invariant_of_orbital_limit _ A (spin_height_finite 1) hd hpos hdv le_rfl hμ
  let _ := boundary_orbit_countable _ A (spin_height_finite 1)
  refine h3_integrable_of_cover hD h3_closed_chamber_measurable ?_
    (ps_poisson_integral_smooth δ ν).continuousOn hi bkH3Act_differentiable bkH3Act_abs_det ?_
  · intro z hz
    obtain ⟨g,hg,h⟩ := chamber_cover _ (h3Chart_point hz)
    refine ⟨⟨g,hg⟩,bkH3Act_mem g hz,?_⟩
    change ∀ N ∈ chamberFaces, ((N * h3Chart (bkH3Act g z)).trace).re ≤ 0
    rw [h3Chart_action g hz]
    exact (chamberFaces_closed _ (bisectorHyperbolicAction_point g (h3Chart_point hz)).1).mpr h
  · apply (hlow.union (ps_l2_north_chamber A hd hp ν hμ hk hcap)).mono_set
    intro z hz
    rcases le_or_gt z.2 1 with h | h
    · exact Or.inl ⟨hz.1,h,hz.2⟩
    · exact Or.inr ⟨h,hz.2⟩

end Kontorovich.ApollonianLocalGlobal
