module

public import Kontorovich.ApollonianLocalGlobal.BoundaryProbability
public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.OrbitAverage
public import Mathlib.MeasureTheory.Measure.Support

/-! BK (4.3). Angular neighborhoods with only finitely many orbit visits
have zero mass in all unweighted Patterson cluster probabilities. -/
noncomputable section
public section
open Filter MeasureTheory
open scoped Topology

namespace Kontorovich.ApollonianLocalGlobal

/-- The angular accumulation set of the interior orbit in the closed ball
boundary chart. -/
@[expose] def boundaryAngularLimitSet (Γ : Subgroup BisectorSL2) (A : BisectorCartan) :
    Set BisectorSphere :=
  {z | MapClusterPt z (cofinite : Filter Γ) (fun g : Γ => A.left g.val)}

/-- The probability limit assigns no support to neighborhoods visited by
only finitely many orbital angles. -/
theorem boundary_mapClusterPt_supported
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ =>
      Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)))
    (ν : ProbabilityMeasure BisectorSphere)
    (hcluster : MapClusterPt ν (nhdsWithin (bisectorCriticalExponent Γ A)
      (Set.Ioi (bisectorCriticalExponent Γ A))) (boundaryAngularProbability Γ A hδ)) :
    (ν : Measure BisectorSphere).support ⊆ boundaryAngularLimitSet Γ A := by
  let _ : Countable Γ := boundary_orbit_countable Γ A hfin
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let L : Filter ℝ := U
  let _ : L.NeBot := inferInstanceAs ((U : Filter ℝ).NeBot)
  have hlim := (boundary_angular_tendsto_iff Γ A hδ ν L hU).mp ht
  intro z hz
  by_contra hn
  change ¬ MapClusterPt z (cofinite : Filter Γ) (fun g : Γ => A.left g.val) at hn
  rw [mapClusterPt_iff_frequently] at hn
  push Not at hn
  obtain ⟨V, hV, hvisit⟩ := hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let f : C(BisectorSphere, ℝ) :=
    ⟨fun x => max 0 (r - dist x z), continuous_const.max
      (continuous_const.sub (continuous_id.dist continuous_const))⟩
  have hf0 : (fun g : Γ => f (A.left g.val)) =ᶠ[cofinite] fun _ => 0 := by
    have hmiss : ∀ᶠ g : Γ in cofinite, A.left g.val ∉ V := by
      simpa only [Filter.Frequently, not_not] using hvisit
    filter_upwards [hmiss] with g hg
    change max 0 (r - dist (A.left g.val) z) = 0
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt (fun h => hg (hball h))))
  have hfc : Tendsto (fun g : Γ => f (A.left g.val)) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr' hf0.symm
  let δ := bisectorCriticalExponent Γ A
  let w (s : ℝ) (g : Γ) := Real.exp (-s * A.radial g.val)
  have he : ∀ᶠ s in L, δ < s := hU self_mem_nhdsWithin
  have hw : ∀ᶠ s in L, Summable (w s) := he.mono fun _ hs => boundary_series_summable Γ A hδ hs
  have hmw : ∀ᶠ s in L, ∀ g, 0 ≤ w s g ∧ w s g ≤ 1 := by
    filter_upwards [he] with s hs g
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ, hs]) (A.radial_nonneg _)
  have hZ := (boundary_series_tendsto_atTop Γ A hδ hdiv).mono_left hU
  have hzsum := orbital_average_error w (fun _ g => f (A.left g.val)) hw hmw hZ
    (fun g => ⟨|f (A.left g.val)|, .of_forall fun _ => le_rfl⟩) (hfc.comp tendsto_snd)
  have hint : (∫ x, f x ∂(ν : Measure BisectorSphere)) = 0 :=
    tendsto_nhds_unique (hlim f) hzsum
  have hfi : Integrable f (ν : Measure BisectorSphere) :=
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hfae : f =ᵐ[(ν : Measure BisectorSphere)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => le_max_left _ _) hfi).mp hint
  have hballAe : ∀ᵐ x ∂(ν : Measure BisectorSphere), x ∉ Metric.ball z r := by
    filter_upwards [hfae] with x hx hxmem
    have hp : 0 < f x := (sub_pos.mpr hxmem).trans_le (le_max_right _ _)
    exact hp.ne' hx
  have hball0 : (ν : Measure BisectorSphere) (Metric.ball z r) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hballAe
  exact ((Measure.mem_support_iff_forall z).mp hz _ (Metric.ball_mem_nhds _ hr)).ne' hball0

/-- Given critical divergence, Sullivan uniqueness on the cofinite angular
limit set supplies the full limit in BK (4.3). -/
theorem boundary_ps_of_supported_conformal_uniqueness
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ =>
      Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)))
    (ν : ProbabilityMeasure BisectorSphere)
    (huniq : ∀ μ : ProbabilityMeasure BisectorSphere,
      (μ : Measure BisectorSphere).support ⊆ boundaryAngularLimitSet Γ A →
      boundaryAngularConformal Γ (bisectorCriticalExponent Γ A) μ → μ = ν) :
    bisectorPattersonSullivan Γ A (bisectorCriticalExponent Γ A) ν := by
  apply boundary_ps_of_conformal_cluster_uniqueness Γ A hfin hδ hdiv ν
  intro μ hμ hc
  exact huniq μ (boundary_mapClusterPt_supported Γ A hfin hδ hdiv μ hμ) hc

end Kontorovich.ApollonianLocalGlobal
