module
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Ultrafilter

noncomputable section
public section
open Filter MeasureTheory
open scoped ENNReal Topology
namespace Kontorovich.ApollonianLocalGlobal

/-- The angular orbital measure at a parameter above the critical exponent. -/
private def boundaryAngularMeasure (Γ : Subgroup BisectorSL2) (A : BisectorCartan) (s : ℝ) :
    Measure BisectorSphere :=
  Measure.sum fun g : Γ =>
    ENNReal.ofReal (Real.exp (-s * A.radial g.val) /
      (∑' u : Γ, Real.exp (-s * A.radial u.val))) • Measure.dirac (A.left g.val)

/-- The orbital weights normalize to a probability above the critical exponent. -/
private theorem boundary_angular_probability
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) {s : ℝ} (hs : bisectorCriticalExponent Γ A < s) :
    IsProbabilityMeasure (boundaryAngularMeasure Γ A s) := by
  let w (g : Γ) := Real.exp (-s * A.radial g.val)
  have hw : Summable w := boundary_series_summable Γ A hδ hs
  have hw₀ (g : Γ) : 0 < w g := Real.exp_pos _
  let W := ∑' g : Γ, w g
  have hW : 0 < W := by
    calc
      0 < w 1 := hw₀ _
      _ ≤ W := by
        simpa using hw.sum_le_tsum {1} (fun g _ => (hw₀ g).le)
  constructor
  unfold boundaryAngularMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  change (∑' g : Γ, ENNReal.ofReal (w g / W)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => div_nonneg (hw₀ g).le hW.le)
    (hw.div_const W), tsum_div_const]
  change ENNReal.ofReal (W / W) = 1
  simp [hW.ne']

/-- Testing the angular measure reproduces the normalized series in the
definition of `bisectorPattersonSullivan`. -/
private theorem boundary_angular_integral
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan) [Countable Γ] {s : ℝ}
    (f : C(BisectorSphere, ℝ)) :
    (∫ x, f x ∂boundaryAngularMeasure Γ A s) =
      (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val)) := by
  let w (g : Γ) := Real.exp (-s * A.radial g.val)
  let W := ∑' g : Γ, w g
  have hW : 0 ≤ W := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hw (g : Γ) : 0 ≤ w g / W := div_nonneg (Real.exp_pos _).le hW
  rw [boundaryAngularMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), ← tsum_div_const]
  apply tsum_congr
  intro g
  change (ENNReal.ofReal (w g / W)).toReal • f (A.left g.val) = (w g * f (A.left g.val)) / W
  rw [ENNReal.toReal_ofReal (hw g), smul_eq_mul, div_mul_eq_mul_div]

/-- The value at or below the critical exponent is immaterial for the
right-sided weak limit. Use an orbital probability one unit above it. -/
def boundaryAngularProbability (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) (s : ℝ) : ProbabilityMeasure BisectorSphere :=
  if hs : bisectorCriticalExponent Γ A < s then
    ⟨boundaryAngularMeasure Γ A s, boundary_angular_probability Γ A hδ hs⟩
  else
    ⟨boundaryAngularMeasure Γ A (bisectorCriticalExponent Γ A + 1),
      boundary_angular_probability Γ A hδ (lt_add_one _)⟩

/-- The full right-sided orbital family has at least one weak cluster
probability on the compact angular sphere. -/
private theorem boundary_angular_cluster
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) :
    ∃ ν : ProbabilityMeasure BisectorSphere,
      MapClusterPt ν (nhdsWithin (bisectorCriticalExponent Γ A)
        (Set.Ioi (bisectorCriticalExponent Γ A))) (boundaryAngularProbability Γ A hδ) := by
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt
    (f := nhdsWithin (bisectorCriticalExponent Γ A) (Set.Ioi (bisectorCriticalExponent Γ A)))
    (u := boundaryAngularProbability Γ A hδ) (by simp)
  exact ⟨ν, hν⟩

/-- Weak convergence on any finer filter is precisely convergence of
the angular sums against each continuous test. -/
theorem boundary_angular_tendsto_iff
    (Γ : Subgroup BisectorSL2) [Countable Γ] (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) (ν : ProbabilityMeasure BisectorSphere)
    (L : Filter ℝ)
    (hL : L ≤ nhdsWithin (bisectorCriticalExponent Γ A)
      (Set.Ioi (bisectorCriticalExponent Γ A))) :
    Tendsto (boundaryAngularProbability Γ A hδ) L (𝓝 ν) ↔
      ∀ f : C(BisectorSphere, ℝ), Tendsto
        (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
          (∑' g : Γ, Real.exp (-s * A.radial g.val))) L
        (𝓝 (∫ x, f x ∂(ν : Measure BisectorSphere))) := by
  let δ := bisectorCriticalExponent Γ A
  have ht (f : C(BisectorSphere, ℝ)) :
      (fun s => ∫ x, f x ∂((boundaryAngularProbability Γ A hδ s : ProbabilityMeasure
        BisectorSphere) : Measure BisectorSphere)) =ᶠ[L]
      (fun s => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val))) := by
    have hsL : ∀ᶠ s in L, s ∈ Set.Ioi δ := hL self_mem_nhdsWithin
    filter_upwards [hsL] with s hs
    simpa [boundaryAngularProbability, show bisectorCriticalExponent Γ A < s from hs] using
      (boundary_angular_integral Γ A (s := s) f)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f
    exact (h (BoundedContinuousFunction.mkOfCompact f)).congr' (ht f)
  · intro h f
    exact (h f.toContinuousMap).congr' (ht f.toContinuousMap).symm

/-- Weak compactness supplies a single nontrivial finer filter on which all
the normalized angular tests have limits against the same probability. -/
theorem boundary_angular_finer_filter
    (Γ : Subgroup BisectorSL2) [Countable Γ] (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) :
    ∃ (L : Filter ℝ) (ν : ProbabilityMeasure BisectorSphere),
      L.NeBot ∧ L ≤ nhdsWithin (bisectorCriticalExponent Γ A)
        (Set.Ioi (bisectorCriticalExponent Γ A)) ∧
      ∀ f : C(BisectorSphere, ℝ), Tendsto
        (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
          (∑' g : Γ, Real.exp (-s * A.radial g.val))) L
        (𝓝 (∫ x, f x ∂(ν : Measure BisectorSphere))) := by
  obtain ⟨ν, hν⟩ := boundary_angular_cluster Γ A hδ
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have hbot : (U : Filter ℝ).NeBot := inferInstance
  exact ⟨U, ν, hbot, hU, (boundary_angular_tendsto_iff Γ A hδ ν U hU).mp ht⟩

/-- Identification of all weak cluster probabilities gives the full
right-sided Patterson–Sullivan limit in the original angular interface. -/
theorem boundary_ps_of_unique_cluster
    (Γ : Subgroup BisectorSL2) [Countable Γ] (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A) (ν : ProbabilityMeasure BisectorSphere)
    (huniq : ∀ μ : ProbabilityMeasure BisectorSphere,
      MapClusterPt μ (nhdsWithin (bisectorCriticalExponent Γ A)
        (Set.Ioi (bisectorCriticalExponent Γ A))) (boundaryAngularProbability Γ A hδ) →
        μ = ν) :
    bisectorPattersonSullivan Γ A (bisectorCriticalExponent Γ A) ν :=
  (boundary_angular_tendsto_iff Γ A hδ ν _ le_rfl).mp
    (tendsto_nhds_of_unique_mapClusterPt huniq)

end Kontorovich.ApollonianLocalGlobal
