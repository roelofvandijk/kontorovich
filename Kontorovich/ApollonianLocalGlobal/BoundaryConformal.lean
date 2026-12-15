module

public import Kontorovich.ApollonianLocalGlobal.BoundaryProjector
public import Kontorovich.ApollonianLocalGlobal.BoundaryWeight
public import Kontorovich.ApollonianLocalGlobal.BoundaryProbability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.OrbitAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Ultrafilter

/-! BK (4.3), Patterson [38], Sullivan [47]. The Poisson multiplier arises
from left reindexing of the orbital sums at the critical exponent. -/
noncomputable section
public section
open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology BoundedContinuousFunction

namespace Kontorovich.ApollonianLocalGlobal

/-- The boundary conformal transformation written against bounded continuous
tests on the rank-one projector model. -/
@[expose] def boundaryAngularConformal (Γ : Subgroup BisectorSL2) (δ : ℝ)
    (ν : Measure BisectorSphere) : Prop :=
  ∀ (u : Γ) (f : BisectorMatrix →ᵇ ℝ),
    (∫ z, f (boundaryProjectorAction u.val (spinLine z)) ∂ν) =
      ∫ z, psKernel δ (boundaryShiftPoint u.val) z.val * f (spinLine z) ∂ν

private theorem boundary_projector_line_continuous (u : BisectorSL2) :
    Continuous (fun z : BisectorSphere => boundaryProjectorAction u (spinLine z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (boundary_projector_action_continuousAt_line u z).comp
    boundary_spinLine_continuous.continuousAt

private theorem boundary_normalized_difference
    {ι : Type*} {L : Filter ℝ} (w f g : ℝ → ι → ℝ)
    (hf : ∀ᶠ s in L, Summable (fun i => w s i * f s i))
    (hg : ∀ᶠ s in L, Summable (fun i => w s i * g s i))
    (he : Tendsto (fun s => (∑' i, w s i * (f s i - g s i)) / (∑' i, w s i)) L (𝓝 0)) :
    Tendsto (fun s => (∑' i, w s i * f s i) / (∑' i, w s i) -
      (∑' i, w s i * g s i) / (∑' i, w s i)) L (𝓝 0) := by
  apply he.congr'
  filter_upwards [hf, hg] with s hfs hgs
  have hj : (∑' i, w s i * (f s i - g s i)) =
      (∑' i, w s i * f s i) - (∑' i, w s i * g s i) := by
    rw [← hfs.tsum_sub hgs]
    exact tsum_congr fun _ => mul_sub _ _ _
  rw [hj, sub_div]

private theorem boundary_weighted_test_summable
    {ι X : Type*} [TopologicalSpace X] {w : ι → ℝ} (hw : Summable w) (hw₀ : ∀ i, 0 ≤ w i)
    (f : X →ᵇ ℝ) (P : ι → X) : Summable (fun i => w i * f (P i)) := by
  apply (hw.mul_right ‖f‖).of_norm_bounded
  intro i
  rw [norm_mul, Real.norm_eq_abs (w i), abs_of_nonneg (hw₀ i)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hw₀ i)

/-- Every weak angular cluster of the unweighted Patterson orbital
probabilities obeys the conformal transformation on projectors. -/
theorem boundary_cluster_conformal_integral
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ =>
      Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)))
    {L : Filter ℝ} [L.NeBot]
    (hL : L ≤ nhdsWithin (bisectorCriticalExponent Γ A) (Set.Ioi (bisectorCriticalExponent Γ A)))
    (ν : Measure BisectorSphere)
    (hlim : ∀ f : C(BisectorSphere, ℝ), Tendsto
      (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val))) L (𝓝 (∫ x, f x ∂ν)))
    (u : Γ) (f : BisectorMatrix →ᵇ ℝ) :
    (∫ z, f (boundaryProjectorAction u.val (spinLine z)) ∂ν) =
      ∫ z, psKernel (bisectorCriticalExponent Γ A) (boundaryShiftPoint u.val) z.val *
        f (spinLine z) ∂ν := by
  let δ := bisectorCriticalExponent Γ A
  let w (s : ℝ) (g : Γ) := Real.exp (-s * A.radial g.val)
  let a (z : BisectorSphere) := boundaryProjectorAction u.val (spinLine z)
  let p := boundaryShiftPoint u.val
  have hp : p ∈ bkH3 := bkH3Act_mem u.val (show (0, 1) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  let K (z : BisectorSphere) := psKernel δ p z.val
  let F : C(BisectorSphere, ℝ) := ⟨fun z => f (a z),
    f.continuous.comp (boundary_projector_line_continuous _)⟩
  let G : C(BisectorSphere, ℝ) := ⟨fun z => K z * f (spinLine z),
    (boundary_poisson_continuous δ p hp).mul (f.continuous.comp boundary_spinLine_continuous)⟩
  let f₁ (g : Γ) := F (A.left g.val)
  let v (g : Γ) := f (spinLine (A.left g.val))
  let f₂ (g : Γ) := v (u * g)
  let f₃ (s : ℝ) (g : Γ) := boundaryShiftRatio A u.val g.val ^ (-s) * v g
  let f₄ (g : Γ) := G (A.left g.val)
  let avg (j : ℝ → Γ → ℝ) (s : ℝ) := (∑' g, w s g * j s g) / (∑' g, w s g)
  have he : ∀ᶠ s in L, δ < s := hL self_mem_nhdsWithin
  have hsw : ∀ᶠ s in L, Summable (w s) := he.mono fun _ hs => boundary_series_summable Γ A hδ hs
  have hw (s : ℝ) (g : Γ) : 0 ≤ w s g := (Real.exp_pos _).le
  have hmw : ∀ᶠ s in L, ∀ g, 0 ≤ w s g ∧ w s g ≤ 1 := by
    filter_upwards [he] with s hs g
    refine ⟨hw s g, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ, hs]) (A.radial_nonneg _)
  have hZ := (boundary_series_tendsto_atTop Γ A hδ hdiv).mono_left hL
  have hs : Tendsto id L (𝓝 δ) := tendsto_id.mono_left (hL.trans nhdsWithin_le_nhds)
  have hs₁ : ∀ᶠ s in L, Summable (fun g => w s g * f₁ g) := hsw.mono fun s h =>
    boundary_weighted_test_summable h (hw s) (BoundedContinuousFunction.mkOfCompact F)
      (fun g => A.left g.val)
  have hs₂ : ∀ᶠ s in L, Summable (fun g => w s g * f₂ g) := hsw.mono fun s h =>
    boundary_weighted_test_summable h (hw s) f (fun g => spinLine (A.left (u * g).val))
  have hs₄ : ∀ᶠ s in L, Summable (fun g => w s g * f₄ g) := hsw.mono fun s h =>
    boundary_weighted_test_summable h (hw s) (BoundedContinuousFunction.mkOfCompact G)
      (fun g => A.left g.val)
  have hrew (s : ℝ) (g : Γ) : w s g * f₃ s g = w s (u⁻¹ * g) * f₂ (u⁻¹ * g) := by
    unfold f₂ f₃
    rw [mul_inv_cancel_left, ← mul_assoc, boundaryShiftRatio, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    dsimp [w]
    ring
  have hs₃ : ∀ᶠ s in L, Summable (fun g => w s g * f₃ s g) := by
    filter_upwards [hs₂] with s h
    exact (h.comp_injective (Equiv.mulLeft u⁻¹).injective).congr (fun g => (hrew s g).symm)
  have hl : Tendsto (fun g : Γ => f₁ g - f₂ g) cofinite (𝓝 0) := by
    have H := boundary_uniform_distance_limit
      (isCompact_range (boundary_projector_line_continuous u.val)) f
      (fun _ _ => f.continuous.continuousAt) (fun g : Γ => a (A.left g.val))
      (fun g : Γ => spinLine (A.left (u * g).val)) (fun g => ⟨A.left g.val, rfl⟩)
      (boundary_projector_transport_error Γ A hfin u)
    apply squeeze_zero_norm' _ H
    exact .of_forall fun g => by rw [Real.dist_eq, Real.norm_eq_abs]; rfl
  have hr : Tendsto (fun q : ℝ × Γ => f₃ q.1 q.2 - f₄ q.2) (L ×ˢ cofinite) (𝓝 0) := by
    have H := (boundary_poisson_multiplier_limit Γ A hfin u hs).abs.const_mul ‖f‖
    simp only [abs_zero, mul_zero] at H
    apply squeeze_zero_norm' _ H
    refine .of_forall fun q => ?_
    change ‖boundaryShiftRatio A u.val q.2.val ^ (-q.1) * v q.2 -
      K (A.left q.2.val) * v q.2‖ ≤ _
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _) |>.trans_eq (mul_comm _ _)
  have hrB (g : Γ) : ∃ B : ℝ, ∀ᶠ s in L, |f₃ s g - f₄ g| ≤ B := by
    have hb : 0 < boundaryShiftRatio A u.val g.val := Real.exp_pos _
    have hc : Continuous (fun s => f₃ s g - f₄ g) :=
      (((continuous_const.rpow continuous_id.neg (fun _ => Or.inl hb.ne')).mul continuous_const).sub continuous_const)
    let B := |f₃ δ g - f₄ g| + 1
    refine ⟨B, ?_⟩
    exact (((hc.continuousAt.tendsto.comp hs).abs).eventually
      (eventually_lt_nhds (lt_add_one _))).mono fun _ ht => ht.le
  have h₁₂ : Tendsto (fun s => avg (fun _ g => f₁ g) s - avg (fun _ g => f₂ g) s) L (𝓝 0) := by
    apply boundary_normalized_difference w _ _ hs₁ hs₂
    exact orbital_average_error w (fun _ g => f₁ g - f₂ g) hsw hmw hZ
      (fun g => ⟨|f₁ g - f₂ g|, .of_forall fun _ => le_rfl⟩) (hl.comp tendsto_snd)
  have h₃₄ : Tendsto (fun s => avg f₃ s - avg (fun _ g => f₄ g) s) L (𝓝 0) := by
    apply boundary_normalized_difference w _ _ hs₃ hs₄
    exact orbital_average_error w (fun s g => f₃ s g - f₄ g) hsw hmw hZ hrB hr
  have h₂₃ (s : ℝ) : avg (fun _ g => f₂ g) s = avg f₃ s := by
    refine congrArg (fun x : ℝ => x / (∑' g : Γ, w s g)) ?_
    calc
      _ = ∑' g : Γ, w s (u⁻¹ * g) * f₂ (u⁻¹ * g) :=
        ((Equiv.mulLeft u⁻¹).tsum_eq (fun g : Γ => w s g * f₂ g)).symm
      _ = _ := tsum_congr fun g => (hrew s g).symm
  have hzero : Tendsto (fun s => avg (fun _ g => f₁ g) s - avg (fun _ g => f₄ g) s) L (𝓝 0) := by
    have H := h₁₂.add h₃₄
    simp only [add_zero] at H
    refine H.congr fun s => ?_
    rw [h₂₃]
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hlim F).sub (hlim G)) hzero)

/-- Every weak cluster of the original probability-valued family is
conformal in the angular projector model. -/
theorem boundary_mapClusterPt_conformal
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ =>
      Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)))
    (ν : ProbabilityMeasure BisectorSphere)
    (hcluster : MapClusterPt ν (nhdsWithin (bisectorCriticalExponent Γ A)
      (Set.Ioi (bisectorCriticalExponent Γ A))) (boundaryAngularProbability Γ A hδ)) :
    boundaryAngularConformal Γ (bisectorCriticalExponent Γ A) ν := by
  let _ : Countable Γ := boundary_orbit_countable Γ A hfin
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let _ : (U : Filter ℝ).NeBot := inferInstance
  have hlim := (boundary_angular_tendsto_iff Γ A hδ ν U hU).mp ht
  exact boundary_cluster_conformal_integral Γ A hfin hδ hdiv hU ν hlim

/-- Uniqueness among conformal angular cluster probabilities gives the
full Patterson–Sullivan weak limit used in BK (4.3). -/
theorem boundary_ps_of_conformal_cluster_uniqueness
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ =>
      Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)))
    (ν : ProbabilityMeasure BisectorSphere)
    (huniq : ∀ μ : ProbabilityMeasure BisectorSphere,
      MapClusterPt μ (nhdsWithin (bisectorCriticalExponent Γ A)
        (Set.Ioi (bisectorCriticalExponent Γ A))) (boundaryAngularProbability Γ A hδ) →
      boundaryAngularConformal Γ (bisectorCriticalExponent Γ A) μ → μ = ν) :
    bisectorPattersonSullivan Γ A (bisectorCriticalExponent Γ A) ν := by
  let _ : Countable Γ := boundary_orbit_countable Γ A hfin
  apply boundary_ps_of_unique_cluster Γ A hδ ν
  intro μ hμ
  exact huniq μ hμ (boundary_mapClusterPt_conformal Γ A hfin hδ hdiv μ hμ)

/-- The continuous-test transformation is the corresponding equality of
finite Borel measures in the projector compactification. -/
theorem boundary_conformal_map_eq
    {Γ : Subgroup BisectorSL2} {δ : ℝ} {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (u : Γ) :
    let _ : MeasurableSpace BisectorMatrix := borel _
    Measure.map (fun z => boundaryProjectorAction u.val (spinLine z)) ν =
      Measure.map spinLine (ν.withDensity (fun z => ENNReal.ofReal
        (psKernel δ (boundaryShiftPoint u.val) z.val))) := by
  let _ : MeasurableSpace BisectorMatrix := borel _
  let _ : BorelSpace BisectorMatrix := ⟨rfl⟩
  let _ : HasOuterApproxClosed BisectorMatrix := by
    let m : PseudoMetricSpace BisectorMatrix := inferInstance
    let _ : TopologicalSpace.PseudoMetrizableSpace BisectorMatrix :=
      @UniformSpace.pseudoMetrizableSpace BisectorMatrix m.toUniformSpace
        (@EMetric.instIsCountablyGeneratedUniformity BisectorMatrix m.toPseudoEMetricSpace)
    infer_instance
  let p := boundaryShiftPoint u.val
  let K (z : BisectorSphere) := psKernel δ p z.val
  have hp : p ∈ bkH3 := bkH3Act_mem u.val (show (0, 1) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  have hc : Continuous K := boundary_poisson_continuous δ p hp
  have hl (z) : 0 ≤ K z := (Real.exp_pos _).le
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hKB (z : BisectorSphere) : ENNReal.ofReal (K z) ≤ ENNReal.ofReal B := by
    refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ?_)
    simpa only [Real.norm_eq_abs] using hB z (Set.mem_univ _)
  let _ : IsFiniteMeasure (ν.withDensity (fun z => ENNReal.ofReal (K z))) := by
    apply isFiniteMeasure_withDensity
    refine ((lintegral_mono hKB).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  change Measure.map (fun z => boundaryProjectorAction u.val (spinLine z)) ν =
    Measure.map spinLine (ν.withDensity (fun z => ENNReal.ofReal (K z)))
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (boundary_projector_line_continuous u.val).measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_map boundary_spinLine_continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hl _), smul_eq_mul]
  exact hν u f

end Kontorovich.ApollonianLocalGlobal
