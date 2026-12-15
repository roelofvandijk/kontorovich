module
public import Kontorovich.ApollonianLocalGlobal.H3NorthStrip
public import Kontorovich.ApollonianLocalGlobal.H3CuspIntegral
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith

/-! Sullivan §5 at the Appendix A cusp fixed by the translation by four.
The bounded transverse coordinate comes from the angular orbit. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Filter Set
open scoped Topology

theorem h3_north_support (A : BisectorCartan) {δ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 0 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hdiv : ¬ Summable (fun g : bkAppendixH3Subgroup 1 => Real.exp (-δ * A.radial g.val)))
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1) :
    ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ 2 := by
  subst δ
  let G := bkAppendixH3Subgroup 1
  let d := bisectorCriticalExponent G A
  let _ := boundary_orbit_countable G A (spin_height_finite 1)
  let μ : ProbabilityMeasure BisectorSphere := ⟨ν, inferInstance⟩
  have ht := (boundary_angular_tendsto_iff G A hp μ (𝓝[>] d) le_rfl).mpr hμ
  have hs : ν.support ⊆ boundaryAngularLimitSet G A :=
    boundary_mapClusterPt_supported G A (spin_height_finite 1) hp hdiv μ ht.mapClusterPt
  have hm : Measurable psL2BoundaryPlane := by unfold psL2BoundaryPlane; fun_prop
  unfold psL2CuspMeasure
  refine (ae_map_iff hm.aemeasurable (measurableSet_le
  (Measurable.fun_comp (Continuous.measurable (Continuous.abs continuous_id')) (Measurable.snd measurable_id'))
  measurable_const)).mpr ?_
  apply withDensity_absolutelyContinuous _ _ |>.ae_le
  filter_upwards [Measure.support_mem_ae, hn] with v hv h
  obtain ⟨a,b⟩ := h3_limit_strip A v (hs hv)
  change |v.val 1 / (1 - v.val 2)| ≤ 2
  rw [abs_of_nonneg (div_nonneg a (sub_nonneg.mpr h.le))]
  exact (div_le_iff₀ (sub_pos.mpr h)).mpr b

theorem h3_north_finite {δ : ℝ} (hd : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (hb : ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ 2) :
    IsFiniteMeasure ((psL2CuspMeasure δ ν).restrict {x | ⌊x.1 / 4⌋ = 0}) := by
  refine ps_cusp_slice_finite hd ν hn _ (B := 20) (by norm_num) ?_
  have hm : MeasurableSet {x : ℝ × ℝ | ⌊x.1 / 4⌋ = 0} :=
    (measurable_fst.div_const 4).floor (measurableSet_singleton _)
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hb] with x hx hy
  obtain ⟨a,b⟩ := Int.floor_eq_zero_iff.mp (show ⌊x.1 / 4⌋ = 0 from hx)
  obtain ⟨c,d⟩ := abs_le.mp hy
  nlinarith [show 0 ≤ x.1 by linarith, show x.1 < 4 by linarith]

theorem h3_north_split (μ : Measure (ℝ × ℝ))
    (ht : ∀ n : ℤ, Measure.map (fun x => x + ((n : ℝ)*4,0)) μ = μ) :
    μ = Measure.sum (fun n : ℤ => Measure.map (fun x => x + ((n : ℝ)*4,0))
      (μ.restrict {x | ⌊x.1 / 4⌋ = 0})) := by
  refine ps_cusp_split μ (fun x => ⌊x.1 / 4⌋) (fun n => ((n : ℝ)*4,0))
    (fun i => (measurable_fst.div_const 4).floor (measurableSet_singleton i)) ?_ ht
  intro x i
  change ⌊(x.1 + (i : ℝ) * 4) / 4⌋ = _
  rw [add_div, mul_div_cancel_right₀ _ (by norm_num : (4:ℝ) ≠ 0), Int.floor_add_intCast]

end Kontorovich.ApollonianLocalGlobal
