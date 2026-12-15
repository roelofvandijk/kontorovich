module

public import Kontorovich.ApollonianLocalGlobal.GapGroundEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! Cancellation of the ground-state flux for test functions supported in the upper half-space. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped BigOperators ContDiff

private theorem bkH3_contDiff_of_tsupport {g : BKH3Coordinates → ℝ}
    (hg : ContDiffOn ℝ ∞ g bkH3) (hs : tsupport g ⊆ bkH3) : ContDiff ℝ ∞ g := by
  refine contDiff_iff_contDiffAt.mpr fun z => ?_
  by_cases hz : z ∈ bkH3
  · exact hg.contDiffAt (bkH3_isOpen.mem_nhds hz)
  · have hn : z ∉ tsupport g := fun hz' => hz (hs hz')
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- The weighted coordinate flux integrates to zero on the upper half-space
when the multiplier has compact support there. -/
private theorem bkH3_integral_ground_flux {φ u : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ bkH3) (j : Fin 3) :
    IntegrableOn (bkH3Partial j (bkH3GroundFlux φ u j)) bkH3 ∧
      (∫ z in bkH3, bkH3Partial j (bkH3GroundFlux φ u j) z) = 0 := by
  let g := bkH3GroundFlux φ u j
  have hg : ContDiffOn ℝ ∞ g bkH3 := by
    unfold g bkH3GroundFlux
    exact (((hu.pow 2).mul hφ).mul (bkH3_contDiffOn_partial j hφ)).div contDiffOn_snd
      (fun z hz => ne_of_gt hz)
  have hgs : tsupport g ⊆ tsupport u := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    have hu0 : u z = 0 := Function.notMem_support.mp fun h => hn (subset_closure h)
    exact hz (by simp [g, bkH3GroundFlux, hu0])
  have hg' := bkH3_contDiff_of_tsupport hg (hgs.trans hus)
  have hgc : HasCompactSupport g := huc.of_isClosed_subset (isClosed_tsupport _) hgs
  have hi : Integrable (fun z => fderiv ℝ g z (bkH3Basis j)) := by
    exact ((hg'.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) (bkH3Basis j))
  change IntegrableOn (fun z => fderiv ℝ g z (bkH3Basis j)) bkH3 ∧
    (∫ z in bkH3, fderiv ℝ g z (bkH3Basis j)) = 0
  refine ⟨hi.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod.instIsAddHaarMeasure _ _
    have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (f := fun _ : BKH3Coordinates => (1 : ℝ)) (g := g)
      (v := bkH3Basis j)
      (by simp) (by simpa only [one_smul] using hi)
      (by simpa only [one_smul] using hg'.continuous.integrable_of_hasCompactSupport hgc)
      (fun _ _ => differentiableAt_const _) (fun _ _ => (hg'.differentiable (by simp)).differentiableAt)
    simpa using h
  · intro z hz
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := g) (fun h => hz (hus (hgs h)))]
    rfl

/-- The compact-test-function ground-state identity on the chart. -/
theorem bkH3_ground_energy_compact {φ u : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ bkH3)
    {e : ℝ} (he : ∀ z ∈ bkH3, bkH3Laplace φ z = e * φ z) :
    (∫ z in bkH3, bkH3EnergyDensity (fun w => φ w * u w) z) -
      e * bkH3ScalarProduct bkH3 (fun w => φ w * u w) (fun w => φ w * u w) =
        ∫ z in bkH3, φ z ^ 2 * bkH3EnergyDensity u z := by
  classical
  let w := fun z => φ z ^ 2 * bkH3EnergyDensity u z
  let m := fun z : BKH3Coordinates => (φ z * u z) * (φ z * u z) / z.2 ^ 3
  let d := fun j z => bkH3Partial j (bkH3GroundFlux φ u j) z
  have hInt (g : BKH3Coordinates → ℝ) (hg : ContDiffOn ℝ ∞ g bkH3)
      (hgs : Function.support g ⊆ tsupport u) : IntegrableOn g bkH3 := by
    have hs : tsupport g ⊆ tsupport u := closure_minimal hgs (isClosed_tsupport _)
    have hc : HasCompactSupport g := huc.of_isClosed_subset (isClosed_tsupport _) hs
    have hgc := (bkH3_contDiff_of_tsupport hg (hs.trans hus)).continuous
    exact (hgc.integrable_of_hasCompactSupport hc).integrableOn
  have hw : IntegrableOn w bkH3 := by
    apply hInt
    · unfold w bkH3EnergyDensity
      refine (hφ.pow 2).mul (?_)
      exact (ContDiffOn.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
        (bkH3_contDiffOn_partial j hu).pow 2).div contDiffOn_snd (fun z hz => ne_of_gt hz)
    · intro z hz
      by_contra hn
      have hzero (j : Fin 3) : bkH3Partial j u z = 0 := by
        unfold bkH3Partial
        rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hn]
        rfl
      exact hz (by simp [w, bkH3EnergyDensity, hzero])
  have hm : IntegrableOn m bkH3 := by
    apply hInt
    · unfold m
      exact ((hφ.mul hu).mul (hφ.mul hu)).div (contDiffOn_snd.pow 3)
        (fun z hz => pow_ne_zero 3 (ne_of_gt hz))
    · intro z hz
      by_contra hn
      have hu0 : u z = 0 := Function.notMem_support.mp fun h => hn (subset_closure h)
      exact hz (by simp [m, hu0])
  have hd (j : Fin 3) : IntegrableOn (d j) bkH3 ∧ (∫ z in bkH3, d j z) = 0 :=
    bkH3_integral_ground_flux hφ hu huc hus j
  have hdi : IntegrableOn (fun z => ∑ j, d j z) bkH3 :=
    integrable_finsetSum _ fun j _ => (hd j).1
  have hd0 : (∫ z in bkH3, ∑ j, d j z) = 0 := by
    rw [integral_finsetSum _ (fun j _ => (hd j).1)]
    simp only [(hd _).2, Finset.sum_const_zero]
  have hid : Set.EqOn (bkH3EnergyDensity (fun z => φ z * u z))
      (fun z => w z + e * m z + ∑ j, d j z) bkH3 := by
    intro z hz
    rw [bkH3_ground_energy_density hφ hu hz, he z hz]
    dsimp only [d, w, m]
    ring
  have hmc : IntegrableOn (fun z => e * m z) bkH3 := hm.const_mul e
  have hwm : IntegrableOn (fun z => w z + e * m z) bkH3 := hw.add hmc
  change _ - e * (∫ z in bkH3, m z) = ∫ z in bkH3, w z
  rw [setIntegral_congr_fun bkH3_isOpen.measurableSet hid,
    integral_add hwm hdi, integral_add hw hmc, integral_const_mul, hd0]
  ring

end Kontorovich.ApollonianLocalGlobal
