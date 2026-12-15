module

public import Kontorovich.ApollonianLocalGlobal.RayleighTransfer
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-! The spectral-window and smooth-core steps in the scalar Rayleigh
argument of `SphericalExclusion.lean`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff ENNReal Topology
open Filter MeasureTheory

/-- Positive spectral mass in the window about `λ` gives a strict
first-moment bound with room for approximation in the form core. -/
theorem bk_rayleigh_spectral_window_moment (ν : Measure ℝ) [IsFiniteMeasure ν]
    (L ε : ℝ) (hε : 0 < ε)
    (hs : ∀ U : Set ℝ, IsOpen U → L ∈ U → ν U ≠ 0) :
    let W := Set.Ioo (L - ε/2) (L + ε/2)
    IntegrableOn (fun x : ℝ => x) W ν ∧
      (∫ x in W, x ∂ν) < (L + ε) * (ν W).toReal := by
  intro W
  have hm : MeasurableSet W := measurableSet_Ioo
  have hpos : 0 < (ν W).toReal := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    exact hs W isOpen_Ioo ⟨by linarith, by linarith⟩
  have hi : IntegrableOn (fun x : ℝ => x) W ν :=
    (continuous_id.continuousOn.integrableOn_compact (μ := ν) isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  refine ⟨hi, ?_⟩
  have hle : (∫ x in W, x ∂ν) ≤ ∫ _ in W, L + ε/2 ∂ν := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [ae_restrict_mem hm] with x hx using (show x < L + ε/2 from hx.2).le
  calc
    _ ≤ (L + ε/2) * (ν W).toReal := hle.trans_eq (by
      simp [Measure.real_def, Measure.restrict_apply, smul_eq_mul, mul_comm])
    _ < (L + ε) * (ν W).toReal := mul_lt_mul_of_pos_right (by linarith) hpos

/-- Smooth form-core approximation of the spectral packet gives the
scalar test with energy at most `λ + ε`. The two limits are the mass
and the first moment of its scalar spectral measure. -/
theorem bk_rayleigh_of_spectral_core
    (q : ℕ) (D : Set BKH3Coordinates)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (L ε : ℝ) (hε : 0 < ε)
    (hs : ∀ U : Set ℝ, IsOpen U → L ∈ U → ν U ≠ 0)
    (v : ℕ → V) (f : ℕ → BKH3Coordinates → ℂ) (e : ℕ → BKSpinGroup → ℝ)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) bkH3)
    (hinv : ∀ n (γ : bkAppendixH3Subgroup q) z, z ∈ bkH3 → f n (bkH3Act γ z) = f n z)
    (hrep : ∀ n, model.rep (model.embed (v n)) =ᵐ[model.μ.restrict model.F]
      fun a => f n (spinFoot a))
    (he : ∀ n, e n =ᵐ[model.μ.restrict model.F]
      fun a => (spinFoot a).2^3 * bkH3ComplexEnergyDensity (f n) (spinFoot a))
    (hEi : ∀ n, Integrable (e n) (model.μ.restrict model.F))
    (hmass : Tendsto (fun n => ‖v n‖^2) atTop (𝓝 (ν (Set.Ioo (L - ε/2) (L + ε/2))).toReal))
    (henergy : Tendsto (fun n => ∫ a, e n a ∂(model.μ.restrict model.F)) atTop
      (𝓝 (∫ x in Set.Ioo (L - ε/2) (L + ε/2), x ∂ν))) :
    ∃ F : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ F bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) F ∧
      IntegrableOn (fun z => F z * F z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity F) D ∧
      bkH3ScalarProduct D F φ = 0 ∧ bkH3ScalarProduct D F F = 1 ∧
      (∫ z in D, bkH3EnergyDensity F z) ≤ L + ε := by
  have hstrict := (bk_rayleigh_spectral_window_moment ν L ε hε hs).2
  have hright : Tendsto (fun n => (L+ε) * ‖v n‖^2) atTop
      (𝓝 ((L+ε) * (ν (Set.Ioo (L - ε/2) (L + ε/2))).toReal)) :=
    tendsto_const_nhds.mul hmass
  obtain ⟨n, hn⟩ := (henergy.eventually_lt hright hstrict).exists
  obtain ⟨c, hc, hct, hm⟩ := model.scalar_measure
  refine bk_rayleigh_of_model_complex_family q D φ hφ ρ model c hc hct hm (L+ε)
    (fun _ : Fin 1 => v n) (fun _ => f n) (fun _ => hf n) (fun _ => hinv n)
    (fun _ => hrep n) (fun _ => e n) (fun _ => he n) (fun _ => hEi n) ?_
  simpa only [Fin.sum_univ_one] using hn

end Kontorovich.ApollonianLocalGlobal
