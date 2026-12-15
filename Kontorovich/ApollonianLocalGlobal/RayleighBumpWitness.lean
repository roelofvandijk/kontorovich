module

public import Kontorovich.ApollonianLocalGlobal.DualityModel
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpEnergy
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! From spherical weak containment to a scalar Rayleigh test.
Haar inversion on SL₂(ℂ) relates the spherical integral of the smoothing kernel
to the energy inequality for the resulting test function. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate InnerProductSpace ContDiff ENNReal
open MeasureTheory

universe u

private theorem spin_inv_invariant (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs
    (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hemp := Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)
  let _ : LocallyCompactSpace BKSpinGroup := hemp.locallyCompactSpace
  let _ : SecondCountableTopology BKSpinGroup := hemp.isEmbedding.secondCountableTopology
  let _ : μ.IsMulRightInvariant := spin_right_invariant μ
  constructor
  let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have hsq : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
      smul_smul, pow_two]
  have hμ : μ = c ^ 2 • μ := by
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hsq
    simpa only [inv_involutive, Function.Involutive.comp_self, Measure.map_id] using hsq
  let K : TopologicalSpace.PositiveCompacts BKSpinGroup := Classical.arbitrary _
  have hK : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [hμ]
    simp
  have hc2 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).1 hK
  have hc1 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hc2
  rw [hc, hc1, one_smul]

private theorem bkBumpEnergyKernel_eq_testKernel (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (s ε : ℝ) (u : BKSpinGroup) :
    bkBumpEnergyKernel μ (s * (2 - s) + ε) u = bkBumpTestKernel μ s ε u := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : μ.IsInvInvariant := spin_inv_invariant μ
  unfold bkBumpEnergyKernel bkBumpTestKernel
  rw [← integral_inv_eq_self
    (fun h => (bkBumpLapPsi (h * u) - (s * (2 - s) + ε) * bkBumpPsi (h * u)) * bkBumpPsi h) μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  ring

/-- Weak containment at s gives a smooth invariant unit test orthogonal to
the ground state with energy at most s(2−s) + ε. -/
theorem bk_rayleigh_witness_of_weak_containment
    (q : ℕ) [NeZero q] (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ bkH3)
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (s ε : ℝ) (hs : 1 < s) (hs₂ : s ≤ 2) (hε : 0 < ε)
    (hweak : bkWeaklyContainsSpherical ρ s) :
    ∃ f : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ f bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) f ∧
      IntegrableOn (fun z => f z * f z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity f) D ∧
      bkH3ScalarProduct D f φ = 0 ∧ bkH3ScalarProduct D f f = 1 ∧
      (∫ z in D, bkH3EnergyDensity f z) ≤ s*(2-s)+ε := by
  let _ : model.μ.IsHaarMeasure := model.haar
  refine bk_rayleigh_witness_of_bump_kernel_neg q D φ hφ.continuousOn ρ model s (s * (2 - s) + ε)
    hs hs₂ hweak ?_
  have hneg := bkBumpTestKernel_spherical_integral_neg model.μ hs hε
  have heq : (fun u => (bkBumpEnergyKernel model.μ (s * (2 - s) + ε) u : ℂ) *
      bkSphericalCoefficient s u) =
      fun u => (bkBumpTestKernel model.μ s ε u : ℂ) * bkSphericalCoefficient s u := by
    funext u
    rw [bkBumpEnergyKernel_eq_testKernel model.μ s ε u]
  rwa [heq]

end Kontorovich.ApollonianLocalGlobal
