module
public import Kontorovich.ApollonianLocalGlobal.SpinSignedRange
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! BK (5.6)–(5.10). Fubini gives a positive average of the test
at left and right perturbations of each signed group element. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace
local instance spinFubiniBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance spinMatrixCountable : SecondCountableTopology BisectorMatrix :=
  inferInstanceAs (SecondCountableTopology SpinEntries)
local instance spinMatrixLocal : LocallyCompactSpace BisectorMatrix :=
  inferInstanceAs (LocallyCompactSpace SpinEntries)
local instance spinFubiniCountable : SecondCountableTopology BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance spinFubiniLocal : LocallyCompactSpace BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

def SpinKernel.average (K : SpinKernel μ) (f : BKSpinGroup → ℂ) (u : BKSpinGroup) :=
  ∫ y, ∫ x, f (y⁻¹*u*x) * (K.ψ y*K.ψ x) ∂μ ∂μ

def SpinKernel.correlation (K : SpinKernel μ) (f : BKSpinGroup → ℂ)
    (u g y : BKSpinGroup) := f g * (K.ψ y * K.ψ (u⁻¹*(y*g)))

theorem SpinKernel.correlation_integrable {Y : ℝ} (f : BKSpinGroup → ℂ)
    (hf : Measurable f) (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g) (u : BKSpinGroup) :
    Integrable (Function.uncurry (K.correlation f u)) (μ.prod μ) := by
  let S := {g : BKSpinGroup | bisectorFrobeniusSq g ≤ 2*Y} ×ˢ K.B
  have hs : IsCompact S := (isCompact_spin_radial_le _).prod K.compact
  have hψ := K.ψ_continuous
  let w (p : BKSpinGroup × BKSpinGroup) := ‖K.ψ p.2*K.ψ (u⁻¹*(p.2*p.1))‖
  have hw : Continuous w := by unfold w; fun_prop
  have hi := (hw.continuousOn.integrableOn_compact (μ := μ.prod μ) hs).integrable_indicator hs.measurableSet
  have hm : Measurable (Function.uncurry (K.correlation f u)) := by
    exact (hf.comp measurable_fst).mul (hψ.measurable.comp measurable_snd |>.mul
      (hψ.measurable.comp (measurable_const.mul (measurable_snd.mul measurable_fst))))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with p
  rcases p with ⟨g,y⟩
  change ‖f g * (K.ψ y*K.ψ (u⁻¹*(y*g)))‖ ≤ _
  rw [norm_mul]
  have h := hn g
  unfold spinAnnulus at h
  split at h
  · next hg =>
      by_cases hy : K.ψ y = 0
      · simp only [hy,zero_mul,norm_zero,mul_zero]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      have hh : (g,y) ∈ S := ⟨hg.2.le,K.support _ (Complex.ofReal_ne_zero.mp hy)⟩
      rw [Set.indicator_of_mem hh]
      exact mul_le_of_le_one_left (norm_nonneg _) h
  · rw [norm_le_zero_iff.mp h,norm_zero,zero_mul]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem SpinKernel.correlation_average {Y : ℝ} (f : BKSpinGroup → ℂ)
    (hf : Measurable f) (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g) (u : BKSpinGroup) :
    (∫ g, ∫ y, K.correlation f u g y ∂μ ∂μ) = K.average f u := by
  rw [integral_integral_swap (K.correlation_integrable f hf hn u)]
  unfold SpinKernel.average
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_mul_left_eq_self (μ := μ) (fun g => K.correlation f u g y) (y⁻¹*u)]
  simp only [SpinKernel.correlation,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]

end Kontorovich.ApollonianLocalGlobal
