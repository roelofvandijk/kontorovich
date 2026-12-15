module
public import Kontorovich.ApollonianLocalGlobal.SpinHalf
public import Kontorovich.ApollonianLocalGlobal.SpinPerturb

/-! Unfold one signed sheet of the right-hand vector in (5.10).
The left-hand vector can remain a sum over sheets. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace Classical
local instance spinCorrelationBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

omit [μ.IsHaarMeasure] in
theorem SpinKernel.ψ_continuous : Continuous K.ψ := by
  exact Complex.continuous_ofReal.comp (K.smooth.continuous.comp spinEntries_closed.continuous)

theorem SpinKernel.ψ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖K.ψ g‖ ≤ C := by
  obtain ⟨C,hC⟩ := (K.compact.image K.ψ_continuous.norm).bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro g
  by_cases hg : K.F (bkSpinEntries g) = 0
  · simp [SpinKernel.ψ,hg]
  exact (hC ⟨g,K.support g hg,rfl⟩).trans (le_max_left _ _)

theorem SpinKernel.unfold_pair (q : ℕ) (u v : SpinLp q μ)
    (w : BKSpinGroup → ℂ) (hw : Measurable w) (C : ℝ) (hb : ∀ x, ‖w x‖ ≤ C)
    (hi : ∀ k : bkAppendixH3Subgroup q, ∀ x, w (k.val*x) = w x)
    (hu : ⇑u =ᵐ[μ.restrict (spinDomain q)] w)
    (a : BKSpinGroup)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (fun x => K.ψ (a*x))) :
    ⟪u,v⟫_ℂ = ∫ y, ⟪w (a⁻¹*y),K.ψ y⟫_ℂ ∂μ := by
  let f (y) := ⟪w (a⁻¹*y),K.ψ y⟫_ℂ
  have hm : Measurable f := by
    have hh := K.ψ_continuous.measurable
    unfold f
    simp only [RCLike.inner_apply]
    fun_prop
  have ht : Integrable f μ := by
    apply (K.integrable.const_mul C).mono' hm.aestronglyMeasurable
    filter_upwards with y
    refine (norm_inner_le_norm _ _).trans ?_
    have he : ‖K.ψ y‖ = K.F (bkSpinEntries y) := by
      simp [SpinKernel.ψ,abs_of_nonneg (K.nonneg _)]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hb _) (K.nonneg _)
  have he : Integrable (fun x => ⟪w x,K.ψ (a*x)⟫_ℂ) μ := by
    simpa [f,Function.comp_def] using (measurePreserving_mul_left μ a).integrable_comp_of_integrable ht
  have hh := (measurePreserving_mul_left μ a).integral_comp
    (MeasurableEquiv.mulLeft a).measurableEmbedding f
  simp only [f,inv_mul_cancel_left] at hh
  rw [MeasureTheory.L2.inner_def,← hh,← spinPeriod_integral q μ _ he]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]
  simp only [spinPeriod,hi,RCLike.inner_apply,tsum_mul_right]

end Kontorovich.ApollonianLocalGlobal
