module

public import Kontorovich.ApollonianLocalGlobal.PSKernelEigen
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-! Regularity and the eigenvalue equation for the finite-measure Poisson transform. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped ContDiff Topology

local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

private theorem ps_domain_mem {z : BKH3Coordinates} (hz : z ∈ bkH3) (v : BisectorSphere) :
    (z, v.val) ∈ psKernelDomain :=
  ⟨hz, ps_q_pos v hz⟩

private abbrev PSIntegrand := (BKH3Coordinates × PSBoundaryVector) → ℝ

private def psIntegrandPartial (j : Fin 3) (F : PSIntegrand) : PSIntegrand :=
  fun p => bkH3Partial j (fun z => F (z, p.2)) p.1

private theorem ps_integrand_partial_smooth (j : Fin 3) {F : PSIntegrand}
    (hF : ContDiffOn ℝ ∞ F psKernelDomain) :
    ContDiffOn ℝ ∞ (psIntegrandPartial j F) psKernelDomain := by
  have h : ContDiffOn ℝ (∞ + 1) F psKernelDomain := by simpa using hF
  exact (ContinuousLinearMap.apply ℝ ℝ (bkH3Basis j)).contDiff.comp_contDiffOn
    (h.fderiv_partial_of_isOpen ps_kernel_domain_open)

private theorem ps_integrable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ν : Measure BisectorSphere) [IsFiniteMeasure ν] {F : BKH3Coordinates × PSBoundaryVector → H}
    (hF : ContinuousOn F psKernelDomain) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    Integrable (fun v : BisectorSphere => F (z, v.val)) ν := by
  simpa only [one_smul] using
    TauCeti.integrable_smul_of_continuousOn (μ := ν) (g := fun _ => (1 : ℝ))
      (integrable_const _) continuous_subtype_val hF (ps_domain_mem hz)

private theorem ps_integral_smooth (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {F : PSIntegrand} (hF : ContDiffOn ℝ ∞ F psKernelDomain) :
    ContDiffOn ℝ ∞ (fun z => ∫ v : BisectorSphere, F (z, v.val) ∂ν) bkH3 := by
  simpa only [one_smul] using
    TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) (μ := ν)
      (g := fun _ => (1 : ℝ)) (integrable_const _)
      continuous_subtype_val ps_kernel_domain_open hF (fun z hz => ps_domain_mem hz)

private theorem ps_integral_partial (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {F : PSIntegrand} (hF : ContDiffOn ℝ ∞ F psKernelDomain)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) (j : Fin 3) :
    bkH3Partial j (fun w => ∫ v : BisectorSphere, F (w, v.val) ∂ν) z =
      ∫ v : BisectorSphere, psIntegrandPartial j F (z, v.val) ∂ν := by
  have h₁ : ContDiffOn ℝ 1 F psKernelDomain := hF.of_le (by simp)
  have hi := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := ν) (g := fun _ => (1 : ℝ))
      (integrable_const _) continuous_subtype_val ps_kernel_domain_open h₁ (ps_domain_mem hz)
  simp only [one_smul] at hi
  have hd : ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector =>
      fderiv ℝ (fun w => F (w, p.2)) p.1) psKernelDomain :=
    (show ContDiffOn ℝ (∞ + 1) F psKernelDomain by simpa using hF).fderiv_partial_of_isOpen
      ps_kernel_domain_open
  rw [bkH3Partial, hi.fderiv, ContinuousLinearMap.integral_apply (ps_integrable ν hd.continuousOn hz)]
  rfl

private theorem ps_integral_partial_two (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {F : PSIntegrand} (hF : ContDiffOn ℝ ∞ F psKernelDomain)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) (j : Fin 3) :
    bkH3Partial j (bkH3Partial j (fun w => ∫ v : BisectorSphere, F (w, v.val) ∂ν)) z =
      ∫ v : BisectorSphere, psIntegrandPartial j (psIntegrandPartial j F) (z, v.val) ∂ν := by
  have he : bkH3Partial j (fun w => ∫ v : BisectorSphere, F (w, v.val) ∂ν) =ᶠ[𝓝 z]
      (fun w => ∫ v : BisectorSphere, psIntegrandPartial j F (w, v.val) ∂ν) := by
    filter_upwards [ps_open_h3.mem_nhds hz] with w hw
    exact ps_integral_partial ν hF hw j
  unfold bkH3Partial at *
  rw [he.fderiv_eq]
  exact ps_integral_partial ν (ps_integrand_partial_smooth j hF) hz j

/-- The upper half-space Poisson transform of a measure on the sphere at infinity. -/
def psPoissonIntegral (δ : ℝ) (ν : Measure BisectorSphere) (z : BKH3Coordinates) : ℝ :=
  ∫ v : BisectorSphere, psKernel δ z v.val ∂ν

theorem ps_poisson_integral_smooth (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν] :
    ContDiffOn ℝ ∞ (psPoissonIntegral δ ν) bkH3 :=
  ps_integral_smooth ν (ps_kernel_smooth δ)

theorem ps_poisson_integral_pos (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    0 < psPoissonIntegral δ ν z := by
  apply integral_exp_pos (hμ := ⟨hν⟩)
  exact ps_integrable ν (ps_kernel_smooth δ).continuousOn hz

theorem ps_poisson_integral_laplace (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Laplace (psPoissonIntegral δ ν) z = δ * (2 - δ) * psPoissonIntegral δ ν z := by
  let F : PSIntegrand := fun p => psKernel δ p.1 p.2
  have hF : ContDiffOn ℝ ∞ F psKernelDomain := ps_kernel_smooth δ
  let P (v : BisectorSphere) := psIntegrandPartial 2 F (z, v.val)
  let G (j : Fin 3) (v : BisectorSphere) := psIntegrandPartial j (psIntegrandPartial j F) (z, v.val)
  have hP : Integrable P ν := ps_integrable ν (ps_integrand_partial_smooth 2 hF).continuousOn hz
  have hG (j : Fin 3) : Integrable (G j) ν :=
    ps_integrable ν (ps_integrand_partial_smooth j (ps_integrand_partial_smooth j hF)).continuousOn hz
  have h₁ : bkH3Partial 2 (psPoissonIntegral δ ν) z = ∫ v, P v ∂ν :=
    ps_integral_partial ν hF hz 2
  have h₂ (j : Fin 3) :
      bkH3Partial j (bkH3Partial j (psPoissonIntegral δ ν)) z = ∫ v, G j v ∂ν :=
    ps_integral_partial_two ν hF hz j
  simp only [bkH3Laplace, Fin.sum_univ_three, h₁, h₂]
  calc
    _ = ∫ v, -z.2^2 * (G 0 v + G 1 v + G 2 v) + z.2 * P v ∂ν := by
      have hsum₁ : Integrable (fun v => G 0 v + G 1 v) ν := (hG 0).add (hG 1)
      have hsum₂ : Integrable (fun v => G 0 v + G 1 v + G 2 v) ν := hsum₁.add (hG 2)
      have hleft : Integrable (fun v => -z.2^2 * (G 0 v + G 1 v + G 2 v)) ν :=
        hsum₂.const_mul _
      have hright : Integrable (fun v => z.2 * P v) ν := hP.const_mul _
      rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
        integral_add hsum₁ (hG 2),
        integral_add (hG 0) (hG 1)]
    _ = ∫ v, δ * (2 - δ) * psKernel δ z v.val ∂ν := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun v => ?_
      simpa only [bkH3Laplace, Fin.sum_univ_three, G, P, psIntegrandPartial, F] using
        ps_kernel_laplace δ v hz
    _ = _ := integral_const_mul _ _

end Kontorovich.ApollonianLocalGlobal
