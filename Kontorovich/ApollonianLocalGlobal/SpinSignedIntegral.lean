module
public import Kontorovich.ApollonianLocalGlobal.SpinFubini
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! BK (5.6)–(5.10). Fubini gives a positive average of the test
at left and right perturbations of each signed group element. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace
local instance spinSumIntegralBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance spinIntegralMatrixCountable : SecondCountableTopology BisectorMatrix :=
  inferInstanceAs (SecondCountableTopology SpinEntries)
local instance spinIntegralMatrixLocal : LocallyCompactSpace BisectorMatrix :=
  inferInstanceAs (LocallyCompactSpace SpinEntries)
local instance spinSumIntegralCountable : SecondCountableTopology BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance spinSumIntegralLocal : LocallyCompactSpace BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)



theorem SpinKernel.signed_integral {Y ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (hK : K.B = spinSmallBall (ξ/128)) (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (f : BKSpinGroup → ℂ) (hf : Measurable f) (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g)
    (W : BKSpinGroup → ℂ)
    (hw : ∀ g, W g = ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ) :
    (∫ g, f g * ((1/2:ℂ)*W g) ∂μ) =
      (1/2:ℂ) * ∑ u ∈ spinSignedRange S a Y, K.average f u := by
  let T := spinSignedRange S a Y
  let L (u g : BKSpinGroup) := ∫ y, K.correlation f u g y ∂μ
  have hi (u) : Integrable (L u) μ := (K.correlation_integrable f hf hn u).integral_prod_left
  have hc (g u) : Integrable (K.correlation f u g) μ := by
    have hh : Continuous (K.correlation f u g) := by
      have hh := K.ψ_continuous
      unfold SpinKernel.correlation
      fun_prop
    apply hh.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact K.compact
    intro x hx
    apply K.support
    intro h
    exact hx (by simp [SpinKernel.correlation,SpinKernel.ψ,h])
  have he (g) : f g * ((1/2:ℂ)*W g) = (1/2:ℂ) * ∑ u ∈ T, L u g := by
    rw [mul_left_comm,hw,← integral_const_mul]
    unfold L
    rw [← integral_finsetSum T (fun i _ => hc g i)]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : bisectorFrobeniusSq g < 2*Y
    · rw [K.signed_finite hξ hξ' hK a h,Finset.mul_sum]
      rfl
    have h0 := hn g
    simp [spinAnnulus,h] at h0
    simp [SpinKernel.correlation,h0]
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum T (fun i _ => hi i)]
  exact congrArg ((1/2:ℂ) * ·) (Finset.sum_congr rfl fun u _ => K.correlation_average f hf hn u)

end Kontorovich.ApollonianLocalGlobal
