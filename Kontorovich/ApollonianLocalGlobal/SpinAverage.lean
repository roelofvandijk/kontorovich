module
public import Kontorovich.ApollonianLocalGlobal.SpinSignedIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! BK (5.6)–(5.10). Fubini gives a positive average of the test
at left and right perturbations of each signed group element. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace
local instance spinAverageBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance spinAverageMatrixCountable : SecondCountableTopology BisectorMatrix :=
  inferInstanceAs (SecondCountableTopology SpinEntries)
local instance spinAverageMatrixLocal : LocallyCompactSpace BisectorMatrix :=
  inferInstanceAs (LocallyCompactSpace SpinEntries)
local instance spinAverageCountable : SecondCountableTopology BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance spinAverageLocal : LocallyCompactSpace BKSpinGroup :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)



theorem SpinKernel.average_error (f : BKSpinGroup → ℂ) (hf : Measurable f)
    (u : BKSpinGroup) (E : ℝ) (he : ∀ y ∈ K.B, ∀ x ∈ K.B, ‖f u - f (y⁻¹*u*x)‖ ≤ E) :
    ‖f u - K.average f u‖ ≤ E := by
  let L (g : BKSpinGroup) := K.F (bkSpinEntries g)
  let w (p : BKSpinGroup × BKSpinGroup) := L p.1 * L p.2
  let z (p : BKSpinGroup × BKSpinGroup) := f (p.1⁻¹*u*p.2) * (w p : ℂ)
  let c (p : BKSpinGroup × BKSpinGroup) := f u * (w p : ℂ)
  have hi : Integrable w (μ.prod μ) := K.integrable.mul_prod K.integrable
  have hw : (∫ p, w p ∂μ.prod μ) = 1 := by
    exact (integral_prod_mul L L).trans (by unfold L; rw [K.mass,mul_one])
  have hc : Integrable c (μ.prod μ) := hi.ofReal.const_mul _
  have hm : AEStronglyMeasurable z (μ.prod μ) :=
    (hf.comp (show Measurable (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹*u*p.2)
      from (show Continuous _ by fun_prop).measurable)).aestronglyMeasurable.mul
      hi.ofReal.aestronglyMeasurable
  have hb (p : BKSpinGroup × BKSpinGroup) : ‖c p-z p‖ ≤ E*w p := by
    unfold c z
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (show 0 ≤ w p from mul_nonneg (K.nonneg _) (K.nonneg _))]
    by_cases h : w p = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right
      (he p.1 (K.support _ (left_ne_zero_of_mul h)) p.2 (K.support _ (right_ne_zero_of_mul h)))
      (mul_nonneg (K.nonneg _) (K.nonneg _))
  have hd : Integrable (fun p => c p-z p) (μ.prod μ) :=
    (hi.const_mul E).mono' (hc.aestronglyMeasurable.sub hm) (Filter.Eventually.of_forall hb)
  have hz : Integrable z (μ.prod μ) := by
    convert hc.sub hd using 1
    funext p
    simp
  have ht := norm_integral_le_of_norm_le (hi.const_mul E) (Filter.Eventually.of_forall hb)
  rw [integral_sub hc hz,integral_const_mul E,hw,mul_one] at ht
  have hec : (∫ p, c p ∂μ.prod μ) = f u := by
    unfold c
    rw [integral_const_mul,integral_complex_ofReal,hw,Complex.ofReal_one,mul_one]
  rw [hec,integral_prod z hz] at ht
  simpa only [SpinKernel.average,z,w,L,SpinKernel.ψ,Complex.ofReal_mul] using ht

theorem SpinKernel.annulus_error {Y ξ : ℝ} (hY : 0 < Y) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (hK : K.B = spinSmallBall (ξ/128)) {u : BKSpinGroup} (hu : u ∈ bkAppendixH3Subgroup 1) :
    ‖(spinAnnulus Y u : ℂ) - K.average (fun g => (spinAnnulus Y g : ℂ)) u‖ ≤
      (if u ∈ spinLayer (Y-4*ξ*Y) (Y+4*ξ*Y) then (1:ℝ) else 0) +
      (if u ∈ spinLayer (2*Y-4*ξ*Y) (2*Y+4*ξ*Y) then (1:ℝ) else 0) := by
  apply K.average_error _ (Complex.continuous_ofReal.measurable.comp (spinAnnulus_measurable Y))
  intro y hy x hx
  rw [hK] at hx hy
  have hb : ‖(spinAnnulus Y u : ℂ) - (spinAnnulus Y (y⁻¹*u*x) : ℂ)‖ ≤ 1 := by
    unfold spinAnnulus
    split <;> split <;> norm_num
  split
  · · simp; bound
  next h₁ =>
    split
    · (simp; dsimp only [Kontorovich.ApollonianLocalGlobal.spinAnnulus]; (expose_names; exact RCLike.ofReal_le_ofReal.mp hb))
    next h₂ =>
      ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [spin_annulus_stable hY hξ hξ' (spinSmallBall_inv (by positivity) hy) hx hu h₁ h₂])
      simp

end Kontorovich.ApollonianLocalGlobal
