module
public import Kontorovich.ApollonianLocalGlobal.SpinSheets
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! BK (5.5)–(5.10). Unfold a periodized bump against a base lift. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal InnerProductSpace
local instance spinPeriodBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]

def spinPeriod (ψ : BKSpinGroup → ℂ) (g : BKSpinGroup) :=
  ∑' k : bkAppendixH3Subgroup q, ψ (k.val*g)

theorem spinPeriod_integral (ψ : BKSpinGroup → ℂ) (h : Integrable ψ μ) :
    ∫ g in spinDomain q, spinPeriod q ψ g ∂μ = ∫ g, ψ g ∂μ := by
  let _ := h3Level_countable q
  have hd := spinDomain_fundamental q μ
  rw [hd.integral_eq_tsum'' ψ h]
  apply integral_tsum (f := fun k : bkAppendixH3Subgroup q => fun g => ψ (k.val*g))
  · intro k
    exact ((measurePreserving_mul_left μ k.val).integrable_comp_of_integrable h).aestronglyMeasurable.restrict
  · have hh := hd.lintegral_eq_tsum'' (fun g => ‖ψ g‖ₑ)
    exact hh.symm.trans_ne h.hasFiniteIntegral.ne

private theorem spinPeriod_test (v : SpinLp 1 μ) (ψ : BKSpinGroup → ℂ)
    (h : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ) :
    ∫ g in spinDomain q, ⟪spinLpRep 1 μ v g,spinPeriod q ψ g⟫_ℂ ∂μ =
      ∫ g, ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ ∂μ := by
  let _ := spin_right_invariant μ
  rw [← spinPeriod_integral q μ _ h]
  apply setIntegral_congr_fun (spinDomain_measurable q)
  intro g _
  have he (k : bkAppendixH3Subgroup q) : spinLpRep 1 μ v (k.val*g) = spinLpRep 1 μ v g :=
    spinLpRep_invariant 1 μ v (Subgroup.inclusion (h3Level_le q) k) g
  simp only [spinPeriod,he,RCLike.inner_apply,tsum_mul_right]

private theorem spinPeriod_pairing [NeZero q] (v : SpinLp 1 μ) (ψ : BKSpinGroup → ℂ)
    (h : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ)
    (P : SpinLp q μ) (hp : ⇑P =ᵐ[μ.restrict (spinDomain q)] spinPeriod q ψ) :
    ⟪(spin_cover_operator q μ).choose v,P⟫_ℂ =
      ∫ g, ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ ∂μ := by
  rw [(spin_cover_operator q μ).choose_spec,MeasureTheory.L2.inner_def,
    ← spinPeriod_test q μ v ψ h]
  apply integral_congr_ae
  filter_upwards [(spin_cover_mem q μ v).coeFn_toLp,hp] with g hg hg'
  rw [hg,hg']

private theorem spinPeriod_translate [NeZero q] (v : SpinLp 1 μ) (ψ : BKSpinGroup → ℂ)
    (h : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ)
    (k : bkAppendixH3Subgroup 1) (P : SpinLp q μ)
    (hp : ⇑P =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (fun g => ψ (k.val*g))) :
    ⟪(spin_cover_operator q μ).choose v,P⟫_ℂ =
      ∫ g, ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ ∂μ := by
  let _ := spin_right_invariant μ
  let f (g : BKSpinGroup) := ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ
  have he : (fun g => ⟪spinLpRep 1 μ v g,ψ (k.val*g)⟫_ℂ) = f ∘ (k.val * ·) := by
    funext g
    simp only [Function.comp_apply,f,spinLpRep_invariant]
  have hm := measurePreserving_mul_left μ k.val
  have hh : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ (k.val*g)⟫_ℂ) μ := by
    rw [he]
    exact hm.integrable_comp_of_integrable h
  rw [spinPeriod_pairing q μ v _ hh P hp,he]
  exact hm.integral_comp (MeasurableEquiv.mulLeft k.val).measurableEmbedding f

private theorem spinPeriod_base (v : SpinLp 1 μ) (ψ : BKSpinGroup → ℂ)
    (h : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ)
    (Q : SpinLp 1 μ) (hq : ⇑Q =ᵐ[μ.restrict (spinDomain 1)] spinPeriod 1 ψ) :
    ⟪v,Q⟫_ℂ = ∫ g, ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ ∂μ := by
  let _ := spin_right_invariant μ
  rw [MeasureTheory.L2.inner_def,← spinPeriod_test 1 μ v ψ h]
  apply integral_congr_ae
  filter_upwards [spinLpRep_fixed 1 μ v,hq] with g hg hg'
  rw [hg,hg']

theorem spinPeriod_sheets [NeZero q] (v : SpinLp 1 μ) (ψ : BKSpinGroup → ℂ)
    (h : Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ)
    (Q : SpinLp 1 μ) (hq : ⇑Q =ᵐ[μ.restrict (spinDomain 1)] spinPeriod 1 ψ)
    (m : ℕ) (hm : 0 < m) (k : Fin m → bkAppendixH3Subgroup 1)
    (P : Fin m → SpinLp q μ)
    (hp : ∀ i, ⇑(P i) =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (fun g => ψ ((k i).val*g))) :
    ⟪(spin_cover_operator q μ).choose v,((Real.sqrt m)⁻¹ : ℝ) • ∑ i, P i⟫_ℂ =
      Real.sqrt m • ⟪v,Q⟫_ℂ := by
  have he (i) := spinPeriod_translate q μ v ψ h (k i) (P i) (hp i)
  erw [inner_smul_real_right,inner_sum,spinPeriod_base μ v ψ h Q hq]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul]
  have hh : (Real.sqrt m)⁻¹ * m = Real.sqrt m := by
    field_simp; (simp only [Nat.cast_nonneg, Real.sq_sqrt])
  erw [hh]

end Kontorovich.ApollonianLocalGlobal
