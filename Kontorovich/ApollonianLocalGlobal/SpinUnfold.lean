module
public import Kontorovich.ApollonianLocalGlobal.SpinPeriod

/-! BK (5.5). For a bump supported in an injective neighborhood the
periodized L² bound controls absolute integrability in the unfolding. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal InnerProductSpace Classical

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]

private theorem spinPeriod_absolute (ψ : BKSpinGroup → ℂ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) (g : BKSpinGroup) (z : ℂ) :
    ∑' k : bkAppendixH3Subgroup 1, ‖⟪z,ψ (k.val*g)⟫_ℂ‖ₑ =
      ‖⟪z,spinPeriod 1 ψ g⟫_ℂ‖ₑ := by
  by_cases hh : ∃ k : bkAppendixH3Subgroup 1, ψ (k.val*g) ≠ 0
  · obtain ⟨k,hk⟩ := hh
    have he (l : bkAppendixH3Subgroup 1) (hl : l ≠ k) : ψ (l.val*g) = 0 := by
      by_contra hn
      exact hl (hu g l k hn hk)
    unfold spinPeriod
    rw [tsum_eq_single k (fun l hl => by simp [he l hl]),tsum_eq_single k he]
  push Not at hh
  simp [spinPeriod,hh]

private theorem spinPeriod_integrable_test (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l)
    (Q : SpinLp 1 μ) (hq : ⇑Q =ᵐ[μ.restrict (spinDomain 1)] spinPeriod 1 ψ)
    (v : SpinLp 1 μ) :
    Integrable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) μ := by
  let _ := spin_right_invariant μ
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ := h3Level_countable 1
  let f (g : BKSpinGroup) := ‖⟪spinLpRep 1 μ v g,ψ g⟫_ℂ‖ₑ
  have hv : Measurable (spinLpRep 1 μ v) :=
    (Lp.stronglyMeasurable v).measurable.comp (spinFrame_measurable 1)
  have he : Measurable (fun g => ⟪spinLpRep 1 μ v g,ψ g⟫_ℂ) := by
    simp only [RCLike.inner_apply]
    fun_prop
  refine ⟨he.aestronglyMeasurable,?_⟩
  change (∫⁻ g, f g ∂μ) < ⊤
  rw [(spinDomain_fundamental 1 μ).lintegral_eq_tsum'' f]
  have hme (k : bkAppendixH3Subgroup 1) : Measurable (fun g => f (k.val*g)) :=
    he.eNorm.comp (measurable_const_mul _)
  erw [← lintegral_tsum (fun k => (hme k).aemeasurable)]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) (MeasureTheory.L2.integrable_inner
    (𝕜 := ℂ) v Q).hasFiniteIntegral
  filter_upwards [spinLpRep_fixed 1 μ v,hq] with g hg hg'
  change (∑' k : bkAppendixH3Subgroup 1, f (k.val*g)) = ‖⟪v g,Q g⟫_ℂ‖ₑ
  simp only [f,spinLpRep_invariant,hg,hg',spinPeriod_absolute ψ hu]

/-- A common injectively supported bump, its base periodization and the
normalized sum of translates on the principal cover. -/
structure SpinSheetData (q m : ℕ) (μ : Measure BKSpinGroup)
    (P : SpinLp q μ) (Q : SpinLp 1 μ) where
  ψ : BKSpinGroup → ℂ
  measurable : Measurable ψ
  injective : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
    ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l
  base : ⇑Q =ᵐ[μ.restrict (spinDomain 1)] spinPeriod 1 ψ
  shift : Fin m → bkAppendixH3Subgroup 1
  sheet : Fin m → SpinLp q μ
  period : ∀ i, ⇑(sheet i) =ᵐ[μ.restrict (spinDomain q)]
    spinPeriod q (fun g => ψ ((shift i).val*g))
  normalized : P = ((Real.sqrt m)⁻¹ : ℝ) • ∑ i, sheet i

theorem SpinSheetData.pairing {q m : ℕ} [NeZero q] {P : SpinLp q μ} {Q : SpinLp 1 μ}
    (D : SpinSheetData q m μ P Q) (hm : 0 < m) (v : SpinLp 1 μ) :
    ⟪(spin_cover_operator q μ).choose v,P⟫_ℂ = Real.sqrt m • ⟪v,Q⟫_ℂ := by
  have hh := spinPeriod_integrable_test D.ψ D.measurable D.injective Q D.base v
  rw [D.normalized]
  exact spinPeriod_sheets q μ v D.ψ hh Q D.base m hm D.shift D.sheet D.period

theorem SpinSmoothPair.period_ratio {q : ℕ} [NeZero q]
    (S : Subgroup bkAppendixGroup) (hk : (spinProject q).ker ≤ S)
    (P : SpinSmoothPair (4*q) μ) (Q : SpinSmoothPair 1 μ)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    (hx : Nonempty (SpinSheetData (4*q) (spinSheets q S) μ P.x.v Q.x.v))
    (hy : Nonempty (SpinSheetData (4*q) (spinSheets q S) μ P.y.v Q.y.v))
    (g : BKSpinGroup) :
    P.ground φ g = (S.index:ℝ)⁻¹ • Q.ground φ g := by
  obtain ⟨X⟩ := hx
  obtain ⟨Y⟩ := hy
  have hm : 0 < spinSheets q S := by
    have hh := spin_sheets_degree S hk
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (hh.trans_ne Fintype.card_pos.ne'))
  exact SpinSmoothPair.sheet_ratio S hk P Q φ hφ hi hp hn
    (fun v => ⟨X.pairing hm v,Y.pairing hm v⟩) g

end Kontorovich.ApollonianLocalGlobal
