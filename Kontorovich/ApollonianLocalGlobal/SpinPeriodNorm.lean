module
public import Kontorovich.ApollonianLocalGlobal.SpinUnfold

/-! Periodization preserves the L² norm on an injective patch. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal InnerProductSpace Classical

local instance spinPatchBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]

theorem spinPeriod_measurable (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) :
    Measurable (spinPeriod q ψ) := by
  let _ := h3Level_countable q
  exact Measurable.tsum (fun k : bkAppendixH3Subgroup q => hm.comp (measurable_const_mul k.val))

private theorem spinPeriod_sq (ψ : BKSpinGroup → ℂ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) (g : BKSpinGroup) :
    ∑' k : bkAppendixH3Subgroup q, ‖‖ψ (k.val*g)‖^2‖ₑ =
      ‖‖spinPeriod q ψ g‖^2‖ₑ := by
  by_cases hh : ∃ k : bkAppendixH3Subgroup q, ψ (k.val*g) ≠ 0
  · obtain ⟨k,hk⟩ := hh
    have he (l : bkAppendixH3Subgroup q) (hl : l ≠ k) : ψ (l.val*g) = 0 := by
      by_contra hn
      exact hl (hu g l k hn hk)
    unfold spinPeriod
    rw [tsum_eq_single k (fun l hl => by simp [he l hl]),tsum_eq_single k he]
  push Not at hh
  simp [spinPeriod,hh]

theorem spinPeriod_memLp (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) :
    MemLp (spinPeriod q ψ) 2 (μ.restrict (spinDomain q)) := by
  let _ := h3Level_countable q
  have hh := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hl
  have he := spinPeriod_measurable q ψ hm
  apply (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
  refine ⟨(he.norm.pow_const 2).aestronglyMeasurable,?_⟩
  have hd := (spinDomain_fundamental q μ).lintegral_eq_tsum'' (fun g => ‖‖ψ g‖^2‖ₑ)
  have ht (k : bkAppendixH3Subgroup q) :
      Measurable (fun g : BKSpinGroup => ‖‖ψ (k.val*g)‖^2‖ₑ) :=
    (hm.norm.pow_const 2).eNorm.comp (measurable_const_mul _)
  erw [← lintegral_tsum (fun k => (ht k).aemeasurable)] at hd
  simp only [spinPeriod_sq q ψ hu] at hd
  exact hd.symm.trans_lt hh.hasFiniteIntegral

private theorem spinPeriod_product (ψ χ : BKSpinGroup → ℂ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      ψ (k.val*g) ≠ 0 → χ (l.val*g) ≠ 0 → k = l) (g : BKSpinGroup) :
    ⟪spinPeriod q ψ g,spinPeriod q χ g⟫_ℂ =
      spinPeriod q (fun z => ⟪ψ z,χ z⟫_ℂ) g := by
  by_cases h : ∃ k : bkAppendixH3Subgroup q, ψ (k.val*g) ≠ 0
  · obtain ⟨k,hk⟩ := h
    by_cases h' : ∃ l : bkAppendixH3Subgroup q, χ (l.val*g) ≠ 0
    · obtain ⟨l,hl⟩ := h'
      obtain rfl := hu g k l hk hl
      have he (i : bkAppendixH3Subgroup q) (hi : i ≠ k) : ψ (i.val*g) = 0 :=
        Classical.byContradiction fun hp => hi (hu g i k hp hl)
      have hf (i : bkAppendixH3Subgroup q) (hi : i ≠ k) : χ (i.val*g) = 0 :=
        Classical.byContradiction fun hp => hi (hu g k i hk hp).symm
      unfold spinPeriod
      rw [tsum_eq_single k he,tsum_eq_single k hf,tsum_eq_single k (fun i hi => by simp [he i hi])]
    push Not at h'
    simp [spinPeriod,h']
  push Not at h
  simp [spinPeriod,h]

theorem spinPeriod_norm (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) :
    ‖(spinPeriod_memLp q μ ψ hm hl hu).toLp _‖ = ‖hl.toLp ψ‖ := by
  let H := spinPeriod_memLp q μ ψ hm hl hu
  have he : (fun g => ⟪(hl.toLp ψ) g,(hl.toLp ψ) g⟫_ℂ) =ᵐ[μ] fun g => ⟪ψ g,ψ g⟫_ℂ := by
    filter_upwards [hl.coeFn_toLp] with g hg
    rw [hg]
  have hi := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hl.toLp ψ) (hl.toLp ψ)).congr he
  have hh : ⟪H.toLp _,H.toLp _⟫_ℂ = ⟪hl.toLp ψ,hl.toLp ψ⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,integral_congr_ae he,
      ← spinPeriod_integral q μ _ hi]
    apply integral_congr_ae
    filter_upwards [H.coeFn_toLp] with g hg
    rw [hg,spinPeriod_product q ψ ψ hu]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  have hs : ‖H.toLp _‖^2 = ‖hl.toLp ψ‖^2 := by exact_mod_cast hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem spinPeriod_shift_unique (ψ : BKSpinGroup → ℂ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) (a : bkAppendixH3Subgroup 1)
    (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q)
    (hk : ψ (a.val*(k.val*g)) ≠ 0) (hl : ψ (a.val*(l.val*g)) ≠ 0) : k = l := by
  let i := Subgroup.inclusion (h3Level_le q)
  have he : a*i k = a*i l := hu g _ _ (by simpa [i,mul_assoc] using hk)
    (by simpa [i,mul_assoc] using hl)
  have hi : i k = i l := mul_left_cancel he
  exact Subtype.ext (congrArg (fun x : bkAppendixH3Subgroup 1 => x.val) hi)

theorem spinPeriod_construct (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l)
    (m : ℕ) (a : Fin m → bkAppendixH3Subgroup 1) :
    ∃ (P : SpinLp q μ) (Q : SpinLp 1 μ) (D : SpinSheetData q m μ P Q),
      D.ψ = ψ ∧ D.shift = a ∧ ‖Q‖ = ‖hl.toLp ψ‖ ∧
      ∀ i, ‖D.sheet i‖ = ‖hl.toLp ψ‖ := by
  let f (i : Fin m) (g : BKSpinGroup) := ψ ((a i).val*g)
  have hf (i) : Measurable (f i) := hm.comp (measurable_const_mul _)
  have ht (i) : MemLp (f i) 2 μ := hl.comp_measurePreserving (measurePreserving_mul_left μ (a i).val)
  let H (i) := spinPeriod_memLp q μ (f i) (hf i) (ht i) (spinPeriod_shift_unique q ψ hu (a i))
  let V (i) := (H i).toLp _
  let B := spinPeriod_memLp 1 μ ψ hm hl hu
  let Q := B.toLp _
  let P := ((Real.sqrt m)⁻¹ : ℝ) • ∑ i, V i
  let D : SpinSheetData q m μ P Q :=
    ⟨ψ,hm,hu,B.coeFn_toLp,a,V,fun i => (H i).coeFn_toLp,rfl⟩
  refine ⟨P,Q,D,rfl,rfl,spinPeriod_norm 1 μ ψ hm hl hu,?_⟩
  intro i
  refine (spinPeriod_norm q μ (f i) (hf i) (ht i) (spinPeriod_shift_unique q ψ hu (a i))).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (measurePreserving_mul_left μ (a i).val)) 

end Kontorovich.ApollonianLocalGlobal
