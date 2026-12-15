module
public import Kontorovich.ApollonianLocalGlobal.SpinTube
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! BK (5.5) on an intermediate subgroup. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology Classical
variable {q m : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]

local instance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

private theorem spin_smooth_sum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V)
    (v : Fin m → V) (hv : ∀ i, bkSmoothVector ρ (v i)) (c : ℝ) :
    bkSmoothVector ρ (c • ∑ i, v i) := by
  intro g
  choose U F ho hg hf he using fun i => hv i g
  refine ⟨⋂ i, U i,fun x => c • ∑ i, F i x,isOpen_iInter_of_finite ho,
    Set.mem_iInter.mpr hg,?_,?_⟩
  · apply contDiffOn_const.smul
    apply ContDiffOn.sum
    exact fun i _ => (hf i).mono (Set.iInter_subset U i)
  intro k hk
  have hh (i) := he i k (Set.mem_iInter.mp hk i)
  change (c:ℂ) • ∑ i, F i (bkSpinEntries k) = ρ.operator k ((c:ℂ) • ∑ i, v i)
  rw [map_smul,map_sum]
  simp only [hh]

theorem spin_shift_smooth (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F)
    (U B : Set BKSpinGroup) (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      k.val*g ∈ U → l.val*g ∈ U → k = l) (a : bkAppendixH3Subgroup 1) (v : SpinLp q μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (fun x => F (bkSpinEntries (a.val*x)))) :
    bkSmoothVector (spinRegular q μ) v := by
  let G (z : SpinEntries) := F (spinEntryProduct (bkSpinEntries a.val) z)
  have hg : ContDiff ℝ ∞ G :=
    hf.comp (spinEntryProduct_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hk : IsCompact ((a.val * ·) ⁻¹' B) := by
    exact (Homeomorph.mulLeft a.val).isClosedEmbedding.isCompact_preimage hb
  refine spinPeriod_smooth q μ G hg v hv ((a.val * ·) ⁻¹' U) _ (hu.preimage
    (continuous_const.mul continuous_id)) hk (Set.preimage_mono hbu) (fun x => hs (a.val*x)) ?_
  intro g k l hk hl
  let i := Subgroup.inclusion (h3Level_le q)
  have he : a*i k = a*i l := hi g _ _
    (by change a.val*(k.val*g) ∈ U at hk; simpa [i,mul_assoc] using hk)
    (by change a.val*(l.val*g) ∈ U at hl; simpa [i,mul_assoc] using hl)
  have hh : i k = i l := mul_left_cancel he
  exact Subtype.ext (congrArg (fun x : bkAppendixH3Subgroup 1 => x.val) hh)

theorem SpinSheetData.smooth {P : SpinLp q μ} {Q : SpinLp 1 μ} (D : SpinSheetData q m μ P Q)
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (he : D.ψ = F ∘ bkSpinEntries)
    (U B : Set BKSpinGroup) (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      k.val*g ∈ U → l.val*g ∈ U → k = l) :
    bkSmoothVector (spinRegular q μ) P ∧ bkSmoothVector (spinRegular 1 μ) Q := by
  constructor
  · rw [D.normalized]
    apply spin_smooth_sum
    intro i
    apply spin_shift_smooth F hf U B hu hb hbu hs hi (D.shift i)
    have h := D.period i
    rw [he] at h
    exact h
  have hh := D.base
  rw [he] at hh
  exact spinPeriod_smooth 1 μ F hf Q hh U B hu hb hbu hs hi

end Kontorovich.ApollonianLocalGlobal
