module

public import Kontorovich.ApollonianLocalGlobal.GapGroundFibre
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaging generator displacement bounds over the reduced Cayley graph. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped BigOperators Classical

/-- The counting-measure variance in the regular fibre above `z`. -/
def bkAppendixFibreVariance (q : ℕ) [NeZero q] (u : BKH3Coordinates → ℝ)
    (z : BKH3Coordinates) : ℝ :=
  let v := bkAppendixFibre q u z
  ∑ x, (v x - (∑ y, v y) / (Fintype.card (BKAppendixQuotient q) : ℝ)) ^ 2

/-- Squared displacement of the fibre under an unreduced group generator. -/
def bkAppendixFibreDisplacement (q : ℕ) [NeZero q] (u : BKH3Coordinates → ℝ)
    (a : bkAppendixGroup) (z : BKH3Coordinates) : ℝ :=
  ∑ x, (bkAppendixFibre q u (bkH3Act (bkAppendixSpinEmbedding a.val) z) x -
    bkAppendixFibre q u z x) ^ 2

/-- Integrated expansion on an upper half-space cross-section. The single
bound for each unreduced generator also bounds every reduced generator. -/
theorem bkAppendixFibre_variance_le_of_generator_displacements {q : ℕ} [NeZero q]
    {ε B : ℝ} (hgap : HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    (u : BKH3Coordinates → ℝ) (hu : bkH3Invariant (bkAppendixH3Subgroup q) u)
    (μ : Measure BKH3Coordinates) (hμ : ∀ᵐ z ∂μ, z ∈ bkH3)
    (hvar : Integrable (bkAppendixFibreVariance q u) μ)
    (hgen : ∀ a : bkAppendixGroup, a.val ∈ bkAppendixGenerators →
      Integrable (bkAppendixFibreDisplacement q u a) μ ∧
        (∫ z, bkAppendixFibreDisplacement q u a z ∂μ) ≤ B) :
    ε * (∫ z, bkAppendixFibreVariance q u z ∂μ) ≤ B / 2 := by
  let S := bkAppendixGeneratorsAt q
  let d (s : BKAppendixQuotient q) (z : BKH3Coordinates) :=
    ∑ x, (bkAppendixFibre q u z (x * s) - bkAppendixFibre q u z x) ^ 2
  have hS : S.Nonempty := by
    have hg : bkAppendixGenerators.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨a, ha⟩ := hg
    have ha' : a ∈ bkAppendixGroup := Subgroup.subset_closure ha
    exact (show (bkAppendixGenerators.subtype (· ∈ bkAppendixGroup)).Nonempty from
      ⟨⟨a, ha'⟩, Finset.mem_subtype.mpr ha⟩).image _
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hdisp (s : BKAppendixQuotient q) (hs : s ∈ S) :
      Integrable (d s) μ ∧ (∫ z, d s z ∂μ) ≤ B := by
    change s ∈ (bkAppendixGenerators.subtype (· ∈ bkAppendixGroup)).image
      ((bkAppendixReduction q).subgroupMap bkAppendixGroup) at hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    have heq : d ((bkAppendixReduction q).subgroupMap bkAppendixGroup a) =ᵐ[μ]
        bkAppendixFibreDisplacement q u a := by
      filter_upwards [hμ] with z hz
      unfold d bkAppendixFibreDisplacement
      exact Finset.sum_congr rfl fun x _ => by rw [bkAppendixFibre_translate q u hu hz a x]
    obtain ⟨hi, hI⟩ := hgen a (Finset.mem_subtype.mp ha)
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).le.trans hI⟩
  have hsum : Integrable (fun z => ∑ s ∈ S, d s z) μ :=
    integrable_finsetSum S fun s hs => (hdisp s hs).1
  calc
    _ = ∫ z, ε * bkAppendixFibreVariance q u z ∂μ := (integral_const_mul ε _).symm
    _ ≤ ∫ z, (∑ s ∈ S, d s z) / (2 * (S.card : ℝ)) ∂μ :=
      integral_mono_ae (hvar.const_mul ε) (hsum.div_const _)
        (Filter.Eventually.of_forall fun z => dirichletGap_right_variance hgap (bkAppendixFibre q u z))
    _ = (∑ s ∈ S, ∫ z, d s z ∂μ) / (2 * (S.card : ℝ)) := by
      rw [integral_div, integral_finsetSum S (fun s hs => (hdisp s hs).1)]
    _ ≤ ((S.card : ℝ) * B) / (2 * (S.card : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _s ∈ S, B := Finset.sum_le_sum fun s hs => (hdisp s hs).2
        _ = _ := by simp [nsmul_eq_mul]
    _ = B / 2 := by field_simp [hc.ne']

end Kontorovich.ApollonianLocalGlobal
