module
public import Kontorovich.ApollonianLocalGlobal.SpinSignedPeriod
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace

variable {μ : Measure BKSpinGroup} (K : SpinKernel μ) {q : ℕ} [NeZero q]
  {S : Subgroup bkAppendixGroup}
local instance spinSumBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def SpinKernel.sheetSum (K : SpinKernel μ) (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup)
    (x : BKSpinGroup) := ∑ i : Fin (spinSheets q S),
      spinPeriod (4*q) (fun z => K.ψ ((spinSheetShift q S 1 i).val*z)) x

theorem SpinKernel.sheetSum_eq (hk : (spinProject q).ker ≤ S)
    (a : bkAppendixGroup) (j : Fin (spinSheets q S)) (x : BKSpinGroup) :
    K.sheetSum q S ((spinSheetShift q S a j).val⁻¹*x) = K.signed S a x := by
  rw [K.signed_reindex hk a j]
  simp only [SpinKernel.sheetSum,spinPeriod,mul_assoc]

theorem SpinKernel.signed_bound [μ.IsHaarMeasure] (S : Subgroup bkAppendixGroup)
    (a : bkAppendixGroup) : ∃ C : ℝ, ∀ x, ‖K.signed S a x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := K.ψ_bound
  refine ⟨C,?_⟩
  intro x
  by_cases hn : ∃ b : spinSignedCoset S a, K.ψ (b.val⁻¹*x) ≠ 0
  · obtain ⟨b,hb⟩ := hn
    have hh (c : spinSignedCoset S a) (hc : c ≠ b) : K.ψ (c.val⁻¹*x) = 0 := by
      by_contra ht
      apply hc
      exact Subtype.ext (inv_injective (K.single x
        ((bkAppendixH3Subgroup 1).inv_mem (spin_signed_mem c.property))
        ((bkAppendixH3Subgroup 1).inv_mem (spin_signed_mem b.property)) ht hb))
    unfold SpinKernel.signed
    rw [tsum_eq_single b hh]
    exact h _
  push Not at hn
  simpa [SpinKernel.signed,hn] using hC

theorem SpinKernel.sheetSum_bounded [μ.IsHaarMeasure] (hk : (spinProject q).ker ≤ S) :
    Measurable (K.sheetSum q S) ∧ (∃ C : ℝ, ∀ x, ‖K.sheetSum q S x‖ ≤ C) ∧
      ∀ k : bkAppendixH3Subgroup (4*q), ∀ x, K.sheetSum q S (k.val*x) = K.sheetSum q S x := by
  let f (i : Fin (spinSheets q S)) (g : BKSpinGroup) := K.ψ ((spinSheetShift q S 1 i).val*g)
  refine ⟨Finset.measurable_fun_sum _ fun i _ =>
    spinPeriod_measurable (4*q) (f i) (K.ψ_continuous.measurable.comp (measurable_const_mul _)),?_,?_⟩
  · obtain ⟨C,h⟩ := K.signed_bound S 1
    let j : Fin (spinSheets q S) := ⟨0,Nat.card_pos⟩
    refine ⟨C,fun x => ?_⟩
    have hh := K.sheetSum_eq hk 1 j ((spinSheetShift q S 1 j).val*x)
    rw [inv_mul_cancel_left] at hh
    rw [hh]
    exact h _
  intro k x
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ <| (Equiv.mulRight k).tsum_eq
    (fun l : bkAppendixH3Subgroup (4*q) => f i (l.val*x))
  apply tsum_congr
  intro l
  change f i (l.val*(k.val*x)) = f i (l.val*k.val*x)
  rw [mul_assoc]

end Kontorovich.ApollonianLocalGlobal
