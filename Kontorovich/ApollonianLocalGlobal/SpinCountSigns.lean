module
public import Kontorovich.ApollonianLocalGlobal.SpinAverage
public import Kontorovich.ApollonianLocalGlobal.SpinCoset

/-! A signed count is twice the count on SpinList when both the
coset condition and the test are invariant under the central sign. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

theorem spin_signed_negative (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (hs : spinMinus ∈ S) (b : bkAppendixGroup) :
    -spinEmbed b ∈ spinSignedCoset S a ↔ a⁻¹*b ∈ S := by
  have he : spinEmbed (b*spinMinus) = -spinEmbed b := by
    change bkAppendixSpinEmbedding (b.val*(-1)) = -bkAppendixSpinEmbedding b.val
    rw [mul_neg_one]
    ext i j
    simp [bkAppendixSpinEmbedding]
  constructor
  · rintro ⟨c,hc,h⟩
    have hh := spinEmbed_injective (h.trans he.symm)
    subst c
    rw [← mul_assoc] at hc
    exact (S.mul_mem_cancel_right hs).mp hc
  intro hb
  exact ⟨_,by rw [← mul_assoc]; exact S.mul_mem hb hs,he⟩

theorem spin_signed_positive (S : Subgroup bkAppendixGroup) (a b : bkAppendixGroup) :
    spinEmbed b ∈ spinSignedCoset S a ↔ a⁻¹*b ∈ S := by
  constructor
  · rintro ⟨c,hc,h⟩
    rwa [← spinEmbed_injective h]
  exact fun h => ⟨_,h,rfl⟩

theorem spin_no_fixed_sign (g : BKSpinGroup) : g ≠ -g := by
  intro hg
  have he : (1:BKSpinGroup) = -1 := by
    apply mul_left_cancel (a := g)
    rw [mul_one,mul_neg_one]
    exact hg
  have h := congrArg (fun z : BKSpinGroup => z 0 0) he
  norm_num at h

end Kontorovich.ApollonianLocalGlobal
