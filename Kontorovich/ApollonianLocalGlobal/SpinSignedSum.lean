module
public import Kontorovich.ApollonianLocalGlobal.SpinCountSigns
public import Kontorovich.ApollonianLocalGlobal.SpinCoset

/-! A signed count is twice the count on SpinList when both the
coset condition and the test are invariant under the central sign. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical



private theorem spin_signed_unique {Y : ℝ} (L : SpinList Y)
    (i j : ℕ) (hi : i ∈ L.indices) (hj : j ∈ L.indices)
    (h : spinEmbed (L.lift i) = -spinEmbed (L.lift j)) : False := by
  have he : (L.lift i).val = -(L.lift j).val := by
    apply Matrix.SpecialLinearGroup.ext
    intro k l
    apply GaussianInt.toComplex_injective
    have hh := congrArg (fun z : BKSpinGroup => z k l) h
    simpa [spinEmbed,bkAppendixSpinEmbedding] using hh
  have hij := L.unique i hi j hj (Or.inr he)
  subst j
  exact spin_no_fixed_sign _ h

theorem SpinList.signed_sum {Y : ℝ} (L : SpinList Y) (hy : 0 < Y)
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) (hs : spinMinus ∈ S)
    (f : BKSpinGroup → ℂ) (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g)
    (he : ∀ g, f (-g) = f g) :
    (∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then f (spinEmbed (L.lift i)) else 0) =
      (1/2:ℂ) * ∑ g ∈ spinSignedRange S a Y, f g := by
  let B := L.indices.filter (fun i => a⁻¹*L.lift i ∈ S)
  let G (i) := spinEmbed (L.lift i)
  let T := B.image G
  let R := spinSignedRange S a Y
  have hneg (g : BKSpinGroup) : bisectorFrobeniusSq (-g) = bisectorFrobeniusSq g := by
    simp [bisectorFrobeniusSq]
  have hi (i) (h : i ∈ B) : G i ∈ R ∧ -G i ∈ R := by
    obtain ⟨hl,hb⟩ := mem_filter.mp h
    have hh : bisectorFrobeniusSq (G i) < 4*Y := (L.inside i hl).2.2.trans (by linarith)
    have h₁ := (spin_signed_positive S a (L.lift i)).mpr hb
    have h₂ := (spin_signed_negative S a hs (L.lift i)).mpr hb
    exact ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨spin_signed_mem h₁,hh⟩,h₁⟩,
      mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨spin_signed_mem h₂,(hneg _).trans_lt hh⟩,h₂⟩⟩
  have hd : Disjoint T (T.image Neg.neg) := by
    apply disjoint_left.mpr
    intro g hg hg'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    obtain ⟨_,hk,h⟩ := mem_image.mp hg'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact spin_signed_unique L i j (mem_filter.mp hi).1 (mem_filter.mp hj).1 h.symm
  have hsum : ∑ g ∈ T ∪ T.image Neg.neg, f g = ∑ g ∈ R, f g := by
    apply sum_subset
    · intro g hg
      rcases mem_union.mp hg with h|h
      · obtain ⟨i,hb,rfl⟩ := mem_image.mp h
        exact (hi i hb).1
      obtain ⟨_,ht,rfl⟩ := mem_image.mp h
      obtain ⟨i,hb,rfl⟩ := mem_image.mp ht
      exact (hi i hb).2
    intro g hg hg'
    by_contra hf
    have hp := (norm_pos_iff.mpr hf).trans_le (hn g)
    unfold spinAnnulus at hp
    split at hp
    next h =>
      have hm := (mem_filter.mp hg).2
      obtain ⟨i,hl,hg₀⟩ := L.covers g ⟨spin_signed_mem hm,h⟩
      apply hg'
      rcases hg₀ with rfl|rfl
      · exact mem_union_left _ (mem_image_of_mem G (mem_filter.mpr
          ⟨hl,(spin_signed_positive S a (L.lift i)).mp hm⟩))
      exact mem_union_right _ (mem_image_of_mem Neg.neg (mem_image_of_mem G
        (mem_filter.mpr ⟨hl,(spin_signed_negative S a hs (L.lift i)).mp hm⟩)))
    exact lt_irrefl _ hp
  have hinj : Set.InjOn G (B : Set ℕ) := by
    intro i hi j hj h
    exact L.unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (Or.inl (congrArg Subtype.val (spinEmbed_injective h)))
  rw [← hsum,sum_union hd,sum_image (fun _ _ _ _ h => neg_injective h)]
  simp_rw [he]
  have ht : ∑ g ∈ T, f g = ∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then f (G i) else 0 := by
    unfold T
    rw [sum_image hinj]
    unfold B
    rw [sum_filter]
  rw [ht]
  unfold G
  ring

end Kontorovich.ApollonianLocalGlobal
