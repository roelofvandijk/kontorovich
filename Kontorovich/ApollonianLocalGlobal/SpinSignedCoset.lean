module
public import Kontorovich.ApollonianLocalGlobal.SpinSheetShift

/-! The exact signed coset seen by unfolding the two sheet sums. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical

def spinEmbed : bkAppendixGroup →* BKSpinGroup :=
  bkAppendixSpinEmbedding.comp bkAppendixGroup.subtype

def spinSignedCoset (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) :=
  {g : BKSpinGroup | ∃ b : bkAppendixGroup, a⁻¹*b ∈ S ∧ spinEmbed b = g}

variable {q : ℕ} [NeZero q] {S : Subgroup bkAppendixGroup}

theorem spinEmbed_injective : Function.Injective spinEmbed := by
  intro a b h
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply GaussianInt.toComplex_injective
  exact congrArg (fun z : BKSpinGroup => z i j) h

private theorem spinSheetShift_union (hk : (spinProject q).ker ≤ S)
    (a : bkAppendixGroup) (g : BKSpinGroup) :
    g ∈ spinSignedCoset S a ↔ ∃ i, ∃ k : bkAppendixH3Subgroup (4*q),
      (spinSheetShift q S a i).val*k.val = g := by
  let e := (Finite.equivFin (S.map (spinProject q))).symm
  let u (i : Fin (spinSheets q S)) := spinProject q a * (e i).val
  have hp (i) : spinProject q (spinRep q (u i)) = u i :=
    Subtype.ext (u i).property.choose_spec.2
  have he (i) : spinEmbed (spinRep q (u i)) = (spinSheetShift q S a i).val := rfl
  constructor
  · rintro ⟨b,hb,rfl⟩
    let x : S.map (spinProject q) := ⟨spinProject q (a⁻¹*b),_,hb,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective x
    have hu : u i = spinProject q b := by
      unfold u
      rw [hi]
      change spinProject q a * spinProject q (a⁻¹*b) = _
      rw [map_mul,map_inv,mul_inv_cancel_left]
    let t := (spinRep q (u i))⁻¹*b
    have ht : spinProject q t = 1 := by
      unfold t
      rw [map_mul,map_inv]; erw [hp,hu,inv_mul_cancel]
    have hm : spinEmbed t ∈ bkAppendixH3Subgroup (4*q) :=
      ⟨t.val,⟨t.property,congrArg Subtype.val ht⟩,rfl⟩
    refine ⟨i,⟨_,hm⟩,?_⟩
    change (spinSheetShift q S a i).val*spinEmbed t = _
    erw [← he,← map_mul]
    simp [t]
  rintro ⟨i,k,rfl⟩
  obtain ⟨w,hw,hw'⟩ := k.property
  let t : bkAppendixGroup := ⟨w,hw.1⟩
  have ht : spinProject q t = 1 := Subtype.ext hw.2
  let b := spinRep q (u i)*t
  have hb : spinEmbed b = (spinSheetShift q S a i).val*k.val := by
    unfold b
    rw [map_mul,he]
    exact congrArg ((spinSheetShift q S a i).val * ·) hw'
  refine ⟨b,?_,hb⟩
  have h : spinProject q (a⁻¹*b) ∈ S.map (spinProject q) := by
    unfold b
    rw [map_mul,map_inv,map_mul,hp,ht,mul_one]
    unfold u
    rw [inv_mul_cancel_left]
    exact (e i).property
  obtain ⟨c,hc,heq⟩ := h
  have hm : c⁻¹*(a⁻¹*b) ∈ (spinProject q).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,heq,inv_mul_cancel]
  simpa using S.mul_mem hc (hk hm)

theorem spinSheetShift_corr (hk : (spinProject q).ker ≤ S) (a : bkAppendixGroup)
    (j : Fin (spinSheets q S)) (g : BKSpinGroup) :
    g ∈ spinSignedCoset S a ↔ ∃ i, ∃ k : bkAppendixH3Subgroup (4*q),
      (spinSheetShift q S 1 i).val*k.val*(spinSheetShift q S a j).val⁻¹ = g⁻¹ := by
  let z := (spinSheetShift q S a j).val
  have hz : z ∈ spinSignedCoset S a := (spinSheetShift_union hk a z).mpr ⟨j,1,mul_one _⟩
  obtain ⟨b,hb,he⟩ := hz
  have heq : g ∈ spinSignedCoset S a ↔ g⁻¹*z ∈ spinSignedCoset S 1 := by
    constructor
    · rintro ⟨c,hc,rfl⟩
      refine ⟨c⁻¹*b,?_,?_⟩
      · simpa [mul_assoc] using S.mul_mem (S.inv_mem hc) hb
      · rw [map_mul,map_inv,he]
    rintro ⟨c,hc,h⟩
    simp only [inv_one,one_mul] at hc
    exact ⟨b*c⁻¹,by rw [← mul_assoc]; exact S.mul_mem hb (S.inv_mem hc),
      by rw [map_mul,map_inv,h,he]; simp⟩
  rw [heq,spinSheetShift_union hk]
  simp only [mul_inv_eq_iff_eq_mul,z]

end Kontorovich.ApollonianLocalGlobal
