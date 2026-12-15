module
public import Kontorovich.ApollonianLocalGlobal.SpinCorrelation
public import Kontorovich.ApollonianLocalGlobal.SpinSignedCoset

/-! Exact signed periodization at an intermediate level. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical
variable {μ : Measure BKSpinGroup} (K : SpinKernel μ) {q : ℕ} [NeZero q]
  {S : Subgroup bkAppendixGroup}

def SpinKernel.signed (K : SpinKernel μ) (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (x : BKSpinGroup) := ∑' g : spinSignedCoset S a, K.ψ (g.val⁻¹*x)

theorem spin_signed_mem {a : bkAppendixGroup} {g : BKSpinGroup} (hg : g ∈ spinSignedCoset S a) :
    g ∈ bkAppendixH3Subgroup 1 := by
  obtain ⟨b,_,rfl⟩ := hg
  rw [spin_level_one]
  exact ⟨b.val,b.property,rfl⟩

theorem SpinKernel.single (x : BKSpinGroup) {b c : BKSpinGroup}
    (hb : b ∈ bkAppendixH3Subgroup 1) (hc : c ∈ bkAppendixH3Subgroup 1)
    (hb' : K.ψ (b*x) ≠ 0) (hc' : K.ψ (c*x) ≠ 0) : b = c := by
  have he (y) (h : K.ψ y ≠ 0) := K.sub (K.support y (Complex.ofReal_ne_zero.mp h))
  exact congrArg Subtype.val (K.patch x ⟨b,hb⟩ ⟨c,hc⟩ (he _ hb') (he _ hc'))

theorem SpinKernel.signed_reindex (hk : (spinProject q).ker ≤ S)
    (a : bkAppendixGroup) (j : Fin (spinSheets q S)) (x : BKSpinGroup) :
    K.signed S a x =
      ∑ i : Fin (spinSheets q S), ∑' k : bkAppendixH3Subgroup (4*q),
        K.ψ ((spinSheetShift q S 1 i).val*k.val*(spinSheetShift q S a j).val⁻¹*x) := by
  let T := Fin (spinSheets q S) × bkAppendixH3Subgroup (4*q)
  let f (u : T) := (spinSheetShift q S 1 u.1).val*u.2.val*(spinSheetShift q S a j).val⁻¹
  have hm (u : T) : (f u)⁻¹ ∈ spinSignedCoset S a :=
    (spinSheetShift_corr hk a j _).mpr ⟨u.1,u.2,(inv_inv _).symm⟩
  let e (u : T) : spinSignedCoset S a := ⟨_,hm u⟩
  have hi : Function.Injective e := by
    rintro ⟨i,k⟩ ⟨l,r⟩ he
    have hh : f (i,k) = f (l,r) := inv_injective (congrArg Subtype.val he)
    have h : (spinSheetShift q S 1 i).val*k.val = (spinSheetShift q S 1 l).val*r.val :=
      mul_right_cancel hh
    have hil : i = l := by
      apply spinSheetShift_distinct q S 1
      rw [eq_mul_inv_iff_mul_eq.mpr h.symm,← mul_assoc,inv_mul_cancel_left]
      exact (bkAppendixH3Subgroup (4*q)).mul_mem k.property
        ((bkAppendixH3Subgroup (4*q)).inv_mem r.property)
    subst l
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have hs : Function.Surjective e := by
    intro g
    obtain ⟨i,k,h⟩ := (spinSheetShift_corr hk a j _).mp g.property
    exact ⟨(i,k),Subtype.ext ((congrArg Inv.inv h).trans (inv_inv _))⟩
  let E := Equiv.ofBijective e ⟨hi,hs⟩
  let w (u : T) := K.ψ (f u*x)
  have hw : Summable w := by
    apply summable_of_hasFiniteSupport
    apply Set.Subsingleton.finite
    intro b hb c hc
    have hf (u : T) : f u ∈ bkAppendixH3Subgroup 1 := by
      simpa using (bkAppendixH3Subgroup 1).inv_mem (spin_signed_mem (hm u))
    exact hi (Subtype.ext (congrArg Inv.inv (K.single x (hf b) (hf c) hb hc)))
  unfold SpinKernel.signed
  rw [← E.tsum_eq]
  have h : (fun u => K.ψ ((E u).val⁻¹*x)) = w := by
    funext u
    change K.ψ ((f u)⁻¹⁻¹*x) = _
    rw [inv_inv]
  rw [h,hw.tsum_prod,tsum_fintype]

end Kontorovich.ApollonianLocalGlobal
