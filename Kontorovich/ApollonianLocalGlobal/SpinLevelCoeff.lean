module
public import Kontorovich.ApollonianLocalGlobal.SpinSheetSum
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace

variable {μ : Measure BKSpinGroup} (K : SpinKernel μ) {q : ℕ} [NeZero q]
  {S : Subgroup bkAppendixGroup}
local instance spinLevelBorel : BorelSpace BKSpinGroup := ⟨rfl⟩



private theorem SpinKernel.sheetSum_right [μ.IsHaarMeasure] {X : SpinLp (4*q) μ} {B : SpinLp 1 μ}
    (D : SpinSheetData (4*q) (spinSheets q S) μ X B) (hD : D.ψ = K.ψ)
    (hd : D.shift = spinSheetShift q S 1) (g : BKSpinGroup) :
    ⇑((spinRegular (4*q) μ).operator g (∑ i, D.sheet i)) =ᵐ[μ.restrict (spinDomain (4*q))]
      fun y => K.sheetSum q S (y*g) := by
  rw [map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i) := spinPeriod_right (4*q) μ _ _ (D.period i) g
  simp only [hD,hd] at h
  filter_upwards [ae_all_iff.mpr h] with y hy
  simp only [Finset.sum_apply,hy,SpinKernel.sheetSum,spinPeriod,mul_assoc]

theorem SpinKernel.level_eq [μ.IsHaarMeasure] (hk : (spinProject q).ker ≤ S)
    (a : bkAppendixGroup) (g : BKSpinGroup) :
    (K.level q S a).coefficient g = ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ := by
  obtain ⟨D,E,hD,hE,hd,he,_,_⟩ := K.data q S a
  obtain ⟨hm,⟨C,hb⟩,hi⟩ := K.sheetSum_bounded hk
  let ρ := spinRegular (4*q) μ
  let X := ∑ i, D.sheet i
  let w (y : BKSpinGroup) := K.sheetSum q S (y*g)
  let I := ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ
  have hn (k : bkAppendixH3Subgroup (4*q)) (x : BKSpinGroup) : w (k.val*x) = w x := by
    unfold w
    rw [mul_assoc,hi]
  have h (j) : ⟪ρ.operator g X,E.sheet j⟫_ℂ = I := by
    have hv := E.period j
    rw [hE,he] at hv
    have hh := K.unfold_pair (4*q) (ρ.operator g X) (E.sheet j) w
      (hm.comp (measurable_mul_const g)) C (fun y => hb _) hn (K.sheetSum_right D hD hd g)
      (spinSheetShift q S a j).val hv
    simpa only [w,mul_assoc,K.sheetSum_eq hk,I] using hh
  let c := (Real.sqrt (spinSheets q S))⁻¹
  have hnorm (u v : SpinLp (4*q) μ) :
      ⟪ρ.operator g (c • u),c • v⟫_ℂ = (c*c) • ⟪ρ.operator g u,v⟫_ℂ := by
    change ⟪ρ.operator g ((c:ℂ) • u),(c:ℂ) • v⟫_ℂ = _
    rw [map_smul]; (erw [inner_smul_real_left,inner_smul_real_right,mul_smul]; (dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); (expose_names;
                                                                                                                                                                                                       exact mul_left_comm ↑(Real.instInv.1 √↑(spinSheets q S)) ↑(Real.instInv.1 √↑(spinSheets q S)) ⟪(ρ.operator g) u, v⟫_ℂ))
  unfold SpinSmoothPair.coefficient
  rw [D.normalized,E.normalized,hnorm,inner_sum]
  change (c*c) • (∑ j, ⟪ρ.operator g X,E.sheet j⟫_ℂ) = I
  have hp : 0 < spinSheets q S := Nat.card_pos
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ,← mul_smul,← sq]
  unfold c
  rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity),one_smul]

theorem SpinKernel.signed_base (x : BKSpinGroup) :
    K.signed ⊤ 1 x = spinPeriod 1 K.ψ x := by
  have he : spinSignedCoset ⊤ 1 = (bkAppendixH3Subgroup 1 : Set BKSpinGroup) := by
    ext g
    constructor
    · exact spin_signed_mem
    intro hg
    change g ∈ bkAppendixH3Subgroup 1 at hg
    rw [spin_level_one] at hg
    obtain ⟨b,hb,rfl⟩ := hg
    exact ⟨⟨b,hb⟩,Subgroup.mem_top _,rfl⟩
  unfold SpinKernel.signed
  rw [he]
  exact (Equiv.inv (bkAppendixH3Subgroup 1)).tsum_eq (fun k => K.ψ (k.val*x))

end Kontorovich.ApollonianLocalGlobal
