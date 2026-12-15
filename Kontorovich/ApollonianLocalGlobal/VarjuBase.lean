module

public import Kontorovich.ApollonianLocalGlobal.VarjuBasePivot

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix

private theorem varju_base_residue_card (q : ℕ) [NeZero q] : Nat.card (BKGaussianResidue q) ≤ q^2 := by
  let F : ZMod q × ZMod q → BKGaussianResidue q :=
    fun z => Ideal.Quotient.mk _ ⟨z.1.val, z.2.val⟩
  have hs : Function.Surjective F := by
    intro b
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := bkGaussianLevelIdeal q) b
    refine ⟨((z.re : ZMod q), (z.im : ZMod q)), ?_⟩
    unfold F
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, bkGaussianLevelIdeal, Ideal.mem_span_singleton,
      ← Int.cast_natCast q, Zsqrtd.intCast_dvd]
    constructor
    · rw [Zsqrtd.re_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
    · rw [Zsqrtd.im_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp
  calc
    _ ≤ Nat.card (ZMod q × ZMod q) := Nat.card_le_card_of_surjective F hs
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, pow_two]

/-- Base level `2⁷`. The pivot count is smaller than the ambient matrix count. -/
private theorem varju_base_quotient_card_two :
    Fintype.card (BKAppendixQuotient 128) ≤ 2 * ((128 : ℕ)^2)^3 := by
  let R := BKGaussianResidue 128
  let : Finite R := bkGaussianResidue_finite 128
  let : Fintype R := Fintype.ofFinite R
  let : Fintype (SpecialLinearGroup (Fin 2) R) := Fintype.ofFinite _
  have hR : Fintype.card R ≤ 128^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact varju_base_residue_card 128
  have hSL := varjuBase_sl2_card_le_of_top_row_units R varjuBase_top_row_unit
  have hQ : Fintype.card (BKAppendixQuotient 128) ≤ Fintype.card (SpecialLinearGroup (Fin 2) R) :=
    Fintype.card_le_of_injective (fun g : BKAppendixQuotient 128 => g.val) Subtype.val_injective
  exact hQ.trans (hSL.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR 3)))

theorem varju_base_card_two : Fintype.card (BKAppendixQuotient 128) + 3 ≤ 10^13 := by
  calc
    _ ≤ 2*((128 : ℕ)^2)^3 + 3 := Nat.add_le_add_right varju_base_quotient_card_two 3
    _ ≤ _ := by decide

/-- Base level `3`. The ambient two-by-two matrix count suffices. -/
theorem varju_base_card_three : Fintype.card (BKAppendixQuotient 3) + 3 ≤ 10^13 := by
  let R := BKGaussianResidue 3
  let : Finite R := bkGaussianResidue_finite 3
  let f (g : BKAppendixQuotient 3) : Fin 2 → Fin 2 → R := fun i j => g.val i j
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    ext i j
    exact congrFun (congrFun he i) j
  have hQ : Fintype.card (BKAppendixQuotient 3) ≤ Nat.card (Fin 2 → Fin 2 → R) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin] at hQ
  calc
    _ ≤ (((3 : ℕ)^2)^2)^2 + 3 := Nat.add_le_add_right
      (hQ.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left (varju_base_residue_card 3) 2) 2)) 3
    _ ≤ _ := by decide

private theorem varju_base_card (p : ℕ) (hp : p = 2 ∨ p = 3) :
    let q := if p = 2 then 128 else 3
    letI : NeZero q := ⟨by dsimp only [q]; split <;> decide⟩
    Fintype.card (BKAppendixQuotient q) + 3 ≤ 10^13 := by
  rcases hp with rfl | rfl
  · exact varju_base_card_two
  · exact varju_base_card_three

end Kontorovich.ApollonianLocalGlobal
