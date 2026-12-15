module
public import Kontorovich.ApollonianLocalGlobal.SpinSheetNorm

/-! The two lists of sheets in (5.5) are S and aS in the finite image.
Their L² normalization is independent of the level and the coset. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace

def spinSheetShift (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (i : Fin (spinSheets q S)) : bkAppendixH3Subgroup 1 :=
  let u := (Finite.equivFin (S.map (spinProject q))).symm i
  let x := spinProject q a * u.val
  ⟨spinCoverRep (4*q) x,spinCoverRep_base _ _⟩

private theorem spinCoverRep_distinct (q : ℕ) (u v : BKAppendixQuotient q)
    (h : (spinCoverRep q u)⁻¹ * spinCoverRep q v ∈ bkAppendixH3Subgroup q) : u = v := by
  obtain ⟨w,hw,he⟩ := h
  have hh : w = u.property.choose⁻¹ * v.property.choose := by
    have hc : bkAppendixSpinEmbedding w = bkAppendixSpinEmbedding
        (u.property.choose⁻¹ * v.property.choose) := by
      rw [map_mul,map_inv]
      exact he
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    apply GaussianInt.toComplex_injective
    exact congrArg (fun z : BKSpinGroup => z i j) hc
  have hk : bkAppendixReduction q w = 1 := hw.2
  rw [hh,map_mul,map_inv,u.property.choose_spec.2,v.property.choose_spec.2] at hk
  exact Subtype.ext (inv_mul_eq_one.mp hk)

theorem spinSheetShift_distinct (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup)
    (a : bkAppendixGroup) (i j : Fin (spinSheets q S))
    (h : (spinSheetShift q S a i).val⁻¹ * (spinSheetShift q S a j).val ∈ bkAppendixH3Subgroup (4*q)) :
    i = j := by
  let e := (Finite.equivFin (S.map (spinProject q))).symm
  have he := spinCoverRep_distinct (4*q) (spinProject q a * (e i).val)
    (spinProject q a * (e j).val) h
  exact e.injective (Subtype.ext (mul_left_cancel he))

private theorem spinSheetShift_period (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup)
    (a : bkAppendixGroup) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) :
    ∃ (X : SpinLp (4*q) μ) (Y : SpinLp 1 μ)
      (D : SpinSheetData (4*q) (spinSheets q S) μ X Y),
      D.ψ = ψ ∧ D.shift = spinSheetShift q S a ∧ ‖X‖ = ‖hl.toLp ψ‖ ∧ ‖Y‖ = ‖hl.toLp ψ‖ := by
  have hp : 0 < spinSheets q S := Nat.card_pos
  exact spin_periodized_pair_norm ψ hm hl hu hp _ (spinSheetShift_distinct q S a)

theorem spin_periodized_coset (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup)
    (a : bkAppendixGroup) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (ψ : BKSpinGroup → ℂ) (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l) :
    ∃ (X Y : SpinLp (4*q) μ) (B : SpinLp 1 μ)
      (D : SpinSheetData (4*q) (spinSheets q S) μ X B)
      (E : SpinSheetData (4*q) (spinSheets q S) μ Y B),
      D.ψ = ψ ∧ E.ψ = ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
      ‖X‖ = ‖hl.toLp ψ‖ ∧ ‖Y‖ = ‖hl.toLp ψ‖ ∧ ‖B‖ = ‖hl.toLp ψ‖ ∧
      ∀ v : SpinLp 1 μ, let L := (spin_cover_operator (4*q) μ).choose
        ⟪L v,X⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,B⟫_ℂ ∧
        ⟪L v,Y⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,B⟫_ℂ := by
  obtain ⟨X,B,D,hD,hd,hx,hb⟩ := spinSheetShift_period q S 1 μ ψ hm hl hu
  obtain ⟨Y,C,E,hE,he,hy,_⟩ := spinSheetShift_period q S a μ ψ hm hl hu
  have hh : B = C := by
    apply Lp.ext
    have hu := D.base
    have hv := E.base
    rw [hD] at hu
    rw [hE] at hv
    exact hu.trans hv.symm
  subst C
  have hp : 0 < spinSheets q S := Nat.card_pos
  exact ⟨X,Y,B,D,E,hD,hE,hd,he,hx,hy,hb,fun v => ⟨D.pairing hp v,E.pairing hp v⟩⟩

end Kontorovich.ApollonianLocalGlobal
