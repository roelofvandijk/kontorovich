module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Varjú's signed real subgroup in Appendix A, equation (A.5). -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix
open Matrix

abbrev VarjuRealSL := SpecialLinearGroup (Fin 2) ℤ

def varjuUpper (b : ℤ) : VarjuRealSL :=
  SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) b

def varjuLower (c : ℤ) : VarjuRealSL :=
  SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) c

theorem varjuUpper_matrix (b : ℤ) : (varjuUpper b : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, b; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [varjuUpper, SpecialLinearGroup.transvection_coe]

theorem varjuLower_matrix (c : ℤ) : (varjuLower c : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [varjuLower, SpecialLinearGroup.transvection_coe]

def varjuRealGenerators : Set VarjuRealSL :=
  {varjuUpper 4, -varjuUpper 4, varjuLower 1, -varjuLower 1}

def varjuRealGenerated : Subgroup VarjuRealSL :=
  Subgroup.closure varjuRealGenerators

theorem varjuFour_upper_one : (4 : ℤ) ∣ (1 : VarjuRealSL) 0 1 := by
  change (4 : ℤ) ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  simp

theorem varjuFour_upper_mul (g h : VarjuRealSL)
    (hg : (4 : ℤ) ∣ g 0 1) (hh : (4 : ℤ) ∣ h 0 1) : (4 : ℤ) ∣ (g * h) 0 1 := by
  change (4 : ℤ) ∣ (g.1 * h.1) 0 1
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_left hg _)

theorem varjuFour_upper_inv (g : VarjuRealSL) (hg : (4 : ℤ) ∣ g 0 1) :
    (4 : ℤ) ∣ g⁻¹ 0 1 := by
  rw [SpecialLinearGroup.SL2_inv_expl g]
  change (4 : ℤ) ∣ -(g 0 1)
  exact dvd_neg.mpr hg

def varjuRealCongruence : Subgroup VarjuRealSL where
  carrier := {g | (4 : ℤ) ∣ g 0 1}
  one_mem' := varjuFour_upper_one
  mul_mem' := varjuFour_upper_mul _ _
  inv_mem' := varjuFour_upper_inv _

private theorem varjuTransvection_zpow {i j : Fin 2} (hij : i ≠ j) (b k : ℤ) :
    SpecialLinearGroup.transvection hij (b * k) =
      (SpecialLinearGroup.transvection hij b : VarjuRealSL) ^ k := by
  have hnat (n : ℕ) : SpecialLinearGroup.transvection hij (b * (n : ℤ)) =
      (SpecialLinearGroup.transvection hij b : VarjuRealSL) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.cast_succ, mul_add, mul_one, SpecialLinearGroup.transvection_add, ih, pow_succ]
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hnat n
  | negSucc n =>
      rw [zpow_negSucc, Int.negSucc_eq, mul_neg, ← SpecialLinearGroup.transvection_inv]
      congr 1
      simpa only [Nat.cast_succ] using hnat (n+1)

theorem varjuRealGenerated_elementary (k : ℤ) :
    varjuUpper (4 * k) ∈ varjuRealGenerated ∧ varjuLower k ∈ varjuRealGenerated ∧
      (-1 : VarjuRealSL) ∈ varjuRealGenerated := by
  have hu : varjuUpper 4 ∈ varjuRealGenerated :=
    Subgroup.subset_closure (by simp [varjuRealGenerators])
  have hl : varjuLower 1 ∈ varjuRealGenerated :=
    Subgroup.subset_closure (by simp [varjuRealGenerators])
  have hneg : -varjuUpper 4 ∈ varjuRealGenerated :=
    Subgroup.subset_closure (by simp [varjuRealGenerators])
  refine ⟨?_, ?_, ?_⟩
  · unfold varjuUpper
    rw [varjuTransvection_zpow]
    exact varjuRealGenerated.zpow_mem hu k
  · unfold varjuLower
    rw [← one_mul k, varjuTransvection_zpow]
    exact varjuRealGenerated.zpow_mem hl k
  · simpa only [neg_mul, mul_inv_cancel] using
      varjuRealGenerated.mul_mem hneg (varjuRealGenerated.inv_mem hu)

private theorem varjuRealGenerated_le : varjuRealGenerated ≤ varjuRealCongruence := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [varjuRealGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;>
    change (4 : ℤ) ∣ _ <;>
    simp [varjuUpper_matrix, varjuLower_matrix, SpecialLinearGroup.coe_neg]

/-- Euclidean division with a centered remainder, for either sign of the divisor. -/
private theorem varju_centered_remainder (a b : ℤ) (hb : b ≠ 0) :
    ∃ k : ℤ, 2 * (a + k * b).natAbs ≤ b.natAbs := by
  let r := a % b
  have hr₀ : 0 ≤ r := Int.emod_nonneg a hb
  have hr₁ : r < (b.natAbs : ℤ) := Int.emod_lt a hb
  have hdiv : r + b * (a / b) = a := Int.emod_add_mul_ediv a b
  have absle (x : ℤ) (hx : -(b.natAbs : ℤ) ≤ 2*x ∧ 2*x ≤ b.natAbs) :
      2*x.natAbs ≤ b.natAbs := by
    rcases Int.natAbs_eq x with h | h <;> omega
  by_cases h : 2*r ≤ (b.natAbs : ℤ)
  · refine ⟨-(a / b), absle _ ?_⟩
    have he : a + -(a / b) * b = r := by linear_combination -hdiv
    rw [he]
    omega
  · rcases Int.natAbs_eq b with hb₁ | hb₁
    · refine ⟨-(a / b) - 1, absle _ ?_⟩
      have he : a + (-(a / b) - 1) * b = r - b := by linear_combination -hdiv
      rw [he, hb₁]
      omega
    · refine ⟨-(a / b) + 1, absle _ ?_⟩
      have he : a + (-(a / b) + 1) * b = r + b := by linear_combination -hdiv
      rw [he, hb₁]
      omega

private theorem varjuReal_first_not_even (g : VarjuRealSL) (hg : g ∈ varjuRealCongruence) :
    ¬ (2 : ℤ) ∣ g 0 0 := by
  change (4 : ℤ) ∣ g 0 1 at hg
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two g.1).symm.trans g.2
  intro ha
  have hb : (2 : ℤ) ∣ g 0 1 := (by decide : (2 : ℤ) ∣ 4).trans hg
  have h : (2 : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
    dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  rw [hd] at h
  exact (by decide : ¬ (2 : ℤ) ∣ 1) h

private theorem varjuReal_triangular_mem (g : VarjuRealSL) (hg : g ∈ varjuRealCongruence)
    (hc : g 1 0 = 0) : g ∈ varjuRealGenerated := by
  change (4 : ℤ) ∣ g 0 1 at hg
  obtain ⟨k, hk⟩ := hg
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two g.1).symm.trans g.2
  rw [hc, mul_zero, sub_zero] at hd
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with ⟨ha, he⟩ | ⟨ha, he⟩
  · have hgu : g = varjuUpper (4 * k) := by
      apply Subtype.ext
      change g.1 = (varjuUpper (4*k)).1
      rw [varjuUpper_matrix]
      calc
        g.1 = !![g 0 0, g 0 1; g 1 0, g 1 1] := Matrix.eta_fin_two g.1
        _ = _ := by rw [ha, hk, hc, he]
    rw [hgu]
    exact (varjuRealGenerated_elementary k).1
  · have hgu : g = -varjuUpper (4 * -k) := by
      apply Subtype.ext
      change g.1 = (-varjuUpper (4 * -k)).1
      rw [SpecialLinearGroup.coe_neg, varjuUpper_matrix]
      calc
        g.1 = !![g 0 0, g 0 1; g 1 0, g 1 1] := Matrix.eta_fin_two g.1
        _ = _ := by
          rw [ha, hk, hc, he]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
    rw [hgu, ← neg_one_mul]
    exact varjuRealGenerated.mul_mem (varjuRealGenerated_elementary (-k)).2.2
      (varjuRealGenerated_elementary (-k)).1

/-- Equation (A.5), with the central sign included as in the
Appendix A generating set. -/
theorem varjuRealGenerated_eq_congruence : varjuRealGenerated = varjuRealCongruence := by
  refine le_antisymm varjuRealGenerated_le ?_
  have haux (n : ℕ) : ∀ g : VarjuRealSL, (g 0 0).natAbs = n →
      g ∈ varjuRealCongruence → g ∈ varjuRealGenerated := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g hn hg
      have hodd := varjuReal_first_not_even g hg
      have ha : g 0 0 ≠ 0 := by
        intro h
        exact hodd (h.symm ▸ dvd_zero _)
      have hoddAbs : ¬ 2 ∣ (g 0 0).natAbs := by
        intro h
        exact hodd (Int.natAbs_dvd_natAbs.mp (show (2 : ℤ).natAbs ∣ (g 0 0).natAbs from h))
      obtain ⟨k, hk⟩ := varju_centered_remainder (g 1 0) (g 0 0) ha
      let g₁ := varjuLower k * g
      have hL := (varjuRealGenerated_elementary k).2.1
      have hg₁ : g₁ ∈ varjuRealCongruence :=
        varjuRealCongruence.mul_mem (varjuRealGenerated_le hL) hg
      have hc₁ : g₁ 1 0 = g 1 0 + k * g 0 0 := by
        change ((varjuLower k).1 * g.1) 1 0 = _
        rw [varjuLower_matrix, Matrix.mul_apply, Fin.sum_univ_two]
        simp [add_comm]
      suffices h₁ : g₁ ∈ varjuRealGenerated by
        simpa [g₁, mul_assoc] using
          varjuRealGenerated.mul_mem (varjuRealGenerated.inv_mem hL) h₁
      by_cases hc : g₁ 1 0 = 0
      · exact varjuReal_triangular_mem g₁ hg₁ hc
      · obtain ⟨l, hl⟩ := varju_centered_remainder (g₁ 0 0) (4 * g₁ 1 0)
          (mul_ne_zero (by decide : (4 : ℤ) ≠ 0) hc)
        let g₂ := varjuUpper (4 * l) * g₁
        have hU := (varjuRealGenerated_elementary l).1
        have hg₂ : g₂ ∈ varjuRealCongruence :=
          varjuRealCongruence.mul_mem (varjuRealGenerated_le hU) hg₁
        have ha₂ : g₂ 0 0 = g₁ 0 0 + l * (4 * g₁ 1 0) := by
          change ((varjuUpper (4 * l)).1 * g₁.1) 0 0 = _
          rw [varjuUpper_matrix, Matrix.mul_apply, Fin.sum_univ_two]
          simp
          ring
        have hlt : (g₂ 0 0).natAbs < n := by
          rw [ha₂]
          rw [Int.natAbs_mul, show (4 : ℤ).natAbs = 4 by decide] at hl
          rw [← hc₁] at hk
          omega
        have h₂ := ih _ hlt g₂ rfl hg₂
        simpa [g₂, mul_assoc] using
          varjuRealGenerated.mul_mem (varjuRealGenerated.inv_mem hU) h₂
  exact fun g hg => haux _ g rfl hg

/-- The arithmetic input to Selberg in both signed models of (A.5). -/
theorem varjuRealGenerated_contains_level_four :
    (SpecialLinearGroup.map (Int.castRingHom (ZMod 4)) :
      VarjuRealSL →* SpecialLinearGroup (Fin 2) (ZMod 4)).ker ≤ varjuRealGenerated := by
  rw [varjuRealGenerated_eq_congruence]
  intro g hg
  have he := MonoidHom.mem_ker.mp hg
  have hz := congrArg (fun x : SpecialLinearGroup (Fin 2) (ZMod 4) => x 0 1) he
  change ((g 0 1 : ℤ) : ZMod 4) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 1 at hz
  change (4 : ℤ) ∣ g 0 1
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 1) 4).mp (by simpa using hz)

private theorem varjuRealGenerated_finiteIndex : varjuRealGenerated.FiniteIndex :=
  Subgroup.finiteIndex_of_le varjuRealGenerated_contains_level_four

end Kontorovich.ApollonianLocalGlobal
