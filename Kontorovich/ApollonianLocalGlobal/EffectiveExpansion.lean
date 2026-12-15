module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapMain
public import Kontorovich.ApollonianLocalGlobal.VarjuFinal
public import Kontorovich.ApollonianLocalGlobal.VarjuModels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit positive rational congruence expansion constant `varjuExplicitGap`
for Varjú's Theorem A.1, obtained from Selberg's `3/16` gap via explicit Brooks
test-function constants and six coset representatives for `varjuRealGenerated` with cocycle words of length at most two. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical Matrix
open Matrix

/-- The 6 explicit coset representatives of `varjuRealGenerated = {g | 4 ∣ g 0 1}` in `SL(2, ℤ)`. -/
def varjuCosetRep (i : Fin 6) : SpecialLinearGroup (Fin 2) ℤ :=
  match i with
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.T
  | 3 => ⟨!![1, 1; 1, 2], by decide⟩
  | 4 => ⟨!![0, -1; 1, 1], by decide⟩
  | 5 => ⟨!![1, 2; 0, 1], by decide⟩

/-- Coset index in `Fin 6` determined by the second column modulo 4. -/
def varjuCosetIdx (g : SpecialLinearGroup (Fin 2) ℤ) : Fin 6 :=
  let b := g 0 1 % 4
  let d := g 1 1 % 4
  if b = 0 then 0
  else if d = 0 then 1
  else if b = 2 then 5
  else if b = d then 2
  else if (b + d) % 4 = 0 then 4
  else 3

private theorem sl2_col2_not_both_even (g : SpecialLinearGroup (Fin 2) ℤ) :
    ¬ (g 0 1 % 2 = 0 ∧ g 1 1 % 2 = 0) := by
  intro ⟨hb, hd⟩
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  have h1 : (g 0 0 * g 1 1) % 2 = 0 := by rw [Int.mul_emod, hd]; simp
  have h2 : (g 0 1 * g 1 0) % 2 = 0 := by rw [Int.mul_emod, hb]; simp
  omega

theorem varjuCosetRep_inv_mul_mem (g : SpecialLinearGroup (Fin 2) ℤ) :
    (varjuCosetRep (varjuCosetIdx g))⁻¹ * g ∈ varjuRealGenerated := by
  rw [varjuRealGenerated_eq_congruence]
  change (4 : ℤ) ∣ ((varjuCosetRep (varjuCosetIdx g))⁻¹ * g) 0 1
  have hcol := sl2_col2_not_both_even g
  have h01 (r : SpecialLinearGroup (Fin 2) ℤ) :
      ((r⁻¹ * g : SpecialLinearGroup (Fin 2) ℤ) 0 1) = r 1 1 * g 0 1 - r 0 1 * g 1 1 := by
    change (r⁻¹.1 * g.1) 0 1 = _
    rw [SpecialLinearGroup.SL2_inv_expl r, Matrix.mul_apply, Fin.sum_univ_two]
    simp; ring
  rw [h01]
  have hdiv : ∀ x : ℤ, x % 4 = 0 → (4 : ℤ) ∣ x := fun x hx => Int.dvd_of_emod_eq_zero hx
  apply hdiv
  dsimp only [varjuCosetIdx]
  split_ifs with h0 h1 h2 h3 h4
  · simp [varjuCosetRep]; omega
  · simp [varjuCosetRep, ModularGroup.S]; omega
  · simp [varjuCosetRep]; omega
  · simp [varjuCosetRep, ModularGroup.T]; omega
  · simp [varjuCosetRep]; omega
  · simp [varjuCosetRep]; omega

theorem varjuCosetIdx_mul_mem {g h : SpecialLinearGroup (Fin 2) ℤ} (hh : h ∈ varjuRealGenerated) :
    varjuCosetIdx (g * h) = varjuCosetIdx g := by
  rw [varjuRealGenerated_eq_congruence] at hh
  have hh01 : (4 : ℤ) ∣ h 0 1 := hh
  have hdet_h : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact h.property
  have hd_odd : h 1 1 % 4 = 1 ∨ h 1 1 % 4 = 3 := by
    rcases hh01 with ⟨k, hk⟩
    have h4k : (h 0 1 * h 1 0) % 2 = 0 := by
      rw [hk, show 4 * k * h 1 0 = 2 * (2 * k * h 1 0) by ring]
      exact Int.mul_emod_right _ _
    have hprod_odd : (h 0 0 * h 1 1) % 2 = 1 := by omega
    have hodd : h 1 1 % 2 = 1 := by
      by_contra hne
      have h0 : h 1 1 % 2 = 0 := by omega
      have : (h 0 0 * h 1 1) % 2 = 0 := by rw [Int.mul_emod, h0]; simp
      omega
    omega
  have hb_eq : (g * h) 0 1 % 4 = (g 0 1 * h 1 1) % 4 := by
    change (g.1 * h.1) 0 1 % 4 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hh01 with ⟨k, hk⟩
    rw [hk]
    have : g 0 0 * (4 * k) + g 0 1 * h 1 1 = g 0 1 * h 1 1 + 4 * (g 0 0 * k) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hd_eq : (g * h) 1 1 % 4 = (g 1 1 * h 1 1) % 4 := by
    change (g.1 * h.1) 1 1 % 4 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hh01 with ⟨k, hk⟩
    rw [hk]
    have : g 1 0 * (4 * k) + g 1 1 * h 1 1 = g 1 1 * h 1 1 + 4 * (g 1 0 * k) := by ring
    rw [this, Int.add_mul_emod_self_left]
  have hcol := sl2_col2_not_both_even g
  dsimp only [varjuCosetIdx]
  rw [hb_eq, hd_eq]
  rcases hd_odd with hd1 | hd3
  · have hb1 : g 0 1 * h 1 1 % 4 = g 0 1 % 4 := by
      rw [Int.mul_emod, hd1, mul_one, Int.emod_emod]
    have hd1' : g 1 1 * h 1 1 % 4 = g 1 1 % 4 := by
      rw [Int.mul_emod, hd1, mul_one, Int.emod_emod]
    rw [hb1, hd1']
  · have hb3 : g 0 1 * h 1 1 % 4 = (3 * (g 0 1 % 4)) % 4 := by
      rw [Int.mul_emod, hd3, mul_comm]
    have hd3' : g 1 1 * h 1 1 % 4 = (3 * (g 1 1 % 4)) % 4 := by
      rw [Int.mul_emod, hd3, mul_comm]
    rw [hb3, hd3']
    split_ifs <;> first | rfl | omega

def varjuSrep : SpecialLinearGroup (Fin 2) ℤ ⧸ varjuRealGenerated → SpecialLinearGroup (Fin 2) ℤ :=
  Quotient.lift (fun g => varjuCosetRep (varjuCosetIdx g)) fun a b hab => by
    have hmem : a⁻¹ * b ∈ varjuRealGenerated := QuotientGroup.leftRel_apply.mp hab
    have hmul : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    rw [← hmul, varjuCosetIdx_mul_mem hmem]

theorem varjuSrep_eq_mk (c : SpecialLinearGroup (Fin 2) ℤ ⧸ varjuRealGenerated) :
    c = QuotientGroup.mk (varjuSrep c) := by
  refine Quotient.inductionOn' c fun g => ?_
  change QuotientGroup.mk g = QuotientGroup.mk (varjuCosetRep (varjuCosetIdx g))
  symm
  rw [QuotientGroup.eq]
  exact varjuCosetRep_inv_mul_mem g

theorem varjuSrep_one : varjuSrep (QuotientGroup.mk 1) = 1 := by
  change varjuCosetRep (varjuCosetIdx 1) = 1
  decide

private theorem varjuRealBaseIn_mem_symm (j : Fin 2) :
    varjuRealBaseIn j ∈ varjuRealSymmetricGenerators :=
  Finset.mem_image.mpr ⟨(j, false, false), Finset.mem_univ _, rfl⟩

private theorem varjuRealBaseIn_inv_mem_symm (j : Fin 2) :
    (varjuRealBaseIn j)⁻¹ ∈ varjuRealSymmetricGenerators :=
  Finset.mem_image.mpr ⟨(j, true, false), Finset.mem_univ _, rfl⟩

private theorem varjuRealSignedBaseIn_mem_symm (j : Fin 2) :
    varjuRealSignedBaseIn j ∈ varjuRealSymmetricGenerators :=
  Finset.mem_image.mpr ⟨(j, false, true), Finset.mem_univ _, rfl⟩

private theorem varjuRealSignedBaseIn_inv_mem_symm (j : Fin 2) :
    (varjuRealSignedBaseIn j)⁻¹ ∈ varjuRealSymmetricGenerators :=
  Finset.mem_image.mpr ⟨(j, true, true), Finset.mem_univ _, rfl⟩

theorem varju_cocycle_word_le_two :
    ∀ s ∈ sl2StandardGen, ∀ c₀ : SpecialLinearGroup (Fin 2) ℤ ⧸ varjuRealGenerated,
      ∃ l : List varjuRealGenerated, (∀ x ∈ l, x ∈ varjuRealSymmetricGenerators) ∧
        (l.prod : SpecialLinearGroup (Fin 2) ℤ) = (varjuSrep c₀)⁻¹ * s * varjuSrep (s⁻¹ • c₀) ∧
        l.length ≤ 2 := by
  let uP : varjuRealGenerated := varjuRealBaseIn 0
  let uPi : varjuRealGenerated := (varjuRealBaseIn 0)⁻¹
  let uN : varjuRealGenerated := varjuRealSignedBaseIn 0
  let uNi : varjuRealGenerated := (varjuRealSignedBaseIn 0)⁻¹
  let lP : varjuRealGenerated := varjuRealBaseIn 1
  let lPi : varjuRealGenerated := (varjuRealBaseIn 1)⁻¹
  let lN : varjuRealGenerated := varjuRealSignedBaseIn 1
  have huP : uP ∈ varjuRealSymmetricGenerators := varjuRealBaseIn_mem_symm 0
  have huPi : uPi ∈ varjuRealSymmetricGenerators := varjuRealBaseIn_inv_mem_symm 0
  have huN : uN ∈ varjuRealSymmetricGenerators := varjuRealSignedBaseIn_mem_symm 0
  have huNi : uNi ∈ varjuRealSymmetricGenerators := varjuRealSignedBaseIn_inv_mem_symm 0
  have hlP : lP ∈ varjuRealSymmetricGenerators := varjuRealBaseIn_mem_symm 1
  have hlPi : lPi ∈ varjuRealSymmetricGenerators := varjuRealBaseIn_inv_mem_symm 1
  have hlN : lN ∈ varjuRealSymmetricGenerators := varjuRealSignedBaseIn_mem_symm 1
  have hinv_m (g : SpecialLinearGroup (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) (h : g.1 = M) :
      g⁻¹.1 = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    rw [SpecialLinearGroup.coe_inv, h, Matrix.adjugate_fin_two]
  have huP_m : (uP : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, 4; 0, 1] := varjuUpper_matrix 4
  have huPi_m : (uPi : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, -4; 0, 1] := by
    change (varjuUpper 4)⁻¹.1 = _; rw [hinv_m _ _ (varjuUpper_matrix 4)]; decide
  have huN_m : (uN : SpecialLinearGroup (Fin 2) ℤ).1 = !![-1, -4; 0, -1] := by
    change (-varjuUpper 4).1 = _; rw [SpecialLinearGroup.coe_neg, varjuUpper_matrix]; decide
  have huNi_m : (uNi : SpecialLinearGroup (Fin 2) ℤ).1 = !![-1, 4; 0, -1] := by
    rw [show (uNi : SpecialLinearGroup (Fin 2) ℤ) = (uN : SpecialLinearGroup (Fin 2) ℤ)⁻¹ from rfl,
      hinv_m _ _ huN_m]; decide
  have hlP_m : (lP : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, 0; 1, 1] := varjuLower_matrix 1
  have hlPi_m : (lPi : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, 0; -1, 1] := by
    change (varjuLower 1)⁻¹.1 = _; rw [hinv_m _ _ (varjuLower_matrix 1)]; decide
  have hlN_m : (lN : SpecialLinearGroup (Fin 2) ℤ).1 = !![-1, 0; -1, -1] := by
    change (-varjuLower 1).1 = _; rw [SpecialLinearGroup.coe_neg, varjuLower_matrix]; decide
  have hS_m : (ModularGroup.S : SpecialLinearGroup (Fin 2) ℤ).1 = !![0, -1; 1, 0] := rfl
  have hSi_m : (ModularGroup.S⁻¹ : SpecialLinearGroup (Fin 2) ℤ).1 = !![0, 1; -1, 0] := by
    rw [hinv_m _ _ hS_m]; decide
  have hT_m : (ModularGroup.T : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, 1; 0, 1] := rfl
  have hTi_m : (ModularGroup.T⁻¹ : SpecialLinearGroup (Fin 2) ℤ).1 = !![1, -1; 0, 1] := by
    rw [hinv_m _ _ hT_m]; decide
  have hr0_m : (varjuCosetRep 0).1 = !![1, 0; 0, 1] := by decide
  have hr1_m : (varjuCosetRep 1).1 = !![0, -1; 1, 0] := rfl
  have hr2_m : (varjuCosetRep 2).1 = !![1, 1; 0, 1] := rfl
  have hr3_m : (varjuCosetRep 3).1 = !![1, 1; 1, 2] := rfl
  have hr4_m : (varjuCosetRep 4).1 = !![0, -1; 1, 1] := rfl
  have hr5_m : (varjuCosetRep 5).1 = !![1, 2; 0, 1] := rfl
  have hcheck0 : ∀ (s : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 6),
      varjuCosetIdx (s⁻¹ * varjuCosetRep i) = j →
      (1 : Matrix (Fin 2) (Fin 2) ℤ) = ((varjuCosetRep i)⁻¹.1 * s.1) * (varjuCosetRep j).1 →
      ∃ l : List varjuRealGenerated, (∀ x ∈ l, x ∈ varjuRealSymmetricGenerators) ∧
        (l.prod : SpecialLinearGroup (Fin 2) ℤ) =
          (varjuCosetRep i)⁻¹ * s * varjuCosetRep (varjuCosetIdx (s⁻¹ * varjuCosetRep i)) ∧
        l.length ≤ 2 := fun s i j hij h =>
    ⟨[], by simp, by rw [hij]; apply Subtype.ext; simpa [SpecialLinearGroup.coe_mul] using h, by simp⟩
  have hcheck1 : ∀ (s : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 6) (a : varjuRealGenerated),
      a ∈ varjuRealSymmetricGenerators →
      varjuCosetIdx (s⁻¹ * varjuCosetRep i) = j →
      (a : SpecialLinearGroup (Fin 2) ℤ).1 = ((varjuCosetRep i)⁻¹.1 * s.1) * (varjuCosetRep j).1 →
      ∃ l : List varjuRealGenerated, (∀ x ∈ l, x ∈ varjuRealSymmetricGenerators) ∧
        (l.prod : SpecialLinearGroup (Fin 2) ℤ) =
          (varjuCosetRep i)⁻¹ * s * varjuCosetRep (varjuCosetIdx (s⁻¹ * varjuCosetRep i)) ∧
        l.length ≤ 2 := fun s i j a ha hij h =>
    ⟨[a], by simp [ha], by rw [hij]; apply Subtype.ext; simpa [SpecialLinearGroup.coe_mul] using h, by simp⟩
  have hcheck2 : ∀ (s : SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 6) (a b : varjuRealGenerated),
      a ∈ varjuRealSymmetricGenerators → b ∈ varjuRealSymmetricGenerators →
      varjuCosetIdx (s⁻¹ * varjuCosetRep i) = j →
      (a : SpecialLinearGroup (Fin 2) ℤ).1 * (b : SpecialLinearGroup (Fin 2) ℤ).1 =
        ((varjuCosetRep i)⁻¹.1 * s.1) * (varjuCosetRep j).1 →
      ∃ l : List varjuRealGenerated, (∀ x ∈ l, x ∈ varjuRealSymmetricGenerators) ∧
        (l.prod : SpecialLinearGroup (Fin 2) ℤ) =
          (varjuCosetRep i)⁻¹ * s * varjuCosetRep (varjuCosetIdx (s⁻¹ * varjuCosetRep i)) ∧
        l.length ≤ 2 := fun s i j a b ha hb hij h =>
    ⟨[a, b], by simp [ha, hb], by rw [hij]; apply Subtype.ext; simpa [SpecialLinearGroup.coe_mul] using h, by simp⟩
  intro s hs c₀
  refine Quotient.inductionOn' c₀ fun g => ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin 6, varjuCosetIdx g = i := ⟨varjuCosetIdx g, rfl⟩
  have hc_eq : (QuotientGroup.mk g : SpecialLinearGroup (Fin 2) ℤ ⧸ varjuRealGenerated) =
      QuotientGroup.mk (varjuCosetRep i) := by
    symm; rw [QuotientGroup.eq, ← hi]; exact varjuCosetRep_inv_mul_mem g
  have hsrep1 : varjuSrep (QuotientGroup.mk g) = varjuCosetRep i := by
    change varjuCosetRep (varjuCosetIdx g) = _; rw [hi]
  have hsrep2 : varjuSrep (s⁻¹ • QuotientGroup.mk g) =
      varjuCosetRep (varjuCosetIdx (s⁻¹ * varjuCosetRep i)) := by
    rw [hc_eq]; rfl
  rw [hsrep1, hsrep2]
  have hidx_eval (M : SpecialLinearGroup (Fin 2) ℤ) (N : Matrix (Fin 2) (Fin 2) ℤ) (hMN : M.1 = N) :
      varjuCosetIdx M = (let b := N 0 1 % 4; let d := N 1 1 % 4;
        if b = 0 then 0 else if d = 0 then 1 else if b = 2 then 5
        else if b = d then 2 else if (b + d) % 4 = 0 then 4 else 3) := by
    unfold varjuCosetIdx; rw [← hMN]
  simp only [sl2StandardGen, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> fin_cases i
  -- s = T
  · exact hcheck1 _ 0 4 lP hlP (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr0_m])]; decide) (by rw [hlP_m, hinv_m _ _ hr0_m, hT_m, hr4_m]; decide)
  · exact hcheck1 _ 1 1 lPi hlPi (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr1_m])]; decide) (by rw [hlPi_m, hinv_m _ _ hr1_m, hT_m, hr1_m]; decide)
  · exact hcheck0 _ 2 0 (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr2_m])]; decide) (by rw [hinv_m _ _ hr2_m, hT_m, hr0_m]; decide)
  · exact hcheck2 _ 3 3 uPi lN huPi hlN (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr3_m])]; decide) (by rw [huPi_m, hlN_m, hinv_m _ _ hr3_m, hT_m, hr3_m]; decide)
  · exact hcheck2 _ 4 5 lPi uP hlPi huP (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr4_m])]; decide) (by rw [hlPi_m, huP_m, hinv_m _ _ hr4_m, hT_m, hr5_m]; decide)
  · exact hcheck0 _ 5 2 (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hTi_m, hr5_m])]; decide) (by rw [hinv_m _ _ hr5_m, hT_m, hr2_m]; decide)
  -- s = T⁻¹
  · exact hcheck0 _ 0 2 (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr0_m])]; decide) (by rw [hinv_m _ _ hr0_m, hTi_m, hr2_m]; decide)
  · exact hcheck1 _ 1 1 lP hlP (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr1_m])]; decide) (by rw [hlP_m, hinv_m _ _ hr1_m, hTi_m, hr1_m]; decide)
  · exact hcheck0 _ 2 5 (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr2_m])]; decide) (by rw [hinv_m _ _ hr2_m, hTi_m, hr5_m]; decide)
  · exact hcheck2 _ 3 3 lPi uN hlPi huN (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr3_m])]; decide) (by rw [hlPi_m, huN_m, hinv_m _ _ hr3_m, hTi_m, hr3_m]; decide)
  · exact hcheck1 _ 4 0 lPi hlPi (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr4_m])]; decide) (by rw [hlPi_m, hinv_m _ _ hr4_m, hTi_m, hr0_m]; decide)
  · exact hcheck2 _ 5 4 uPi lP huPi hlP (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hT_m, hr5_m])]; decide) (by rw [huPi_m, hlP_m, hinv_m _ _ hr5_m, hTi_m, hr4_m]; decide)
  -- s = S
  · exact hcheck2 _ 0 1 uP uNi huP huNi (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr0_m])]; decide) (by rw [huP_m, huNi_m, hinv_m _ _ hr0_m, hS_m, hr1_m]; decide)
  · exact hcheck0 _ 1 0 (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr1_m])]; decide) (by rw [hinv_m _ _ hr1_m, hS_m, hr0_m]; decide)
  · exact hcheck2 _ 2 4 uP uNi huP huNi (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr2_m])]; decide) (by rw [huP_m, huNi_m, hinv_m _ _ hr2_m, hS_m, hr4_m]; decide)
  · exact hcheck2 _ 3 5 lPi uN hlPi huN (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr3_m])]; decide) (by rw [hlPi_m, huN_m, hinv_m _ _ hr3_m, hS_m, hr5_m]; decide)
  · exact hcheck0 _ 4 2 (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr4_m])]; decide) (by rw [hinv_m _ _ hr4_m, hS_m, hr2_m]; decide)
  · exact hcheck2 _ 5 3 uPi lP huPi hlP (by rw [hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hSi_m, hr5_m])]; decide) (by rw [huPi_m, hlP_m, hinv_m _ _ hr5_m, hS_m, hr3_m]; decide)
  -- s = S⁻¹
  · exact hcheck0 _ 0 1 (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr0_m])]; decide) (by rw [hinv_m _ _ hr0_m, hSi_m, hr1_m]; decide)
  · exact hcheck2 _ 1 0 uP uNi huP huNi (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr1_m])]; decide) (by rw [huP_m, huNi_m, hinv_m _ _ hr1_m, hSi_m, hr0_m]; decide)
  · exact hcheck0 _ 2 4 (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr2_m])]; decide) (by rw [hinv_m _ _ hr2_m, hSi_m, hr4_m]; decide)
  · exact hcheck2 _ 3 5 lPi uP hlPi huP (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr3_m])]; decide) (by rw [hlPi_m, huP_m, hinv_m _ _ hr3_m, hSi_m, hr5_m]; decide)
  · exact hcheck2 _ 4 2 uP uNi huP huNi (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr4_m])]; decide) (by rw [huP_m, huNi_m, hinv_m _ _ hr4_m, hSi_m, hr2_m]; decide)
  · exact hcheck2 _ 5 3 uPi lN huPi hlN (by rw [inv_inv, hidx_eval _ _ (by rw [SpecialLinearGroup.coe_mul, hS_m, hr5_m])]; decide) (by rw [huPi_m, hlN_m, hinv_m _ _ hr5_m, hSi_m, hr3_m]; decide)

/-- Explicit positive rational Dirichlet gap for `varjuRealGenerated` congruence quotients. -/
def varjuRealExplicitGap : ℚ := sl2BrooksExplicitGap / 256

theorem varjuRealExplicitGap_pos : (0 : ℚ) < varjuRealExplicitGap := by
  unfold varjuRealExplicitGap
  exact div_pos sl2BrooksExplicitGap_pos (by norm_num)

theorem varjuReal_congruence_gap_explicit :
    ∀ (q : ℕ) [NeZero q],
      HasDirichletGap (sl2CongruenceGenerators varjuRealGenerated varjuRealSymmetricGenerators q)
        (varjuRealExplicitGap : ℝ) := by
  have hS_ne : varjuRealSymmetricGenerators.Nonempty := Finset.univ_nonempty.image _
  have hS_card : (varjuRealSymmetricGenerators.card : ℝ) ≤ 8 := by
    have hle : varjuRealSymmetricGenerators.card ≤ 8 := by
      unfold varjuRealSymmetricGenerators
      exact Finset.card_image_le.trans (by simp)
    exact_mod_cast hle
  have hbase := selberg_brooks_congruence_gap_explicit
    (δ₀ := (sl2BrooksExplicitGap : ℝ)) (by exact_mod_cast sl2BrooksExplicitGap_pos)
    (sl2_congruence_dirichlet_gap_explicit selberg_hasCongruenceSpectralGap)
    varjuRealGenerated varjuRealGenerated_contains_level_four
    varjuRealSymmetricGenerators hS_ne
    varjuSrep varjuSrep_eq_mk varjuSrep_one 2 (by norm_num) varju_cocycle_word_le_two
  intro q _ f hf
  have hq := hbase q f hf
  have hscale : (varjuRealExplicitGap : ℝ) ≤
      (sl2BrooksExplicitGap : ℝ) / ((2 : ℝ) ^ 2 * (varjuRealSymmetricGenerators.card : ℝ) ^ 2) := by
    have hpos : (0 : ℝ) < (sl2BrooksExplicitGap : ℝ) := by exact_mod_cast sl2BrooksExplicitGap_pos
    have hcard_pos : (0 : ℝ) < (varjuRealSymmetricGenerators.card : ℝ) := by
      exact_mod_cast hS_ne.card_pos
    have hden_le : (2 : ℝ) ^ 2 * (varjuRealSymmetricGenerators.card : ℝ) ^ 2 ≤ 256 := by
      nlinarith
    have hcast : (varjuRealExplicitGap : ℝ) = (sl2BrooksExplicitGap : ℝ) / 256 := by
      unfold varjuRealExplicitGap; push_cast; ring
    rw [hcast]
    exact div_le_div_of_nonneg_left hpos.le (by positivity) hden_le
  have hsum_nn : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hscale hsum_nn).trans hq

/-- Explicit positive rational Dirichlet gap for Varjú's Theorem A.1 (`bkAppendixGeneratorsAt q`). -/
def varjuExplicitGap : ℚ := varjuRealExplicitGap / (12 * (2 * (2 * 10 ^ 13) ^ 2))

theorem varjuExplicitGap_pos : (0 : ℚ) < varjuExplicitGap := by
  unfold varjuExplicitGap
  exact div_pos varjuRealExplicitGap_pos (by norm_num)

private theorem hasDirichletGap_push_surj {G K : Type*}
    [Group G] [Fintype G] [Group K] [Fintype K]
    (S : Finset G) (hS : S.Nonempty) (φ : G →* K) (hφ : Function.Surjective φ)
    (T : Finset K) (hST : ∀ s ∈ S, φ s ∈ T) (δ : ℝ) (hgap : HasDirichletGap S δ) :
    HasDirichletGap T (δ / (T.card : ℝ)) := by
  intro f hf
  let c : ℝ := Fintype.card φ.ker
  let D (t : K) : ℝ := ∑ y : K, (f (t * y) - f y) ^ 2
  have hc : 0 < c := by positivity
  have hS0 : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hT : T.Nonempty := by obtain ⟨s, hs⟩ := hS; exact ⟨φ s, hST s hs⟩
  have hT0 : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hsum (u : K → ℝ) : (∑ x : G, u (φ x)) = c * ∑ y : K, u y := by
    calc
      _ = ∑ z : Σ y : K, φ ⁻¹' ({y} : Set K), u (φ (Equiv.sigmaFiberEquiv φ z)) :=
        (Equiv.sum_comp (Equiv.sigmaFiberEquiv φ) (fun x => u (φ x))).symm
      _ = ∑ y : K, ∑ _x : φ ⁻¹' ({y} : Set K), u y := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        change u (φ x.val) = u y
        rw [show φ x.val = y from x.property]
      _ = ∑ y : K, c * u y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hφ y)]
      _ = _ := by rw [Finset.mul_sum]
  have hmean : (∑ x : G, f (φ x)) = 0 := by rw [hsum f, hf, mul_zero]
  have hmove (s : G) : (∑ x : G, (f (φ (s * x)) - f (φ x)) ^ 2) = c * D (φ s) := by
    simp only [map_mul]
    exact hsum (fun y => (f (φ s * y) - f y) ^ 2)
  have hb := hgap (fun x => f (φ x)) hmean
  change δ * (∑ x : G, f (φ x) ^ 2) ≤
    (∑ s ∈ S, ∑ x : G, (f (φ (s * x)) - f (φ x)) ^ 2) / (2 * (S.card : ℝ)) at hb
  rw [hsum (fun y => f y ^ 2)] at hb
  simp_rw [hmove] at hb
  rw [← Finset.mul_sum] at hb
  have hle : (∑ s ∈ S, D (φ s)) ≤ (S.card : ℝ) * ∑ t ∈ T, D t := by
    calc
      _ ≤ ∑ _s ∈ S, ∑ t ∈ T, D t :=
        Finset.sum_le_sum fun s hs =>
          Finset.single_le_sum (f := D) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (hST s hs)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hscale := ((le_div_iff₀ (by positivity : 0 < 2 * (S.card : ℝ))).mp hb).trans
    (mul_le_mul_of_nonneg_left hle hc.le)
  have he : δ * (∑ y : K, f y ^ 2) * 2 ≤ ∑ t ∈ T, D t := by
    apply (mul_le_mul_iff_right₀ (mul_pos hc hS0)).mp
    convert hscale using 1 <;> ring
  change (δ / (T.card : ℝ)) * (∑ y : K, f y ^ 2) ≤ (∑ t ∈ T, D t) / (2 * (T.card : ℝ))
  apply (le_div_iff₀ (by positivity : 0 < 2 * (T.card : ℝ))).mpr
  convert he using 1
  field_simp [hT0.ne']

private theorem eff_varjuGaussianLift_base (i j : Fin 2) :
    varjuGaussianLift i (varjuRealBase j) = bkAppendixGenerator (varjuGeneratorIndex i j) := by
  fin_cases i <;> fin_cases j <;> decide

private theorem eff_varjuQuotientModel_comm (q : ℕ) (i : Fin 2) (g : VarjuRealSL) :
    varjuGaussianResidueLift q i (sl2CongruenceReduction q g) =
      bkAppendixReduction q (varjuGaussianLift i g) := by
  have h : SpecialLinearGroup.map (varjuRealResidue q) (sl2CongruenceReduction q g) =
      bkAppendixReduction q (SpecialLinearGroup.map (Int.castRingHom GaussianInt) g) := by
    apply Subtype.ext; ext a b
    change varjuRealResidue q ((g a b : ℤ) : ZMod q) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal q) ((g a b : ℤ) : GaussianInt)
    simp only [map_intCast]
  simp only [varjuGaussianResidueLift, varjuGaussianLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, h]

private theorem eff_varjuQuotientModel_apply (q : ℕ) (i : Fin 2) (g : varjuRealGenerated) :
    ((varjuQuotientModel q i ((sl2CongruenceReduction q).subgroupMap varjuRealGenerated g) :
      varjuSignedAt q i) : BKAppendixQuotient q).val =
      bkAppendixReduction q (varjuGaussianLift i g.val) := by
  let e := (varjuSignedAt q i).equivMapOfInjective (BKAppendixQuotient q).subtype Subtype.val_injective
  let x := (sl2CongruenceReduction q).subgroupMap varjuRealGenerated g
  let z : (varjuSignedAt q i).map (BKAppendixQuotient q).subtype :=
    ⟨varjuGaussianResidueLift q i x.val, varjuGaussianResidueLift_mem q i x⟩
  change (e.symm z).val.val = _
  calc (e.symm z).val.val = (e (e.symm z)).val := rfl
    _ = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    _ = _ := eff_varjuQuotientModel_comm q i g.val

private theorem eff_varjuQuotientModel_surj (q : ℕ) (i : Fin 2) :
    Function.Surjective (varjuQuotientModel q i) := by
  intro y
  obtain ⟨a, ha, he⟩ := y.property
  obtain ⟨g, hg, he'⟩ : a.val ∈ varjuSignedSubgroup i := ha
  refine ⟨(sl2CongruenceReduction q).subgroupMap varjuRealGenerated ⟨g, hg⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  rw [eff_varjuQuotientModel_apply, he']; exact congrArg Subtype.val he

private theorem eff_varjuQuotientModel_gen (q : ℕ) (i : Fin 2) :
    ∀ x ∈ sl2CongruenceGenerators varjuRealGenerated varjuRealSymmetricGenerators q,
      varjuQuotientModel q i x ∈ subgroupGenerators (bkAppendixGeneratorsAt q) (varjuSignedAt q i) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨j, b, c⟩, -, he⟩ := Finset.mem_image.mp hs
  have hneg (g : VarjuRealSL) : varjuGaussianLift i (-g) = -varjuGaussianLift i g := by
    change _ * SpecialLinearGroup.map _ (-g) * _ = _
    have h : SpecialLinearGroup.map (Int.castRingHom GaussianInt) (-g) =
        -SpecialLinearGroup.map (Int.castRingHom GaussianInt) g := by
      apply Subtype.ext; apply Matrix.ext; intro a b
      change Int.cast (-(g a b)) = -(Int.cast (g a b) : GaussianInt)
      exact Int.cast_neg _
    rw [h, mul_neg, neg_mul]; rfl
  have hmem : varjuGaussianLift i s.val ∈ bkAppendixGenerators := by
    refine Finset.mem_image.mpr ⟨(varjuGeneratorIndex i j, b, c), Finset.mem_univ _, ?_⟩
    rw [← he]
    cases c <;> cases b <;>
      simp [varjuRealBaseIn, varjuRealSignedBaseIn, eff_varjuGaussianLift_base, hneg]
  apply Finset.mem_subtype.mpr
  let t : bkAppendixGroup := ⟨_, Subgroup.subset_closure hmem⟩
  refine Finset.mem_image.mpr ⟨t, Finset.mem_subtype.mpr hmem, Subtype.ext ?_⟩
  exact (eff_varjuQuotientModel_apply q i s).symm

private theorem eff_subgroup_gap_of_surj
    (H : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) (S : Finset H) (hS : S.Nonempty)
    (δ : ℝ) (hgap : ∀ (q : ℕ) [NeZero q], HasDirichletGap (sl2CongruenceGenerators H S q) δ)
    (q : ℕ) [NeZero q]
    {G : Type*} [Group G] [Fintype G]
    (J : Subgroup G) (T : Finset G)
    (φ : H.map (sl2CongruenceReduction q) →* J)
    (hφ : Function.Surjective φ)
    (hST : ∀ x ∈ sl2CongruenceGenerators H S q, φ x ∈ subgroupGenerators T J) :
    HasDirichletGap (subgroupGenerators T J) (δ / ((subgroupGenerators T J).card : ℝ)) :=
  hasDirichletGap_push_surj (sl2CongruenceGenerators H S q) (hS.image _) φ hφ
    (subgroupGenerators T J) hST δ (hgap q)

private theorem eff_varju_gap_abstract
    (H : Subgroup (SpecialLinearGroup (Fin 2) ℤ)) (S : Finset H) (hS : S.Nonempty)
    (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ (q : ℕ) [NeZero q], HasDirichletGap (sl2CongruenceGenerators H S q) δ)
    (k : ℕ) (hk : 0 < k) (q : ℕ) [NeZero q]
    {G : Type} [Group G] [Fintype G]
    (T : Finset G) (J : Fin 2 → Subgroup G)
    (φ : ∀ i, H.map (sl2CongruenceReduction q) →* J i)
    (hφ : ∀ i, Function.Surjective (φ i))
    (hsub : ∀ i, ∀ x ∈ sl2CongruenceGenerators H S q, φ i x ∈ subgroupGenerators T (J i))
    (hT_ne : T.Nonempty) (hT_card : T.card ≤ 12)
    (hprod_k : ∀ y : G, ∃ a : Fin (2 * k) → G,
      (∀ j, a j ∈ alternatingSubgroups k (J 0) (J 1) j) ∧
      (List.ofFn a).prod = y) :
    HasDirichletGap T ((δ / 12) / (2 * ((2 * k : ℕ) : ℝ) ^ 2)) := by
  let μ : ℝ := δ / 12
  have hμ : 0 < μ := by positivity
  have hsub_ne (i : Fin 2) : (subgroupGenerators T (J i)).Nonempty := by
    obtain ⟨x, hx⟩ := hS.image ((sl2CongruenceReduction q).subgroupMap H)
    exact ⟨φ i x, hsub i x hx⟩
  let order : Fin (2 * k) → Fin 2 := fun j => if j.val % 2 = 0 then 0 else 1
  have hprod : ∀ y : G,
      ∃ a : Fin (2 * k) → G,
        (∀ j, a j ∈ J (order j)) ∧ (List.ofFn a).prod = y := by
    intro y
    obtain ⟨a, ha, he⟩ := hprod_k y
    refine ⟨a, fun j => ?_, he⟩
    have hj := ha j
    dsimp [order]; unfold alternatingSubgroups at hj
    by_cases h0 : j.val % 2 = 0 <;> simpa [h0] using hj
  exact gap_of_bounded_product T hT_ne (by omega : 0 < 2 * k)
    (fun j => J (order j)) (fun j => hsub_ne (order j)) hprod
    (fun j => δ / ((subgroupGenerators T (J (order j))).card : ℝ))
    μ hμ.le
    (fun j => eff_subgroup_gap_of_surj H S hS δ hgap q (J (order j)) T (φ (order j))
      (hφ (order j)) (hsub (order j)))
    (fun j => by
      have hc : (0 : ℝ) < (subgroupGenerators T (J (order j))).card := by
        exact_mod_cast (hsub_ne (order j)).card_pos
      have ht : (0 : ℝ) < T.card := by exact_mod_cast hT_ne.card_pos
      calc μ ≤ δ / T.card :=
            div_le_div_of_nonneg_left hδ.le ht (Nat.cast_le.mpr hT_card)
        _ = ((subgroupGenerators T (J (order j))).card : ℝ) / T.card *
              (δ / ((subgroupGenerators T (J (order j))).card : ℝ)) := by
            field_simp)

private theorem eff_bkGeneratorsAt_size (q : ℕ) :
    (bkAppendixGeneratorsAt q).Nonempty ∧ (bkAppendixGeneratorsAt q).card ≤ 12 := by
  constructor
  · have hn : bkAppendixGenerators.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨g, hg⟩ := hn
    have hm : g ∈ bkAppendixGroup := Subgroup.subset_closure hg
    exact (show (bkAppendixGenerators.subtype (· ∈ bkAppendixGroup)).Nonempty from
      ⟨⟨g, hm⟩, Finset.mem_subtype.mpr hg⟩).image _
  · unfold bkAppendixGeneratorsAt
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

private theorem varjuExplicitGap_eq :
    (varjuExplicitGap : ℝ) =
      ((varjuRealExplicitGap : ℝ) / 12) / (2 * ((2 * 10 ^ 13 : ℕ) : ℝ) ^ 2) := by
  unfold varjuExplicitGap; push_cast; ring

theorem varju_theorem_A1_effective :
    ∀ (q : ℕ) [NeZero q], HasDirichletGap (bkAppendixGeneratorsAt q) (varjuExplicitGap : ℝ) := by
  intro q _
  obtain ⟨hT_ne, hT_card⟩ := eff_bkGeneratorsAt_size q
  have hS_ne : varjuRealSymmetricGenerators.Nonempty := Finset.univ_nonempty.image _
  have hgap := eff_varju_gap_abstract varjuRealGenerated varjuRealSymmetricGenerators hS_ne
    (varjuRealExplicitGap : ℝ) (by exact_mod_cast varjuRealExplicitGap_pos)
    varjuReal_congruence_gap_explicit (10 ^ 13) (by positivity) q
    (bkAppendixGeneratorsAt q) (varjuSignedAt q) (varjuQuotientModel q)
    (eff_varjuQuotientModel_surj q) (eff_varjuQuotientModel_gen q)
    hT_ne hT_card (varju_lemma_A3 q)
  rw [varjuExplicitGap_eq]; exact hgap

end Kontorovich.ApollonianLocalGlobal
