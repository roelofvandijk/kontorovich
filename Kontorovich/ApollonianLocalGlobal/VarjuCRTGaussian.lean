module

public import Kontorovich.ApollonianLocalGlobal.VarjuCRT
public import Kontorovich.ApollonianLocalGlobal.VarjuLargeGaussian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! CRT periods and the local sign for the displayed Appendix A generators. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical Matrix
open Matrix

private theorem varju_crt_unipotent_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (varjuUpperUnipotent x)^n = varjuUpperUnipotent ((n : R)*x) ∧
      (varjuLowerUnipotent x)^n = varjuLowerUnipotent ((n : R)*x) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    constructor <;> (apply SpecialLinearGroup.ext; intro j k; fin_cases j <;> fin_cases k <;> simp [varjuUpperUnipotent, varjuLowerUnipotent])
  | succ n ih =>
    rw [pow_succ, pow_succ, ih.1, ih.2]
    constructor <;> apply Subtype.ext
    · change !![1,(n:R)*x;0,1] * !![1,x;0,1] = !![1,((n+1:ℕ):R)*x;0,1]
      rw [Matrix.mul_fin_two]
      (simp [add_mul]; dsimp only [Nat.cast]; (expose_names; exact add_comm' x (↑n * x)))
    · change !![1,0;(n:R)*x,1] * !![1,0;x,1] = !![1,0;((n+1:ℕ):R)*x,1]
      rw [Matrix.mul_fin_two]
      simp [add_mul]

private theorem varju_crt_gaussian_conj (q : ℕ) :
    let c := varjuUpperUnipotent (2 * varjuGaussianI q)
    c * bkAppendixReduction q (bkAppendixGenerator 0) * c⁻¹ =
      bkAppendixReduction q (bkAppendixGenerator 0) ∧
    c * bkAppendixReduction q (bkAppendixGenerator 1) * c⁻¹ =
      bkAppendixReduction q (bkAppendixGenerator 2) := by
  dsimp only
  rw [varju_gaussian_generator_zero, varju_gaussian_generator_one, varju_gaussian_generator_two]
  let R := BKGaussianResidue q
  let t : R := 2 * varjuGaussianI q
  have ht : t^2 = -4 := by
    dsimp [t]
    rw [mul_pow, varjuGaussianI_sq]
    norm_num
  have hu : SpecialLinearGroup.map (varjuGaussianReal q) (varjuUpperUnipotent 4) =
      varjuUpperUnipotent (4 : R) := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [SpecialLinearGroup.map, varjuUpperUnipotent]
    exact map_natCast _ 4
  have hl : SpecialLinearGroup.map (varjuGaussianReal q) (varjuLowerUnipotent 1) =
      varjuLowerUnipotent (1 : R) := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [SpecialLinearGroup.map, varjuLowerUnipotent]
  change varjuUpperUnipotent t * _ * (varjuUpperUnipotent t)⁻¹ = _ ∧
    varjuUpperUnipotent t * _ * (varjuUpperUnipotent t)⁻¹ = _
  rw [hu, hl, SpecialLinearGroup.SL2_inv_expl]
  constructor <;> apply Subtype.ext
  · change !![1,t;0,1] * !![1,4;0,1] * !![1,-t;-0,1] = !![1,4;0,1]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp
  · change !![1,t;0,1] * !![1,0;1,1] * !![1,-t;-0,1] = !![1+t,4;1,1-t]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    (simp [← pow_two, sub_eq_add_neg, add_mul, mul_neg, ht]; (expose_names; exact neg_add_eq_of_eq_add rfl))

private theorem varju_crt_gaussian_period (q : ℕ) (j : Fin 3) :
    (bkAppendixReduction q (bkAppendixGenerator j))^q = 1 := by
  have h₀ : varjuUpperUnipotent (0 : ZMod q) = 1 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using
      (varju_crt_unipotent_pow (0 : ZMod q) 0).1.symm
  have h₁ : varjuLowerUnipotent (0 : ZMod q) = 1 := by
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using
      (varju_crt_unipotent_pow (0 : ZMod q) 0).2.symm
  have hU : (bkAppendixReduction q (bkAppendixGenerator 0))^q = 1 := by
    rw [varju_gaussian_generator_zero, ← map_pow, (varju_crt_unipotent_pow (4 : ZMod q) q).1,
      ZMod.natCast_self, zero_mul, h₀, map_one]
  have hL : (bkAppendixReduction q (bkAppendixGenerator 1))^q = 1 := by
    rw [varju_gaussian_generator_one, ← map_pow, (varju_crt_unipotent_pow (1 : ZMod q) q).2,
      ZMod.natCast_self, zero_mul, h₁, map_one]
  fin_cases j
  · exact hU
  · exact hL
  · change (bkAppendixReduction q (bkAppendixGenerator 2))^q = 1
    rw [← (varju_crt_gaussian_conj q).2, conj_pow, hL, mul_one, mul_inv_cancel]

private theorem varju_crt_gaussian_unsigned_sign (q : ℕ) (hq : ¬ (2 : ℕ) ∣ q)
    (j : Fin 3) (hj : j ≠ 0) :
    bkAppendixReduction q (-1 : BKGaussianSL2) ∈
      (Subgroup.closure ({bkAppendixGenerator 0, bkAppendixGenerator j} : Set BKGaussianSL2)).map
        (bkAppendixReduction q) := by
  let R := ZMod q
  let a := varjuUpperUnipotent (4 : R)
  let b := varjuLowerUnipotent (1 : R)
  let L : Subgroup (SpecialLinearGroup (Fin 2) R) := Subgroup.closure {a,b}
  let _ : NeZero q := ⟨fun h => hq (h ▸ dvd_zero 2)⟩
  have hc : (4 : ℕ).Coprime q := by
    have hc' := (Nat.prime_two.coprime_iff_not_dvd).mpr hq
    simpa using hc'.pow_left 2
  obtain ⟨u, hu⟩ : IsUnit (4 : R) := (ZMod.isUnit_iff_coprime 4 q).mpr hc
  let k := ((-1 : R) * ↑u⁻¹).val
  have hk : (k : R) * 4 = -1 := by
    dsimp [k, R]
    rw [ZMod.natCast_zmod_val, ← hu, mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, mul_one]
  have hU : varjuUpperUnipotent (-1 : R) ∈ L := by
    have h := L.pow_mem (show a ∈ L from Subgroup.subset_closure (by simp)) k
    change (varjuUpperUnipotent (4 : R))^k ∈ L at h
    rwa [(varju_crt_unipotent_pow (4 : R) k).1, hk] at h
  have hL : b ∈ L := Subgroup.subset_closure (by simp)
  have he : (varjuUpperUnipotent (-1 : R) * b * varjuUpperUnipotent (-1 : R))^2 = -1 := by
    apply Subtype.ext
    change (!![1,-1;0,1] * !![1,0;1,1] * !![1,-1;0,1]) ^ 2 =
      -(1 : Matrix (Fin 2) (Fin 2) R)
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two, pow_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hsign : (-1 : SpecialLinearGroup (Fin 2) R) ∈ L :=
    he ▸ L.pow_mem (L.mul_mem (L.mul_mem hU hL) hU) 2
  let φ := SpecialLinearGroup.map (n := Fin 2) (varjuGaussianReal q)
  let t := varjuUpperUnipotent (2 * varjuGaussianI q)
  have hmap : φ (-1) = -1 := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [φ, SpecialLinearGroup.map, SpecialLinearGroup.coe_neg]
  have hreduce : bkAppendixReduction q (-1 : BKGaussianSL2) = -1 := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bkAppendixReduction, SpecialLinearGroup.map, SpecialLinearGroup.coe_neg]
  rw [hreduce, MonoidHom.map_closure]
  let J := Subgroup.closure (bkAppendixReduction q '' ({bkAppendixGenerator 0, bkAppendixGenerator j} : Set BKGaussianSL2))
  change (-1 : SpecialLinearGroup (Fin 2) (BKGaussianResidue q)) ∈ J
  have h0 : bkAppendixReduction q (bkAppendixGenerator 0) ∈ J :=
    Subgroup.subset_closure ⟨_, by simp, rfl⟩
  have hj' : bkAppendixReduction q (bkAppendixGenerator j) ∈ J :=
    Subgroup.subset_closure ⟨_, by simp, rfl⟩
  have hmap_mem (ψ : SpecialLinearGroup (Fin 2) R →*
      SpecialLinearGroup (Fin 2) (BKGaussianResidue q)) (ha : ψ a ∈ J) (hb : ψ b ∈ J) :
      ψ (-1) ∈ J := by
    have hle : L ≤ J.comap ψ := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    exact hle hsign
  have hcases : j = 1 ∨ j = 2 := by omega
  rcases hcases with rfl | rfl
  · have h := hmap_mem φ (varju_gaussian_generator_zero q ▸ h0)
      (varju_gaussian_generator_one q ▸ hj')
    simpa only [hmap] using h
  · let ψ := (MulAut.conj t).toMonoidHom.comp φ
    have ha : ψ a ∈ J := by
      change t * φ a * t⁻¹ ∈ J
      rw [← varju_gaussian_generator_zero]
      exact (varju_crt_gaussian_conj q).1.symm ▸ h0
    have hb : ψ b ∈ J := by
      change t * φ b * t⁻¹ ∈ J
      rw [← varju_gaussian_generator_one]
      exact (varju_crt_gaussian_conj q).2.symm ▸ hj'
    have h := hmap_mem ψ ha hb
    change t * φ (-1) * t⁻¹ ∈ J at h
    rw [hmap, mul_neg, mul_one, neg_mul, mul_inv_cancel] at h
    exact h

theorem varju_crt_gaussian_signed {I : Type*} [Fintype I] (n : I → ℕ)
    (hn : ∀ i, n i ≠ 0) (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (j : Fin 3) (hj : j ≠ 0) :
    Function.Surjective (subgroupCRTMap (fun i => bkAppendixReduction (n i))
      (Subgroup.closure ({-1, bkAppendixGenerator 0, bkAppendixGenerator j} : Set BKGaussianSL2))) := by
  refine varju_subgroup_crt_surjective (fun i => bkAppendixReduction (n i)) n hn hcop
    {bkAppendixGenerator 0, bkAppendixGenerator j} (-1) ?_ (fun i hi =>
      varju_crt_gaussian_unsigned_sign (n i) hi j hj)
  intro x hx i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> exact varju_crt_gaussian_period (n i) _

end Kontorovich.ApollonianLocalGlobal
