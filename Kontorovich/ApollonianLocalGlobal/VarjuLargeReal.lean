module

public import Kontorovich.ApollonianLocalGlobal.VarjuLargeProduct
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.NormNum

/-! The real subgroup image used in the large-prime proof of Lemma A.4. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical Matrix

/-- At an odd prime power the two real generators `U(4)` and `L(1)`
generate the real determinant-one image. -/
private theorem varju_real_image_of_generators {R : Type*} [CommRing R]
    {p m : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p) (hm : 0 < m)
    (φ : ZMod (p^m) →+* R) (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hU : Matrix.SpecialLinearGroup.map φ (varjuUpperUnipotent 4) ∈ H)
    (hL : Matrix.SpecialLinearGroup.map φ (varjuLowerUnipotent 1) ∈ H) :
    ∀ g, Matrix.SpecialLinearGroup.map φ g ∈ H := by
  let A := ZMod (p^m)
  let G := Matrix.SpecialLinearGroup (Fin 2) A
  let K : Subgroup G := H.comap (Matrix.SpecialLinearGroup.map φ)
  let _ : NeZero m := ⟨hm.ne'⟩
  have hp : p.Prime := Fact.out
  have hu₄ : varjuUpperUnipotent (4 : A) ∈ K := hU
  have hl₁ : varjuLowerUnipotent (1 : A) ∈ K := hL
  have hUadd (a b : A) :
      varjuUpperUnipotent (a+b) = varjuUpperUnipotent a * varjuUpperUnipotent b := by
    apply Subtype.ext
    change !![1,a+b;0,1] = !![1,a;0,1] * !![1,b;0,1]
    rw [Matrix.mul_fin_two]
    simp [add_comm]
  have hLadd (a b : A) :
      varjuLowerUnipotent (a+b) = varjuLowerUnipotent a * varjuLowerUnipotent b := by
    apply Subtype.ext
    change !![1,0;a+b,1] = !![1,0;a,1] * !![1,0;b,1]
    rw [Matrix.mul_fin_two]
    simp
  have hU0 : varjuUpperUnipotent (0 : A) = 1 := by
    apply Subtype.ext
    change !![1,0;0,1] = (1 : Matrix (Fin 2) (Fin 2) A)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  have hL0 : varjuLowerUnipotent (0 : A) = 1 := by
    change varjuUpperUnipotent (0 : A) = 1
    exact hU0
  have hUpow (x : A) (n : ℕ) : (varjuUpperUnipotent x)^n = varjuUpperUnipotent ((n : A)*x) := by
    induction n with
    | zero => simp [hU0]
    | succ n ih => rw [pow_succ, ih, ← hUadd, Nat.cast_succ, add_mul, one_mul]
  have hLpow (x : A) (n : ℕ) : (varjuLowerUnipotent x)^n = varjuLowerUnipotent ((n : A)*x) := by
    induction n with
    | zero => simp [hL0]
    | succ n ih => rw [pow_succ, ih, ← hLadd, Nat.cast_succ, add_mul, one_mul]
  have hlower (x : A) : varjuLowerUnipotent x ∈ K := by
    have hh := K.pow_mem hl₁ x.val
    rwa [hLpow, mul_one, ZMod.natCast_zmod_val] at hh
  have hu₄' : IsUnit (4 : A) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 4 (p^m)).mpr
      (hp.coprime_pow_of_not_dvd (fun hd => (by omega : ¬ p ≤ 4) (Nat.le_of_dvd (by decide) hd)))
  obtain ⟨v, hv⟩ := hu₄'
  have hpow (x : A) : (((x * (↑v⁻¹ : A)).val : ℕ) : A)*4 = x := by
    rw [ZMod.natCast_zmod_val, ← hv, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hupper (x : A) : varjuUpperUnipotent x ∈ K := by
    have hh := K.pow_mem hu₄ (x * (↑v⁻¹ : A)).val
    rwa [hUpow, hpow] at hh
  have hcover (g : G) (hg : IsUnit (g.val 1 0)) : g ∈ K := by
    obtain ⟨a, b, hab⟩ := varju_unit_lower_left_normal_form g hg
    rw [← hab]
    exact K.mul_mem (K.mul_mem (hupper a) (hlower _)) (hupper b)
  let J : G := ⟨!![0,-1;1,0], by simp [Matrix.det_fin_two_of]⟩
  have hJ' : varjuUpperUnipotent (-1 : A) * varjuLowerUnipotent 1 * varjuUpperUnipotent (-1) = J := by
    apply Subtype.ext
    change !![1,-1;0,1] * !![1,0;1,1] * !![1,-1;0,1] = !![0,-1;1,0]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    norm_num
  have hJ : J ∈ K := hJ' ▸ K.mul_mem (K.mul_mem (hupper (-1)) hl₁) (hupper (-1))
  intro g
  change g ∈ K
  by_cases hc : IsUnit (g.val 1 0)
  · exact hcover g hc
  · obtain ⟨a, b, hab⟩ := g.isCoprime_col 0
    have ha : IsUnit (g.val 0 0) := by
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with ha | hb
      · exact isUnit_of_mul_isUnit_right ha
      · exact (hc (isUnit_of_mul_isUnit_right hb)).elim
    have hJg : (J*g).val 1 0 = g.val 0 0 := by
      change ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) A) * g.val) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      change 1 * g.val 0 0 + 0 * g.val 1 0 = _
      simp
    have hmem := K.mul_mem (K.inv_mem hJ) (hcover (J*g) (hJg.symm ▸ ha))
    simpa [← mul_assoc] using hmem

/-- The large-prime portion of Lemma A.4 from the three generator inclusions
and the real-plus-imaginary coefficient representation. -/
theorem varju_large_prime_product_of_generators {R : Type*} [CommRing R] [Fintype R]
    {p m : ℕ} [Fact p.Prime] (hp₅ : 5 ≤ p) (hm : 0 < m)
    (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (hspan : ∀ x : R, ∃ a b : ZMod (p^m), x = φ a + φ b*i)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hU : Matrix.SpecialLinearGroup.map φ (varjuUpperUnipotent 4) ∈ H₁)
    (hL : Matrix.SpecialLinearGroup.map φ (varjuLowerUnipotent 1) ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ a : Fin (2 * 10^13) → Matrix.SpecialLinearGroup (Fin 2) R,
      (∀ j, a j ∈ alternatingSubgroups (10^13) H₁ H₂ j) ∧ (List.ofFn a).prod = g := by
  exact varju_large_prime_alternating_product hp₅ hm φ i hi hspan H₁ H₂
    (varju_real_image_of_generators hp₅ hm φ H₁ hU hL) hgamma g

end Kontorovich.ApollonianLocalGlobal
