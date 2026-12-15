module

public import Kontorovich.ApollonianLocalGlobal.MediumWords

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The divisor-count envelope in the medium-word sum follows from the
classical large-prime/small-prime split. For the product estimate compare
TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset

/-- Uniform divisor bound on the positive integers through Q cubed, with
arbitrarily small power of Q. -/
theorem medium_divisor_envelope (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q v : ℕ), 0 < v → v ≤ Q^3 →
      (v.divisors.card : ℝ) ≤ C * (Q : ℝ)^ε := by
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g : ℝ := 2^δ
  have hg : 1 < g := Real.one_lt_rpow (by norm_num) hδ
  let A := g/(g-1)
  have hA : 1 ≤ A := (le_div_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨P,hP⟩ := exists_nat_gt ((2 : ℝ)^(1/δ))
  refine ⟨A^P, pow_pos (by linarith) _, ?_⟩
  intro Q v hv hvQ
  let B (p : ℕ) : ℝ := if p < P then A else 1
  have hlocal (p : ℕ) (hp : p ∈ v.primeFactors) :
      (v.factorization p + 1 : ℝ) ≤ B p * ((p:ℝ)^δ)^v.factorization p := by
    let k := v.factorization p
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h : p < P
    · have hBern := one_add_mul_le_pow (a := g-1) (by linarith) k
      rw [add_sub_cancel] at hBern
      have hk : 1 ≤ g^k := one_le_pow₀ hg.le
      have hb : (k+1 : ℝ)*(g-1) ≤ g*g^k := by
        nlinarith only [hBern, mul_nonneg (sub_nonneg.mpr hg.le) (sub_nonneg.mpr hk)]
      have hscale : (k+1 : ℝ) ≤ A*g^k := by
        dsimp only [A]
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ (by linarith)).2 hb
      rw [show B p = A from ite_eq_left h]
      exact hscale.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num) hp₂ hδ.le) k) (zero_le_one.trans hA))
    · have hcut : (2 : ℝ)^(1/δ) ≤ p :=
        hP.le.trans (by exact_mod_cast Nat.le_of_not_gt h)
      have hpδ := Real.rpow_le_rpow (by positivity) hcut hδ.le
      rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at hpδ
      rw [show B p = 1 from ite_eq_right h, one_mul]
      have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
      exact (by exact_mod_cast hk :
        (k+1 : ℝ) ≤ (2:ℝ)^k).trans (pow_le_pow_left₀ (by norm_num) hpδ k)
  have hprod : (∏ p ∈ v.primeFactors, B p) ≤ A^P := by
    simp only [B, ← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ hA
    simpa only [Finset.card_range] using Finset.card_le_card (show {p ∈ v.primeFactors | p < P} ⊆ range P from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)
  have hpower : (∏ p ∈ v.primeFactors, ((p:ℝ)^δ)^v.factorization p) = (v:ℝ)^δ := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm δ,
      Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    norm_cast
    rw [← Nat.prod_primeFactors_pow_factorization hv.ne']
  have hvQ' : (v : ℝ) ≤ (Q : ℝ)^3 := by exact_mod_cast hvQ
  have hQ : ((Q : ℝ)^3)^δ = (Q : ℝ)^ε := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg Q)]
    congr 1
    dsimp [δ]
    ring
  calc
    _ = ∏ p ∈ v.primeFactors, (v.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hv.ne', Nat.cast_prod]
      simp
    _ ≤ ∏ p ∈ v.primeFactors, B p * ((p:ℝ)^δ)^v.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => hlocal p hp)
    _ = (∏ p ∈ v.primeFactors, B p) * (v:ℝ)^δ := by rw [Finset.prod_mul_distrib, hpower]
    _ ≤ _ := mul_le_mul hprod
      ((Real.rpow_le_rpow (by positivity) hvQ' hδ.le).trans_eq hQ) (by positivity) (by positivity)

end Kontorovich.ApollonianLocalGlobal
