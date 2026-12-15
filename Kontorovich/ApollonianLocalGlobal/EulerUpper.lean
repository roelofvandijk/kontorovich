module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Kontorovich.ApollonianLocalGlobal.FrameCorrelation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.Positivity

/-! A uniform absolute bound for truncated multiplicative series. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators ArithmeticFunction Classical
open ArithmeticFunction

/-- Summable good-prime contributions and the primes of the target give
an absolute partial sum of order `n ^ ε`, uniformly in the cutoff and function. -/
theorem arithmetic_sum_abs_le_subpower (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n Q : ℕ) (f : ℕ → ℝ), n ≠ 0 →
      f 0 = 0 → f 1 = 1 →
      (∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b) →
      (∀ d : ℕ, |f d| ≤ (d : ℝ)) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → |f p| ≤ C / (p : ℝ)) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ n → |f p| ≤ C / (p : ℝ)^2) →
      (∀ p i : ℕ, p.Prime → (if p = 2 then 3 else 1) < i → f (p^i) = 0) →
      (∑ d ∈ Finset.Ico 1 Q, |f d|) ≤ K * (n : ℝ)^ε := by
  obtain ⟨A, hA, hLoss⟩ := prime_factor_loss (1 + C) ε (by linarith) hε
  let E := Real.exp (C * ∑' p : ℕ, 1 / (p : ℝ)^2)
  refine ⟨(15 : ℝ)^5 * A * E, by positivity, ?_⟩
  intro n Q f hn hf0 hf1 hmul habs hg₁ hg₂ hsupport
  let N := Q.factorial
  let S := N.primeFactors
  let F (p k : ℕ) := ∑ i ∈ Finset.range (k+1), |f (p^i)|
  let B (p : ℕ) : ℝ := if p < 5 then 15 else 1
  let H (p : ℕ) : ℝ := if p ∈ n.primeFactors then 1+C else 1
  let G (p : ℕ) : ℝ := 1 + C / (p : ℝ)^2
  have hN : N ≠ 0 := Nat.factorial_ne_zero Q
  have hB (p : ℕ) : 1 ≤ B p := by dsimp [B]; split <;> norm_num
  have hH (p : ℕ) : 1 ≤ H p := by dsimp [H]; split <;> linarith
  have hG (p : ℕ) : 1 ≤ G p := le_add_of_nonneg_right (by positivity)
  have hF (p k : ℕ) : 0 ≤ F p k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htruncate (p k L : ℕ) (hz : ∀ i, L < i → f (p^i) = 0) : F p k ≤ F p L := by
    by_cases hk : k ≤ L
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
        fun _ _ _ => abs_nonneg _
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega)))
      intro i _ hi
      have hi' : L < i := by simpa [not_lt] using hi
      simp [hz i hi']
  have hone (p : ℕ) : F p 1 = 1 + |f p| := by simp [F, Finset.sum_range_succ, hf1]
  have hfactor (p : ℕ) (hp : p ∈ S) : F p (N.factorization p) ≤ B p * H p * G p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases hlt : p < 5
    · have hsmall : F p (N.factorization p) ≤ 15 := by
        by_cases h₂ : p = 2
        · subst p
          calc
            _ ≤ F 2 3 := htruncate _ _ _ (fun i hi => hsupport _ _ hpp (by simpa using hi))
            _ ≤ ∑ i ∈ Finset.range 4, ((2^i : ℕ) : ℝ) :=
              Finset.sum_le_sum (fun i _ => habs (2^i))
            _ = _ := by norm_num [Finset.sum_range_succ]
        · refine (htruncate p _ 1 (fun i hi => hsupport p i hpp (by simpa [h₂] using hi))).trans ?_
          rw [hone]
          have hpR : (p : ℝ) ≤ 5 := by exact_mod_cast hlt.le
          linarith [habs p]
      rw [show B p = 15 by simp [B, hlt]]
      calc
        _ ≤ 15 := hsmall
        _ ≤ 15 * H p := le_mul_of_one_le_right (by norm_num) (hH p)
        _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg (by norm_num) (zero_le_one.trans (hH p))) (hG p)
    · have hp₂ : p ≠ 2 := by omega
      have hp₅ : 5 ≤ p := by omega
      have hb₁ : B p = 1 := ite_eq_right hlt
      refine (htruncate p _ 1 (fun i hi => hsupport p i hpp (by simpa [hp₂] using hi))).trans ?_
      rw [hone, hb₁, one_mul]
      by_cases hpn : p ∣ n
      · have hh : H p = 1 + C := ite_eq_left (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn⟩)
        rw [hh]
        have hfp : |f p| ≤ C :=
          (hg₁ p hpp hp₅).trans (div_le_self hC (by exact_mod_cast hpp.one_le))
        exact (add_le_add_right hfp 1).trans
          (le_mul_of_one_le_right (by positivity) (hG p))
      · have hh : H p = 1 := ite_eq_right (fun h => hpn (Nat.mem_primeFactors.mp h).2.1)
        rw [hh, one_mul]
        exact add_le_add_right (hg₂ p hpp hp₅ hpn) 1
  have hProdB : (∏ p ∈ S, B p) ≤ (15 : ℝ)^5 := by
    change (∏ p ∈ S, if p < 5 then (15 : ℝ) else 1) ≤ _
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    have hsub : S.filter (· < 5) ⊆ Finset.range 5 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hProdH : (∏ p ∈ S, H p) ≤ A * (n : ℝ)^ε := by
    change (∏ p ∈ S, if p ∈ n.primeFactors then 1+C else 1) ≤ _
    rw [← Finset.prod_filter, Finset.prod_const]
    apply (pow_le_pow_right₀ (by linarith : 1 ≤ 1+C) _).trans (hLoss n hn)
    exact Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have hProdG : (∏ p ∈ S, G p) ≤ E := by
    have hs : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    calc
      _ ≤ ∏ p ∈ S, Real.exp (C * (1 / (p : ℝ)^2)) := by
        apply Finset.prod_le_prod₀ (fun p _ => (hG p).trans' zero_le_one)
        intro p _
        (have h_simpa_ := (Real.add_one_le_exp (C * (1 / (p : ℝ)^2))); (simp only [G, mul_one_div, add_comm] at h_simpa_ ⊢; dsimp only [Nat.cast]; (expose_names; exact Real.add_one_le_exp (C / ↑p ^ 2))))
      _ ≤ _ := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum S (fun _ _ => by positivity)) hC)
  have hdiv : Finset.Ico 1 Q ⊆ N.divisors := by
    intro d hd
    obtain ⟨hd₁, hdQ⟩ := Finset.mem_Ico.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (Nat.succ_le_iff.mp hd₁) hdQ.le, hN⟩
  let w : ArithmeticFunction ℝ := ⟨fun d => |f d|, by simp [hf0]⟩
  have hw : w.IsMultiplicative := by
    refine ⟨by simp [w, hf1], ?_⟩
    intro a b hab
    change |f (a*b)| = |f a| * |f b|
    rw [hmul a b hab, abs_mul]
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsMultiplicative :=
    isMultiplicative_zeta.natCast
  have hfact : (∑ d ∈ N.divisors, |f d|) = ∏ p ∈ S, F p (N.factorization p) := by
    change (∑ d ∈ N.divisors, w d) = _
    rw [← coe_zeta_mul_apply, (hz.mul hw).multiplicative_factorization _ hN,
      Nat.prod_factorization_eq_prod_primeFactors]
    apply Finset.prod_congr rfl
    intro p hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    rfl
  calc
    _ ≤ ∑ d ∈ N.divisors, |f d| :=
      Finset.sum_le_sum_of_subset_of_nonneg hdiv (fun _ _ _ => abs_nonneg _)
    _ = _ := hfact
    _ ≤ ∏ p ∈ S, B p * H p * G p := Finset.prod_le_prod₀ (fun p _ => hF p _) hfactor
    _ = (∏ p ∈ S, B p) * (∏ p ∈ S, H p) * (∏ p ∈ S, G p) := by
      simp only [Finset.prod_mul_distrib]
    _ ≤ (15 : ℝ)^5 * (A * (n : ℝ)^ε) * E := by
      apply mul_le_mul (mul_le_mul hProdB hProdH ?_ (by positivity)) ?_ ?_ (by positivity)
      · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (hH p))
      · exact hProdG
      · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (hG p))
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
