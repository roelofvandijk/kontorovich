module

public import Kontorovich.ApollonianLocalGlobal.OrbitCRT
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators ArithmeticFunction
open ArithmeticFunction

theorem orbitTerm_one (s : Seed) (σ : Equiv.Perm (Fin 4)) (n : ℕ) :
    orbitTerm s σ n 1 = 1 := by
  let O := localOrbit s σ 1
  have hpos : 0 < O.card := by
    classical
    apply Finset.card_pos.mpr
    refine ⟨fun i => (s.bend (σ i) : ZMod 1), ?_⟩
    simp only [O, localOrbit, evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[], by simp, rfl⟩
  have hfilters : (O.filter fun v => v 3 = (n : ZMod 1)) = O :=
    Finset.filter_true_of_mem fun v _ => Subsingleton.elim (v 3) _
  have h := sum_orbitTerm_divisors s σ n 1
  rw [Nat.divisors_one, Finset.sum_singleton] at h
  rw [h, orbitDensity, Nat.cast_one]
  change ((1 : ℝ) * ((O.filter fun v => v 3 = (n : ZMod 1)).card : ℝ)) / O.card = 1
  rw [hfilters, one_mul, div_self (by exact_mod_cast hpos.ne')]

def orbitRankinWeight (s : Seed) (σ : Equiv.Perm (Fin 4)) (n d : ℕ) : ℝ :=
  (d : ℝ) ^ (1 / 2 : ℝ) * |orbitTerm s σ n d|

/-- The nonnegative local Euler factor with square-root Rankin weight. -/
def orbitRankinFactor (s : Seed) (σ : Equiv.Perm (Fin 4)) (n p k : ℕ) : ℝ :=
  ∑ e ∈ Finset.range (k + 1), orbitRankinWeight s σ n (p ^ e)

private theorem rankinWeight_nonneg (s : Seed) (σ : Equiv.Perm (Fin 4)) (n d : ℕ) :
    0 ≤ orbitRankinWeight s σ n d := by
  unfold orbitRankinWeight
  positivity

private theorem rankinWeight_one (s : Seed) (σ : Equiv.Perm (Fin 4)) (n : ℕ) :
    orbitRankinWeight s σ n 1 = 1 := by
  simp [orbitRankinWeight, orbitTerm_one]

private theorem one_le_orbitRankinFactor (s : Seed) (σ : Equiv.Perm (Fin 4)) (n p k : ℕ) :
    1 ≤ orbitRankinFactor s σ n p k := by
  unfold orbitRankinFactor
  have h := Finset.single_le_sum (f := fun e => orbitRankinWeight s σ n (p ^ e))
    (fun e _ => rankinWeight_nonneg s σ n _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  simpa only [pow_zero, rankinWeight_one] using h

private theorem orbitRankinFactor_le_of_support (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k K : ℕ) (hz : ∀ i, K < i → orbitTerm s σ n (p ^ i) = 0) :
    orbitRankinFactor s σ n p k ≤ orbitRankinFactor s σ n p K := by
  unfold orbitRankinFactor
  by_cases hk : k ≤ K
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
      fun e _ _ => rankinWeight_nonneg s σ n _
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega)))
    intro e _ he
    have h : K < e := by simpa [not_lt] using he
    simp [orbitRankinWeight, hz e h]

/-- The square-root weighted divisor sum factors into the finite local
Euler product by coprime multiplicativity of the orbit terms. -/
private theorem sum_rankinWeight_divisors (s : Seed) (σ : Equiv.Perm (Fin 4)) (n N : ℕ)
    (hN : N ≠ 0) :
    (∑ d ∈ N.divisors, orbitRankinWeight s σ n d) =
      ∏ p ∈ N.primeFactors, orbitRankinFactor s σ n p (N.factorization p) := by
  let w : ArithmeticFunction ℝ := ⟨orbitRankinWeight s σ n, by simp [orbitRankinWeight]⟩
  have hw : w.IsMultiplicative := by
    refine ⟨rankinWeight_one s σ n, ?_⟩
    intro a b hab
    change orbitRankinWeight s σ n (a * b) = orbitRankinWeight s σ n a * orbitRankinWeight s σ n b
    simp only [orbitRankinWeight, Nat.cast_mul, Real.mul_rpow (by positivity : 0 ≤ (a : ℝ))
      (by positivity : 0 ≤ (b : ℝ)), orbitTerm_mul s σ n a b hab, abs_mul]
    ring
  have hζ : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsMultiplicative :=
    isMultiplicative_zeta.natCast
  change (∑ d ∈ N.divisors, w d) = _
  rw [← coe_zeta_mul_apply, (hζ.mul hw).multiplicative_factorization _ hN,
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  rfl

/-- BK §6, Rankin cutoff against any common multiple of the retained moduli. -/
theorem coordinateSeries_cutoff_rankin (s : Seed) (W : Window) (n N : ℕ) [NeZero N]
    (hd : ∀ d ∈ Finset.Ico 1 W.Q, d ∣ N)
    (hQ : 0 < W.Q) :
    |orbitDensity s W.labels n N - coordinateSeries s W n| ≤
      (∏ p ∈ N.primeFactors, orbitRankinFactor s W.labels n p (N.factorization p)) /
        (W.Q : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  let D := N.divisors \ Finset.Ico 1 W.Q
  let k := (W.Q : ℝ) ^ (1 / 2 : ℝ)
  have hk : 0 < k := Real.rpow_pos_of_pos (by exact_mod_cast hQ) _
  have hcut (d : ℕ) (h : d ∈ D) : W.Q ≤ d := by
    obtain ⟨hdvd, hd'⟩ := Finset.mem_sdiff.mp h
    have hpos := Nat.pos_of_mem_divisors hdvd
    simp only [Finset.mem_Ico, Nat.succ_le_iff, hpos, true_and, not_lt] at hd'
    exact hd'
  have htail : k * (∑ d ∈ D, |orbitTerm s W.labels n d|) ≤
      ∑ d ∈ N.divisors, orbitRankinWeight s W.labels n d := calc
    _ ≤ ∑ d ∈ D, orbitRankinWeight s W.labels n d := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d h
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hcut d h) (by norm_num))
        (abs_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      fun d _ _ => rankinWeight_nonneg s W.labels n d
  rw [← sum_rankinWeight_divisors s W.labels n N (NeZero.ne N)]
  exact (coordinateSeries_approx s W n N hd).trans
    ((le_div_iff₀ hk).mpr (by simpa only [mul_comm] using htail))

private theorem orbitRankinFactor_good_le (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k : ℕ) (hp : p.Prime) (C : ℝ) (j : ℕ)
    (h : |orbitTerm s σ n p| ≤ C / (p : ℝ) ^ j)
    (hz : ∀ i, 1 < i → orbitTerm s σ n (p ^ i) = 0) :
    orbitRankinFactor s σ n p k ≤ 1 + C / (p : ℝ) ^ ((j : ℝ) - 1 / 2) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  refine (orbitRankinFactor_le_of_support s σ n p k 1 hz).trans ?_
  have hsum : orbitRankinFactor s σ n p 1 = 1 + orbitRankinWeight s σ n p := by
    simp [orbitRankinFactor, Finset.sum_range_succ, rankinWeight_one]
  rw [hsum]
  apply add_le_add_right
  calc
    orbitRankinWeight s σ n p ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (C / (p : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hp0, Real.rpow_natCast, div_div_eq_mul_div, mul_comm C, mul_div_assoc]

private theorem rankin_good_product_le (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∏ p ∈ S, (1 + C / (p : ℝ) ^ (3 / 2 : ℝ))) ≤
      Real.exp (C * ∑' p : ℕ, 1 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∏ p ∈ S, Real.exp (C * (1 / (p : ℝ) ^ (3 / 2 : ℝ))) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p _
      simpa only [mul_one_div, add_comm] using
        Real.add_one_le_exp (C * (1 / (p : ℝ) ^ (3 / 2 : ℝ)))
    _ ≤ _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum S (fun _ _ => by positivity)) hC)

/-- A modulus-independent cutoff bound from coefficient decay at individual
good primes and finite stabilization at the exceptional primes. The explicit
finite product retains the dependence on the primes dividing the target. -/
private theorem coordinateSeries_cutoff_of_local_bounds (s : Seed) (W : Window)
    (n N : ℕ) [NeZero N] (hn : n ≠ 0) (hQ : 0 < W.Q)
    (hd : ∀ d ∈ Finset.Ico 1 W.Q, d ∣ N)
    (bad : Finset ℕ) (cap : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hgood₀ : ∀ p, p.Prime → p ∉ bad → ¬p ∣ n →
      |orbitTerm s W.labels n p| ≤ C / (p : ℝ) ^ 2)
    (hgood₁ : ∀ p, p.Prime → p ∉ bad → p ∣ n →
      |orbitTerm s W.labels n p| ≤ C / (p : ℝ))
    (hhigh : ∀ p, p.Prime → p ∉ bad → ∀ i, 1 < i →
      orbitTerm s W.labels n (p ^ i) = 0)
    (hbad : ∀ p ∈ bad, p.Prime → ∀ i, cap p < i →
      orbitTerm s W.labels n (p ^ i) = 0) :
    |orbitDensity s W.labels n N - coordinateSeries s W n| ≤
      (Real.exp (C * ∑' p : ℕ, 1 / (p : ℝ) ^ (3 / 2 : ℝ)) *
        ∏ p ∈ bad ∪ n.primeFactors,
          (if p ∈ bad then orbitRankinFactor s W.labels n p (cap p)
            else 1 + C / (p : ℝ) ^ (1 / 2 : ℝ))) / (W.Q : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  let G (p : ℕ) := 1 + C / (p : ℝ) ^ (3 / 2 : ℝ)
  let E (p : ℕ) := if p ∈ bad then orbitRankinFactor s W.labels n p (cap p)
    else 1 + C / (p : ℝ) ^ (1 / 2 : ℝ)
  let S := bad ∪ n.primeFactors
  have hG (p : ℕ) : 1 ≤ G p := le_add_of_nonneg_right (by positivity)
  have hE (p : ℕ) : 1 ≤ E p := by
    by_cases h : p ∈ bad
    · simpa only [E, ite_eq_left h] using one_le_orbitRankinFactor s W.labels n p (cap p)
    · simpa only [E, ite_eq_right h] using (le_add_of_nonneg_right
        (by positivity : 0 ≤ C / (p : ℝ) ^ (1 / 2 : ℝ)))
  have hterm (p : ℕ) (hp : p ∈ N.primeFactors) :
      orbitRankinFactor s W.labels n p (N.factorization p) ≤
        G p * (if p ∈ S then E p else 1) := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    by_cases hb : p ∈ bad
    · have hS : p ∈ S := Finset.mem_union.mpr (Or.inl hb)
      rw [ite_eq_left hS]
      refine (orbitRankinFactor_le_of_support s W.labels n p _ _ (hbad p hb hp')).trans ?_
      rw [show orbitRankinFactor s W.labels n p (cap p) = E p by simp [E, hb]]
      exact le_mul_of_one_le_left (zero_le_one.trans (hE p)) (hG p)
    · by_cases hn' : p ∣ n
      · have hS : p ∈ S := Finset.mem_union.mpr
          (Or.inr (Nat.mem_primeFactors.mpr ⟨hp', hn', hn⟩))
        rw [ite_eq_left hS]
        have h := orbitRankinFactor_good_le s W.labels n p (N.factorization p) hp' C 1
          (by simpa only [pow_one] using hgood₁ p hp' hb hn') (hhigh p hp' hb)
        refine h.trans ?_
        have hhalf : ((1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        have he : 1 + C / (p : ℝ) ^ (1 / 2 : ℝ) = E p := by simp [E, hb]
        rw [hhalf, he]
        exact le_mul_of_one_le_left (zero_le_one.trans (hE p)) (hG p)
      · have hS : p ∉ S := fun h =>
          (Finset.mem_union.mp h).elim hb fun h => hn' (Nat.mem_primeFactors.mp h).2.1
        rw [ite_eq_right hS, mul_one]
        have h := orbitRankinFactor_good_le s W.labels n p (N.factorization p) hp' C 2
          (hgood₀ p hp' hb hn') (hhigh p hp' hb)
        rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
        exact h
  have hprod :
      (∏ p ∈ N.primeFactors, orbitRankinFactor s W.labels n p (N.factorization p)) ≤
        Real.exp (C * ∑' p : ℕ, 1 / (p : ℝ) ^ (3 / 2 : ℝ)) * ∏ p ∈ S, E p := by
    calc
      _ ≤ ∏ p ∈ N.primeFactors, (G p * if p ∈ S then E p else 1) :=
        Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (one_le_orbitRankinFactor ..)) hterm
      _ = (∏ p ∈ N.primeFactors, G p) *
          ∏ p ∈ N.primeFactors.filter (· ∈ S), E p := by
        rw [Finset.prod_mul_distrib, Finset.prod_filter]
      _ ≤ _ := by
        apply mul_le_mul (rankin_good_product_le _ _ hC)
        · exact Finset.prod_le_prod_of_subset_of_one_le₀
            (fun p hp => (Finset.mem_filter.mp hp).2)
            (fun p _ => zero_le_one.trans (hE p)) (fun p _ _ => hE p)
        · exact Finset.prod_nonneg (fun p _ => zero_le_one.trans (hE p))
        · positivity
  exact (coordinateSeries_cutoff_rankin s W n N hd hQ).trans
    (div_le_div_of_nonneg_right hprod (by positivity))

/-- The signed Euler product in the proof of BK (6.8), through the
prime powers dividing N. Only the orbit terms need to be multiplicative. -/
theorem orbitDensity_euler_product (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n N : ℕ) [NeZero N] :
    orbitDensity s σ n N =
      ∏ p ∈ N.primeFactors, ∑ i ∈ Finset.range (N.factorization p + 1),
        orbitTerm s σ n (p^i) := by
  let w : ArithmeticFunction ℝ := ⟨orbitTerm s σ n, by simp [orbitTerm]⟩
  have hw : w.IsMultiplicative := ⟨orbitTerm_one s σ n, fun {a b} h => orbitTerm_mul s σ n a b h⟩
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ).IsMultiplicative :=
    isMultiplicative_zeta.natCast
  rw [← sum_orbitTerm_divisors]
  change (∑ d ∈ N.divisors, w d) = _
  rw [← coe_zeta_mul_apply, (hz.mul hw).multiplicative_factorization _ (NeZero.ne N),
    Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  rfl

/-- Lower bound with the cutoff loss visible. The same modulus N
controls both the local factors and the weighted tail. -/
private theorem coordinateSeries_lower_of_factors (s : Seed) (W : Window) (n N : ℕ) [NeZero N]
    (hd : ∀ d ∈ Finset.Ico 1 W.Q, d ∣ N)
    (hQ : 0 < W.Q) (L : ℕ → ℝ)
    (hL : ∀ p ∈ N.primeFactors, 0 ≤ L p)
    (hlocal : ∀ p ∈ N.primeFactors, L p ≤
      ∑ i ∈ Finset.range (N.factorization p + 1), orbitTerm s W.labels n (p^i)) :
    (∏ p ∈ N.primeFactors, L p) -
      (∏ p ∈ N.primeFactors, orbitRankinFactor s W.labels n p (N.factorization p)) /
        (W.Q : ℝ) ^ (1 / 2 : ℝ) ≤ coordinateSeries s W n := by
  have h := (le_abs_self _).trans (coordinateSeries_cutoff_rankin s W n N hd hQ)
  have he : (∏ p ∈ N.primeFactors, L p) ≤ orbitDensity s W.labels n N := by
    rw [orbitDensity_euler_product s W.labels n N]
    (expose_names; exact Finset.prod_le_prod₀ hL hlocal)
  linarith only [h,he]

end Kontorovich.ApollonianLocalGlobal
