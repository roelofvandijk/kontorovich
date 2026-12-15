module

public import Kontorovich.ApollonianLocalGlobal.LocalTail
public import Kontorovich.ApollonianLocalGlobal.Stabilization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform subpower control of the finite Rankin product in BK §6.
The primes dividing the target are the only good primes that need the
subpower bound. At 2 and 3 the local densities stabilize. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem rankin_orbitTerm_le_modulus (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n d : ℕ) [NeZero d] : |orbitTerm s σ n d| ≤ (d : ℝ) := by
  rw [orbitTerm, dite_eq_right (NeZero.ne d), abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (localOrbit s σ d).card)]
  by_cases hc : (localOrbit s σ d).card = 0
  · simp [hc]
  · have hc' : (0 : ℝ) < (localOrbit s σ d).card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    apply (div_le_iff₀ hc').mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v ∈ localOrbit s σ d, (d : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        exact (abs_localRamanujan_le_totient d n (v 3)).trans
          (by exact_mod_cast Nat.totient_le d)
      _ = _ := by simp [mul_comm]

private theorem rankin_capped (s : Seed) (σ : Equiv.Perm (Fin 4)) (n p k K : ℕ)
    (hz : ∀ i, K < i → orbitTerm s σ n (p^i) = 0) :
    orbitRankinFactor s σ n p k ≤ orbitRankinFactor s σ n p K := by
  unfold orbitRankinFactor
  by_cases hk : k ≤ K
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
      (fun e _ _ => by unfold orbitRankinWeight; positivity)
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (by omega)))
    intro e _ he
    have h : K < e := by simpa [not_lt] using he
    simp [orbitRankinWeight, hz e h]

private theorem rankin_exceptional_factor_le (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k : ℕ) (hp : p.Prime) (hp' : p < 5) :
    orbitRankinFactor s σ n p k ≤ 3000 := by
  have hp₃ : p ≤ 3 := by
    by_contra! h
    obtain rfl : p = 4 := by omega
    exact (by decide : ¬Nat.Prime 4) hp
  have hz (i : ℕ) (hi : 3 < i) : orbitTerm s σ n (p^i) = 0 := by
    by_cases h : p = 2
    · subst p
      exact orbitTerm_dyadic_high s σ n i hi
    · exact orbitTerm_odd_high s σ n p hp h i (by omega)
  refine (rankin_capped s σ n p k 3 hz).trans ?_
  unfold orbitRankinFactor
  calc
    _ ≤ ∑ _e ∈ Finset.range (3+1), (729 : ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      have he' : e ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp he)
      let : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hlo : (1 : ℝ) ≤ ((p^e : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ p^e from pow_pos hp.pos _)
      have hhi : ((p^e : ℕ) : ℝ) ≤ 27 := by
        exact_mod_cast (show p^e ≤ 27 from
          (Nat.pow_le_pow_left hp₃ _).trans (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) he'))
      have hs : ((p^e : ℕ) : ℝ) ^ (1/2 : ℝ) ≤ ((p^e : ℕ) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hlo (show (1/2 : ℝ) ≤ 1 by norm_num)
      unfold orbitRankinWeight
      calc
        _ ≤ ((p^e : ℕ) : ℝ) ^ (1/2 : ℝ) * ((p^e : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (rankin_orbitTerm_le_modulus s σ n _) (by positivity)
        _ ≤ ((p^e : ℕ) : ℝ) * ((p^e : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ ≤ 27 * 27 := mul_le_mul hhi hhi (by positivity) (by norm_num)
        _ = _ := by norm_num
    _ ≤ _ := by norm_num

private theorem rankin_good_factor_le (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k j : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : |orbitTerm s σ n p| ≤ 2/(p : ℝ)^j) :
    orbitRankinFactor s σ n p k ≤ 1 + 2/(p : ℝ)^((j : ℝ)-1/2) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  refine (rankin_capped s σ n p k 1 (orbitTerm_odd_high s σ n p hp hp₂)).trans ?_
  have hsum : orbitRankinFactor s σ n p 1 = 1 + orbitRankinWeight s σ n p := by
    simp [orbitRankinFactor, orbitRankinWeight, Finset.sum_range_succ, orbitTerm_one]
  rw [hsum]
  apply add_le_add_right
  calc
    orbitRankinWeight s σ n p ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (2 / (p : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hp0, Real.rpow_natCast, div_div_eq_mul_div, mul_comm 2, mul_div_assoc]

/-- The product of `p^ε` over any subset of the prime divisors of `n`
is at most `n^ε`. -/
private theorem prime_subset_prod_rpow_le (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, (p : ℝ)^ε) ≤ (n : ℝ)^ε := by
  refine (Finset.prod_le_prod_of_subset_of_one_le₀ hS
    (fun p _ => Real.rpow_nonneg (by positivity) _) ?_).trans ?_
  · intro p hp _
    exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) hε
  · rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← Nat.cast_prod]
    exact Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)) hε

/-- The two good-prime estimates and the proved high-power stabilization
give a constant independent of the seed, labels, target and modulus. -/
theorem orbitRankin_product_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ K > 0, ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (n m : ℕ), 0 < n → 0 < m →
      (∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ n →
        |orbitTerm s σ n p| ≤ 2/(p : ℝ)^2) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n →
        |orbitTerm s σ n p| ≤ 2/(p : ℝ)) →
      (∏ p ∈ m.primeFactors, orbitRankinFactor s σ n p (m.factorization p)) ≤ K*(n : ℝ)^ε := by
  classical
  obtain ⟨L, hL⟩ := exists_nat_ge (max (5 : ℝ) ((3 : ℝ)^ε⁻¹))
  have hL₅ : 5 ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  let E := Real.exp (2 * ∑' p : ℕ, 1/(p : ℝ)^(3/2 : ℝ))
  refine ⟨(3000 : ℝ)^L * E, by dsimp [E]; positivity, ?_⟩
  intro s σ n m hn hm good₀ good₁
  let R (p : ℕ) := orbitRankinFactor s σ n p (m.factorization p)
  let F (p : ℕ) : ℝ := if p < L then 3000 else 1
  let G (p : ℕ) : ℝ := 1 + 2/(p : ℝ)^(3/2 : ℝ)
  let D (p : ℕ) : ℝ := if p ∈ n.primeFactors then (p : ℝ)^ε else 1
  have hG (p : ℕ) : 1 ≤ G p := le_add_of_nonneg_right (by positivity)
  have hD (p : ℕ) : 1 ≤ D p := by
    by_cases h : p ∈ n.primeFactors
    · simp only [D, ite_eq_left h]
      exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le) hε.le
    · simp only [D, ite_eq_right h, le_rfl]
  have h0 (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (h : ¬p ∣ n) : R p ≤ G p := by
    have hh := rankin_good_factor_le s σ n p (m.factorization p) 2 hp (by omega) (good₀ p hp hp₅ h)
    norm_num at hh
    exact hh
  have h1 (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (h : p ∣ n) :
      R p ≤ 1 + 2/(p : ℝ)^(1/2 : ℝ) := by
    have hh := rankin_good_factor_le s σ n p (m.factorization p) 1 hp (by omega)
      (by simpa only [pow_one] using good₁ p hp hp₅ h)
    norm_num at hh
    exact hh
  have hthree (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a) :
      1 + 2/(p : ℝ)^a ≤ 3 := by
    have hu := Real.one_le_rpow (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p) ha
    have hv : 2/(p : ℝ)^a ≤ (2 : ℝ) := div_le_self (by norm_num) hu
    linarith
  have hfactor (p : ℕ) (hp : p.Prime) : R p ≤ F p * (G p * D p) := by
    by_cases hpL : p < L
    · have hcap : R p ≤ 3000 := by
        by_cases hp₅ : 5 ≤ p
        · by_cases hpdiv : p ∣ n
          · exact (h1 p hp hp₅ hpdiv).trans ((hthree p hp _ (by norm_num)).trans (by norm_num))
          · exact (h0 p hp hp₅ hpdiv).trans ((hthree p hp _ (by norm_num)).trans (by norm_num))
        · exact rankin_exceptional_factor_le s σ n p _ hp (by omega)
      simp only [F, ite_eq_left hpL]
      have hGD : 1 ≤ G p * D p := (hD p).trans
        (le_mul_of_one_le_left (zero_le_one.trans (hD p)) (hG p))
      exact hcap.trans (le_mul_of_one_le_right (by norm_num) hGD)
    · have hp₅ : 5 ≤ p := hL₅.trans (Nat.le_of_not_gt hpL)
      simp only [F, ite_eq_right hpL, one_mul]
      by_cases hpdiv : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdiv, hn.ne'⟩
        have hbase : (3 : ℝ)^ε⁻¹ ≤ p := (le_max_right _ _).trans
          (hL.trans (by exact_mod_cast Nat.le_of_not_gt hpL))
        have hpow : (3 : ℝ) ≤ (p : ℝ)^ε := by
          simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 3) hε.ne'] using
            Real.rpow_le_rpow (by positivity) hbase hε.le
        simp only [D, ite_eq_left hmem]
        exact (h1 p hp hp₅ hpdiv).trans ((hthree p hp _ (by norm_num)).trans
          (hpow.trans (le_mul_of_one_le_left (by positivity) (hG p))))
      · have hmem : p ∉ n.primeFactors := fun h => hpdiv (Nat.mem_primeFactors.mp h).2.1
        simpa only [D, ite_eq_right hmem, mul_one] using h0 p hp hp₅ hpdiv
  have hFprod : (∏ p ∈ m.primeFactors, F p) ≤ (3000 : ℝ)^L := by
    change (∏ p ∈ m.primeFactors, if p < L then (3000 : ℝ) else 1) ≤ _
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    have hsub : m.primeFactors.filter (· < L) ⊆ Finset.range L :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hDprod : (∏ p ∈ m.primeFactors, D p) ≤ (n : ℝ)^ε := by
    change (∏ p ∈ m.primeFactors, if p ∈ n.primeFactors then (p : ℝ)^ε else 1) ≤ _
    rw [← Finset.prod_filter]
    exact prime_subset_prod_rpow_le n hn ε hε.le _ (fun p hp => (Finset.mem_filter.mp hp).2)
  have hGprod : (∏ p ∈ m.primeFactors, G p) ≤ E := by
    have hs : Summable (fun p : ℕ => 1/(p : ℝ)^(3/2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    calc
      _ ≤ ∏ p ∈ m.primeFactors, Real.exp (2 * (1/(p : ℝ)^(3/2 : ℝ))) := by
        apply Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (hG p))
        intro p _
        simpa only [G, mul_one_div, add_comm] using
          Real.add_one_le_exp (2 * (1/(p : ℝ)^(3/2 : ℝ)))
      _ ≤ _ := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num))
  calc
    _ ≤ ∏ p ∈ m.primeFactors, F p * (G p * D p) := by
      apply Finset.prod_le_prod₀
      · intro p _
        dsimp [orbitRankinFactor, orbitRankinWeight]
        positivity
      · intro p hp
        exact hfactor p (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ m.primeFactors, F p) * ((∏ p ∈ m.primeFactors, G p) * ∏ p ∈ m.primeFactors, D p) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ ≤ (3000 : ℝ)^L * (E * (n : ℝ)^ε) := by
      have hDnn := Finset.prod_nonneg (s := m.primeFactors) (fun p _ => zero_le_one.trans (hD p))
      have hGnn := Finset.prod_nonneg (s := m.primeFactors) (fun p _ => zero_le_one.trans (hG p))
      exact mul_le_mul hFprod (mul_le_mul hGprod hDprod hDnn (by dsimp [E]; positivity))
        (mul_nonneg hGnn hDnn) (by positivity)
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
