module

public import Kontorovich.ApollonianLocalGlobal.LocalTail
import Kontorovich.ApollonianLocalGlobal.Stabilization
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem orbitDensity_prime_power_eq_of_tail_zero (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k e : ℕ) [Fact p.Prime] (hke : k ≤ e)
    (hzero : ∀ i, k < i → orbitTerm s σ n (p^i) = 0) :
    orbitDensity s σ n (p^e) = orbitDensity s σ n (p^k) := by
  induction e with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ e ih =>
    by_cases hk : k = e+1
    · simp [hk]
    have hz := hzero (e+1) (by omega)
    have hdiff := orbitTerm_prime_power s σ n (p := p) e
    rw [hz] at hdiff
    exact (sub_eq_zero.mp hdiff.symm).trans (ih (by omega))

private theorem orbitDensity_inv_le_card_bound (s : Seed) (σ : Equiv.Perm (Fin 4)) (n q : ℕ)
    [NeZero q] (hn : n ∈ admissible (labelBends s (σ 3))) :
    (orbitDensity s σ n q)⁻¹ ≤ (q : ℝ)^4 := by
  let O := localOrbit s σ q
  let S := O.filter (fun v => v 3 = (n : ZMod q))
  have hs : 1 ≤ S.card := label_coordinate_slice_pos s σ rfl q hn
  have ho : O.card ≤ q^4 := by
    calc
      _ ≤ Fintype.card (Fin 4 → ZMod q) := Finset.card_le_univ O
      _ = _ := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hden : (1 : ℝ) ≤ (q : ℝ) * (S.card : ℝ) := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hq (by exact_mod_cast hs) (by positivity) (by positivity)
  change (((q : ℝ) * (S.card : ℝ)) / (O.card : ℝ))⁻¹ ≤ _
  rw [inv_div]
  exact (div_le_self (by positivity) hden).trans (by exact_mod_cast ho)

theorem orbitDensity_lower_of_good_prime_bounds (ε C : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (n m : ℕ) [NeZero m],
      0 < n → n ∈ admissible (labelBends s (σ 3)) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ n → |orbitTerm s σ n p| ≤ C / (p : ℝ)^2) →
      (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → |orbitTerm s σ n p| ≤ C / (p : ℝ)) →
      c / (n : ℝ)^ε ≤ orbitDensity s σ n m := by
  classical
  have hδ : 0 < (2 : ℝ)^ε - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  obtain ⟨P, hP⟩ :=
    exists_nat_gt (max 5 (max (2*C) (2*C / ((2 : ℝ)^ε - 1))))
  have hP5 : 5 ≤ P := by
    exact_mod_cast (le_max_left (5 : ℝ) _).trans hP.le
  let K : ℝ := (P : ℝ)^12
  have hK : 1 ≤ K := one_le_pow₀ (by exact_mod_cast (show 1 ≤ P by omega))
  let E := Real.exp ((2*C) * ∑' p : ℕ, 1 / (p : ℝ)^2)
  let U := K^P * E
  have hU : 0 < U := mul_pos (pow_pos (zero_lt_one.trans_le hK) _) (Real.exp_pos _)
  refine ⟨U⁻¹, inv_pos.mpr hU, ?_⟩
  intro s σ n m hm hn hnA hgood₀ hgood₁
  let F (p : ℕ) := ∑ i ∈ Finset.range (m.factorization p + 1), orbitTerm s σ n (p^i)
  let S (p : ℕ) := if p < P then K else 1
  let G (p : ℕ) := 1 + (2*C) / (p : ℝ)^2
  let D (p : ℕ) := if p ∣ n then (p : ℝ)^ε else 1
  have hG (p : ℕ) : 1 ≤ G p := le_add_of_nonneg_right (by positivity)
  have hD (p : ℕ) (hp : p.Prime) : 1 ≤ D p := by
    unfold D
    split_ifs
    · exact Real.one_le_rpow (by exact_mod_cast hp.one_lt.le) hε.le
    · rfl
  have hinv (x : ℝ) (hx : |x| ≤ 1/2) : (1+x)⁻¹ ≤ 1+2*|x| := by
    have hh : 0 < 1+x := by linarith [neg_abs_le x]
    rw [← one_div]
    refine (div_le_iff₀ hh).mpr ?_
    have hmul := mul_nonneg (abs_nonneg x) (show 0 ≤ 1-2*|x| by linarith)
    calc
      1 ≤ (1+2*|x|)*(1-|x|) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [neg_abs_le x]) (by positivity)
  have hF (p : ℕ) (hp : p ∈ m.primeFactors) : (F p)⁻¹ ≤ S p * G p * D p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    have hpe := hpp.factorization_pos_of_dvd (NeZero.ne m) (Nat.dvd_of_mem_primeFactors hp)
    have hFd : F p = orbitDensity s σ n (p^m.factorization p) :=
      (partialEulerFactor s σ n hnA (m.factorization p)).1
    by_cases hlt : p < P
    · let j := min (m.factorization p) 3
      have hzero (i : ℕ) (hi : 3 < i) : orbitTerm s σ n (p^i) = 0 := by
        by_cases hp2 : p = 2
        · subst p
          exact orbitTerm_dyadic_high s σ n i hi
        · exact orbitTerm_odd_high s σ n p hpp hp2 i (by omega)
      have hstable : orbitDensity s σ n (p^m.factorization p) =
          orbitDensity s σ n (p^j) := by
        by_cases hj : m.factorization p ≤ 3
        · rw [show j = m.factorization p from min_eq_left hj]
        · rw [show j = 3 from min_eq_right (by omega)]
          exact orbitDensity_prime_power_eq_of_tail_zero s σ n p 3 _ (by omega) hzero
      have hpow : p^j ≤ P^3 := (Nat.pow_le_pow_right hpp.pos (min_le_right _ _)).trans
        (Nat.pow_le_pow_left hlt.le 3)
      have hbound : (F p)⁻¹ ≤ K := by
        rw [hFd, hstable]
        calc
          _ ≤ ((p^j : ℕ) : ℝ)^4 := orbitDensity_inv_le_card_bound s σ n _ hnA
          _ ≤ ((P : ℝ)^3)^4 := pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast hpow) 4
          _ = K := by rw [← pow_mul]
      rw [show S p = K from ite_eq_left hlt]
      exact hbound.trans ((le_mul_of_one_le_right (by positivity) (hG p)).trans
        (le_mul_of_one_le_right (by positivity : 0 ≤ K * G p) (hD p hpp)))
    · have hPp : P ≤ p := by omega
      have h5 : 5 ≤ p := hP5.trans hPp
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hcast : (P : ℝ) ≤ p := by exact_mod_cast hPp
      have hthreshold := hP.le.trans hcast
      have hlarge₁ : 2*C ≤ (p : ℝ) := (le_max_left _ _).trans
        ((le_max_right _ _).trans hthreshold)
      have hlarge₂ : 2*C / ((2 : ℝ)^ε-1) ≤ (p : ℝ) := (le_max_right _ _).trans
        ((le_max_right _ _).trans hthreshold)
      have hlargeF : F p = 1 + orbitTerm s σ n p := by
        rw [hFd, orbitDensity_prime_power_eq_of_tail_zero s σ n p 1 _
          (by omega) (fun i hi => orbitTerm_odd_high s σ n p hpp (by omega) i hi),
          ← (partialEulerFactor s σ n hnA (p := p) 1).1]
        simp [Finset.sum_range_succ, orbitTerm_one]
      have hbasic : |orbitTerm s σ n p| ≤ C / p := by
        by_cases hpn : p ∣ n
        · exact hgood₁ p hpp h5 hpn
        · exact (hgood₀ p hpp h5 hpn).trans
            (div_le_div_of_nonneg_left hC hp0 (by nlinarith))
      have hhalf : C / (p : ℝ) ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
      rw [hlargeF, show S p = 1 from ite_eq_right hlt, one_mul]
      refine (hinv _ (hbasic.trans hhalf)).trans ?_
      by_cases hpn : p ∣ n
      · have hsmall : 2*C / (p : ℝ) ≤ (2 : ℝ)^ε-1 := (div_le_iff₀ hp0).mpr (by
          simpa only [mul_comm] using (div_le_iff₀ hδ).mp hlarge₂)
        calc
          _ ≤ 1 + 2*C / (p : ℝ) := by rw [mul_div_assoc]; gcongr
          _ ≤ (2 : ℝ)^ε := by linarith
          _ ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hpp.two_le) hε.le
          _ ≤ _ := by
            rw [show D p = (p : ℝ)^ε from ite_eq_left hpn]
            exact le_mul_of_one_le_left (by positivity) (hG p)
      · rw [show D p = 1 from ite_eq_right hpn, mul_one]
        change _ ≤ 1 + 2*C / (p : ℝ)^2
        rw [mul_div_assoc]
        gcongr
        exact hgood₀ p hpp h5 hpn
  have hprodS : (∏ p ∈ m.primeFactors, S p) ≤ K^P := by
    dsimp only [S]
    rw [← Finset.prod_filter, Finset.prod_const]
    apply pow_le_pow_right₀ hK
    calc
      _ ≤ (Finset.range P).card := Finset.card_le_card fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = P := Finset.card_range P
  have hprodG : (∏ p ∈ m.primeFactors, G p) ≤ E := by
    have hs : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    calc
      _ ≤ ∏ p ∈ m.primeFactors, Real.exp ((2*C) * (1 / (p : ℝ)^2)) := by
        apply Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (hG p))
        intro p _
        change (1 : ℝ) + (2*C) / (p : ℝ)^2 ≤ Real.exp ((2*C) * (1 / (p : ℝ)^2))
        rw [mul_one_div, add_comm (1 : ℝ)]
        exact Real.add_one_le_exp _
      _ ≤ E := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity))
  have hprodD : (∏ p ∈ m.primeFactors, D p) ≤ (n : ℝ)^ε := by
    dsimp only [D]
    rw [← Finset.prod_filter]
    have hsub : m.primeFactors.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hp, hpn⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpn, hn.ne'⟩
    have hpowProd (T : Finset ℕ) : (∏ p ∈ T, (p : ℝ)^ε) = (∏ p ∈ T, (p : ℝ))^ε := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert p T hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp, ih,
          Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ)^ε := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
        intro p hp _
        exact Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) hε.le
      _ ≤ _ := by
        rw [hpowProd, ← Nat.cast_prod]
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)) hε.le
  have hrec : (orbitDensity s σ n m)⁻¹ ≤ U * (n : ℝ)^ε := by
    rw [orbitDensity_euler_product, ← Finset.prod_inv_distrib]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, S p * G p * D p :=
        Finset.prod_le_prod₀ (fun p hp => inv_nonneg.mpr (by
          have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
          obtain ⟨he, hpos⟩ := partialEulerFactor s σ n hnA (p := p) (m.factorization p)
          change F p = _ at he
          rw [he]
          exact hpos.le)) hF
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        apply mul_le_mul (mul_le_mul hprodS hprodG _ (by positivity)) hprodD _ (by positivity)
        · exact Finset.prod_nonneg fun p _ => zero_le_one.trans (hG p)
        · exact Finset.prod_nonneg fun p hp => zero_le_one.trans (hD p (Nat.prime_of_mem_primeFactors hp))
  have ho : 0 < orbitDensity s σ n m := orbitDensity_pos s σ n m hnA
  calc
    _ = (U * (n : ℝ)^ε)⁻¹ := by simp only [U, div_eq_mul_inv, mul_inv]
    _ ≤ _ := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr ho) hrec

end Kontorovich.ApollonianLocalGlobal
