module
public import Kontorovich.ApollonianLocalGlobal.PairDigit
public import Kontorovich.ApollonianLocalGlobal.PrimeAction
public import Kontorovich.ApollonianLocalGlobal.GoodPrimeBound
public import Kontorovich.ApollonianLocalGlobal.EulerLower
public import Kontorovich.ApollonianLocalGlobal.EulerUpper
public import Kontorovich.ApollonianLocalGlobal.RankinSubpower

/-! BK (6.8). Uniform estimates for the orbit, including the
imprimitive spatial pairs of Theorem 6.2. No external group-image or
local-density assumption enters these three estimates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset

private theorem good_orbit_bounds (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (¬p ∣ n → |orbitTerm s σ n p| ≤ 2/(p:ℝ)^2) ∧
    (p ∣ n → |orbitTerm s σ n p| ≤ 2/(p:ℝ)) := by
  let : Fact p.Prime := ⟨hp⟩
  exact orbitTerm_good_prime_bound s σ n h5 (localOrbit_eq_primitiveCone s σ h5)

private theorem pairSeries_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Seed) (W : Window) (xy : ℕ × ℕ) (n : ℕ),
      0 < n → |pairSeries s W xy n| ≤ C * (n:ℝ)^ε := by
  obtain ⟨C,hC,H⟩ := arithmetic_sum_abs_le_subpower 2 ε (by norm_num) hε
  refine ⟨C,hC,?_⟩
  intro s W xy n hn
  rw [pairSeries_eq_sum]
  have hg (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
      pairTerm s W.labels xy n p = orbitTerm s W.labels n p := by
    let : Fact p.Prime := ⟨hp⟩
    exact pairTerm_eq_orbitTerm_of_primitiveCone s W.labels xy n p
      (localOrbit_eq_primitiveCone s W.labels h5)
  refine (abs_sum_le_sum_abs _ _).trans (H n W.Q (pairTerm s W.labels xy n)
    hn.ne' (by simp [pairTerm]) (pairTerm_one ..) (pairTerm_mul s W.labels xy n) (pairTerm_le_modulus s W.labels xy n)
    ?_ ?_ ?_)
  · intro p hp h5
    rw [hg p hp h5]
    obtain ⟨h₀,h₁⟩ := good_orbit_bounds s W.labels n p hp h5
    by_cases h : p ∣ n
    · exact h₁ h
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
      exact (h₀ h).trans (div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by nlinarith))
  · intro p hp h5 h
    rw [hg p hp h5]
    exact (good_orbit_bounds s W.labels n p hp h5).1 h
  · intro p i hp hi
    by_cases h : p = 2
    · subst p
      exact pairTerm_dyadic_high s W.labels xy n i (by simpa using hi)
    exact pairTerm_odd_high s W.labels xy n p hp h i (by simpa [h] using hi)

private theorem orbit_local_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (s : Seed) (σ : Equiv.Perm (Fin 4))
      (n m : ℕ) [NeZero m], 0 < n → n ∈ admissible (labelBends s (σ 3)) →
      c / (n:ℝ)^ε ≤ orbitDensity s σ n m ∧
      (∏ p ∈ m.primeFactors, orbitRankinFactor s σ n p (m.factorization p)) ≤ C*(n:ℝ)^ε := by
  obtain ⟨c,hc,H⟩ := orbitDensity_lower_of_good_prime_bounds ε 2 hε (by norm_num)
  obtain ⟨C,hC,G⟩ := orbitRankin_product_subpower ε hε
  refine ⟨c,C,hc,hC,?_⟩
  intro s σ n m _ hn ha
  have g := good_orbit_bounds s σ n
  exact ⟨H s σ n m hn ha (fun p hp h => (g p hp h).1) (fun p hp h => (g p hp h).2),
    G s σ n m hn (NeZero.pos _) (fun p hp h => (g p hp h).1) (fun p hp h => (g p hp h).2)⟩

private theorem shell_subpower_absorb (η C : ℝ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, n < 2^(k+1) →
      C * (n:ℝ)^(η/2) ≤ ((2:ℝ)^k)^η := by
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt (C*(2:ℝ)^(η/2))
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) (by linarith : 0 < η/2))
  refine ⟨k₀,?_⟩
  intro k hk n hn
  have he : C * (2:ℝ)^(η/2) ≤ ((2:ℝ)^k)^(η/2) := by
    refine hk₀.le.trans ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [mul_comm (η/2)]
    gcongr
  have hn' : (n:ℝ) ≤ 2 * (2:ℝ)^k := by
    rw [pow_succ'] at hn
    exact_mod_cast hn.le
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn'
    (by positivity : 0 ≤ η/2)) hC).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity),add_halves]

theorem local_shell_estimates (η : ℝ) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (s : Seed) (W : Window) (n m : ℕ) [NeZero m],
      0 < n → n < 2^(k+1) → n ∈ admissible (labelBends s (W.labels 3)) →
      let R := ((2:ℝ)^k)^η
      R^4 ≤ (W.Q:ℝ) →
      (∀ xy, |pairSeries s W xy n| ≤ R) ∧ 2/R ≤ orbitDensity s W.labels n m ∧
        (∏ p ∈ m.primeFactors, orbitRankinFactor s W.labels n p (m.factorization p)) /
          (W.Q:ℝ)^(1/2:ℝ) ≤ 1/R := by
  have he : 0 < η/2 := by positivity
  obtain ⟨c,C,hc,hC,H⟩ := orbit_local_subpower _ he
  obtain ⟨B,hB,G⟩ := pairSeries_subpower _ he
  obtain ⟨k₀,h₀⟩ := shell_subpower_absorb η (B+C+2/c) hη (by positivity)
  refine ⟨k₀,?_⟩
  intro k hk s W n m _ hn hn' ha R hQ
  obtain ⟨hd,ht⟩ := H s W.labels n m hn ha
  have hR : 0 < R := by unfold R; positivity
  have hab (x : ℝ) (hx : x ≤ B+C+2/c) : x*(n:ℝ)^(η/2) ≤ R :=
    (mul_le_mul_of_nonneg_right hx (by positivity)).trans (h₀ k hk n hn')
  have hu : 0 < 2/c := by positivity
  refine ⟨fun xy => (G s W xy n hn).trans (hab B (by linarith)), ?_, ?_⟩
  · have hh := hab (2/c) (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hh
    exact le_trans ((div_le_div_iff₀ hR (by positivity)).mpr (by linarith)) hd
  · have hq : R * R ≤ (W.Q:ℝ)^(1/2:ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hQ (by norm_num : (0:ℝ) ≤ 1/2))
      rw [← Real.rpow_natCast_mul hR.le]
      norm_num [pow_two]
    have hq' := (mul_pos hR hR).trans_le hq
    rw [div_le_div_iff₀ hq' hR,one_mul]
    exact (mul_le_mul_of_nonneg_right (ht.trans (hab C (by linarith))) hR.le).trans hq

end Kontorovich.ApollonianLocalGlobal
