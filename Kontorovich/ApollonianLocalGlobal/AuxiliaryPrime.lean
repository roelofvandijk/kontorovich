module

public import Kontorovich.ApollonianLocalGlobal.UniformCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The auxiliary prime in the large-modulus range of BK Lemma 5.2. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

/-- Apply Bertrand's postulate to the natural floor of the real scale. -/
private theorem exists_auxiliary_prime (X : ℝ) (hX : 3 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ X ≤ (p : ℝ) ∧ (p : ℝ) ≤ 3 * X := by
  have hn : 3 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  obtain ⟨p, hp, hnp, hpn⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ⌊X⌋₊ (by omega)
  have hlo : (⌊X⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnp
  have hhi : (p : ℝ) ≤ 2 * (⌊X⌋₊ : ℝ) := by exact_mod_cast hpn
  have hX0 : 0 ≤ X := by linarith
  refine ⟨p, hp, by omega, (Nat.lt_floor_add_one X).le.trans hlo, ?_⟩
  have hf := Nat.floor_le hX0
  linarith

/-- The auxiliary prime has a balanced mass error throughout the specified range. -/
private theorem two_factor_large_count_at_scale {ι κ : Type*}
    (s : Seed) (j : Fin 4) (I : Finset ι) (J : Finset κ)
    (left : ι → List (Fin 4)) (right : κ → List (Fin 4))
    (H q : ℕ) (a : ℤ)
    (height : ∀ i ∈ I, ∀ k, |outputRow j (left i) k| ≤ (H : ℤ))
    (large : 24 * (2 * H)^4 < q)
    (T E X : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E) (hX : 3 ≤ X)
    (hbal : (3 * X)^3 * E ≤ T)
    (hm : ∀ p : ℕ, p.Prime → X ≤ (p : ℝ) → (p : ℝ) ≤ 3 * X → ∀ x,
      ((I.filter (fun i => reduceQuad p (outputRow j (left i)) = x)).card : ℝ)
        ≤ T / (p : ℝ)^3 + E) :
    (∑ i ∈ I, ((J.filter fun z =>
      (q : ℤ) ∣ orbit s.bend (right z ++ left i) j - a).card : ℝ)) ≤
      J.card * (4 * T / X) := by
  obtain ⟨p, hprime, hp, hlo, hhi⟩ := exists_auxiliary_prime X hX
  let _ : Fact p.Prime := ⟨hprime⟩
  have hpow : (p : ℝ)^3 ≤ (3 * X)^3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) hhi 3
  have hb : (p : ℝ)^3 * E ≤ T :=
    (mul_le_mul_of_nonneg_right hpow he).trans hbal
  have hc := two_factor_large_count hp s j I J left right H q a height large
    T E ht he hb (hm p hprime hlo hhi)
  have hX0 : 0 < X := by linarith
  exact hc.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ht) hX0 hlo)
    (Nat.cast_nonneg J.card))

/-- A balanced auxiliary-prime scale at least `q ^ η` yields the power saving. -/
theorem two_factor_large_count_power_saving {ι κ : Type*}
    (s : Seed) (j : Fin 4) (I : Finset ι) (J : Finset κ)
    (left : ι → List (Fin 4)) (right : κ → List (Fin 4))
    (H q : ℕ) (a : ℤ)
    (height : ∀ i ∈ I, ∀ k, |outputRow j (left i) k| ≤ (H : ℤ))
    (large : 24 * (2 * H)^4 < q)
    (T E X η : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E) (hX : 3 ≤ X)
    (hbal : (3 * X)^3 * E ≤ T) (hη : (q : ℝ) ^ η ≤ X)
    (hm : ∀ p : ℕ, p.Prime → X ≤ (p : ℝ) → (p : ℝ) ≤ 3 * X → ∀ x,
      ((I.filter (fun i => reduceQuad p (outputRow j (left i)) = x)).card : ℝ)
        ≤ T / (p : ℝ)^3 + E) :
    (∑ i ∈ I, ((J.filter fun z =>
      (q : ℤ) ∣ orbit s.bend (right z ++ left i) j - a).card : ℝ)) ≤
      J.card * (4 * T / (q : ℝ) ^ η) := by
  have hc := two_factor_large_count_at_scale s j I J left right H q a height large
    T E X ht he hX hbal hm
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (Nat.zero_le (24 * (2 * H)^4)).trans_lt large
  exact hc.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ht) (Real.rpow_pos_of_pos hq η) hη)
    (Nat.cast_nonneg J.card))

end Kontorovich.ApollonianLocalGlobal
