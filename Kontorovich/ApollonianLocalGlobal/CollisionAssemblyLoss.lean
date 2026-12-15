module

public import Kontorovich.ApollonianLocalGlobal.FrameCorrelation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Field.GeomSum

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators

/-- The divisor bound with explicit dependence on the exponent only. -/
theorem collision_divisor_card_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε := by
  classical
  let r := (2 : ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hd : 0 < r-1 := sub_pos.mpr hr
  let K := r/(r-1)
  have hK : 1 ≤ K := (le_div_iff₀ hd).mpr (by linarith)
  obtain ⟨P, hP⟩ := exists_nat_gt ((2 : ℝ)^(1/ε))
  refine ⟨K^P, pow_pos (zero_lt_one.trans_le hK) _, ?_⟩
  have hsmall (e : ℕ) : (e : ℝ)+1 ≤ K * r^e := by
    calc
      _ = ∑ _i ∈ Finset.range (e+1), (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range (e+1), r^i :=
        Finset.sum_le_sum fun i _ => one_le_pow₀ hr.le
      _ = (r^(e+1)-1)/(r-1) := geom_sum_eq (ne_of_gt hr) _
      _ ≤ r^(e+1)/(r-1) := div_le_div_of_nonneg_right (by linarith) hd.le
      _ = _ := by dsimp [K]; rw [pow_succ]; ring
  have htwo (e : ℕ) : (e : ℝ)+1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := e)
      linarith
  intro n hn
  let S := n.primeFactors
  have hcount : (S.filter (· < P)).card ≤ P := by
    simpa using Finset.card_le_card (show S.filter (· < P) ⊆ Finset.range P from
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
  have hpoint (p : ℕ) (hp : p ∈ S) : (n.factorization p : ℝ)+1 ≤
      (if p<P then K else 1) * ((p : ℝ)^ε)^(n.factorization p) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    by_cases h : p < P
    · rw [ite_eq_left h]
      exact (hsmall _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _) (by positivity))
    · rw [ite_eq_right h, one_mul]
      have hpP : (P : ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
      have hh := Real.rpow_le_rpow (by positivity) (hP.le.trans hpP) hε.le
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), one_div, inv_mul_cancel₀ hε.ne',
        Real.rpow_one] at hh
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) hh _)
  have hprod : (∏ p ∈ S, (p : ℝ)^(n.factorization p)) = (n : ℝ) := by
    simp only [← Nat.cast_pow, ← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    _ = ∏ p ∈ S, ((n.factorization p : ℝ)+1) := by
      rw [Nat.card_divisors hn, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one, S]
    _ ≤ ∏ p ∈ S, (if p<P then K else 1) * ((p : ℝ)^ε)^(n.factorization p) :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hpoint
    _ = K^(S.filter (· < P)).card * (n : ℝ)^ε := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const, ← hprod]
      congr 1
      rw [<- Real.finsetProd_rpow]
      · apply Finset.prod_congr rfl
        intro p _
        rw [← Real.rpow_mul_natCast (by positivity), mul_comm ε,
          Real.rpow_natCast_mul (by positivity)]
      · exact fun _ _ => by positivity
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hcount) (by positivity)

theorem collision_normal_key_loss_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) * (2 : ℝ)^n.primeFactors.card ≤ C * (n : ℝ)^ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := collision_divisor_card_subpower (ε/2) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := prime_factor_loss 2 (ε/2) (by norm_num) (by positivity)
  refine ⟨C₁*C₂, mul_pos hC₁ hC₂, ?_⟩
  intro n hn
  calc
    _ ≤ (C₁ * (n : ℝ)^(ε/2)) * (C₂ * (n : ℝ)^(ε/2)) :=
      mul_le_mul (h₁ n hn) (h₂ n hn) (by positivity) (by positivity)
    _ = (C₁*C₂) * ((n : ℝ)^(ε/2) * (n : ℝ)^(ε/2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero hn)]
      congr 2
      ring

end Kontorovich.ApollonianLocalGlobal
