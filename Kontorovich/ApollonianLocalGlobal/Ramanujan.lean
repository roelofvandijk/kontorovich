module

public import Kontorovich.ApollonianLocalGlobal.SingularSeries
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanPrimePower
import Mathlib.Data.Nat.Factorization.Induction

/-! Exact prime-power evaluation of the local singular-series weights. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem localRamanujan_eq_ramanujanSum_re (q : ℕ) [NeZero q] (n : ℕ) (b : ZMod q) :
    localRamanujan q n b = (ZMod.ramanujanSum q (b - (n : ZMod q))).re := by
  rw [ZMod.ramanujanSum_eq_sum_coprime, localRamanujan]
  simp only [← Complex.reCLM_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem localRamanujan_eq_intRamanujanSum (q : ℕ) [NeZero q] (n : ℕ) (b : ℤ) :
    localRamanujan q n (b : ZMod q) = (ZMod.intRamanujanSum q (b - n) : ℝ) := by
  rw [localRamanujan_eq_ramanujanSum_re, ← Int.cast_natCast n, ← Int.cast_sub,
    ZMod.ramanujanSum_intCast_eq_intRamanujanSum]
  simp

/-- At p^(k+1), the Ramanujan weight is the difference of the two consecutive
divisibility counts. The bend representative may be any integer. -/
private theorem localRamanujan_prime_pow_succ_int {p : ℕ} (hp : p.Prime) (k n : ℕ)
    [NeZero (p ^ (k + 1))] (b : ℤ) :
    localRamanujan (p ^ (k + 1)) n (b : ZMod (p ^ (k + 1))) =
      (if (p : ℤ) ^ (k + 1) ∣ b - n then (p : ℝ) ^ (k + 1) else 0) -
        (if (p : ℤ) ^ k ∣ b - n then (p : ℝ) ^ k else 0) := by
  rw [localRamanujan_eq_intRamanujanSum,
    ZMod.intRamanujanSum_prime_pow_ite_dvd hp (by omega)]
  simp only [Nat.add_sub_cancel]
  by_cases h : (p : ℤ) ^ (k + 1) ∣ b - n
  · have h' : (p : ℤ) ^ k ∣ b - n := (pow_dvd_pow _ (Nat.le_succ k)).trans h
    have htot : (p ^ (k + 1)).totient + p ^ k = p ^ (k + 1) := by
      rw [Nat.totient_prime_pow_succ hp k, ← mul_add_one, Nat.sub_add_cancel hp.one_le, pow_succ]
    simp only [ite_eq_left h, ite_eq_left h', Int.cast_natCast]
    apply eq_sub_of_add_eq
    exact_mod_cast htot
  · by_cases h' : (p : ℤ) ^ k ∣ b - n
    · simp [h, h']
    · simp [h, h']

/-- The divisibility formula using the canonical representative of a residue. -/
private theorem localRamanujan_prime_pow_succ {p : ℕ} (hp : p.Prime) (k n : ℕ)
    [NeZero (p ^ (k + 1))] (b : ZMod (p ^ (k + 1))) :
    localRamanujan (p ^ (k + 1)) n b =
      (if (p : ℤ) ^ (k + 1) ∣ (b.val : ℤ) - n then (p : ℝ) ^ (k + 1) else 0) -
        (if (p : ℤ) ^ k ∣ (b.val : ℤ) - n then (p : ℝ) ^ k else 0) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    localRamanujan_prime_pow_succ_int hp k n (b.val : ℤ)

theorem abs_localRamanujan_le_totient (q : ℕ) [NeZero q] (n : ℕ) (b : ZMod q) :
    |localRamanujan q n b| ≤ q.totient := by
  rw [localRamanujan_eq_ramanujanSum_re]
  exact (Complex.abs_re_le_norm _).trans (ZMod.norm_ramanujanSum_le_totient q (b - n))

private theorem abs_int_ramanujanSum_le_gcd (q : ℕ) (a : ℤ) :
    |ZMod.intRamanujanSum q a| ≤ (Int.gcd a q : ℤ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [ZMod.intRamanujanSum_prime_pow_ite_dvd hp (by omega)]
      simp only [Nat.add_sub_cancel]
      have hpow : p ^ k ∣ p ^ (k + 1) := Nat.pow_dvd_pow p (Nat.le_succ k)
      by_cases h : (p : ℤ) ^ (k + 1) ∣ a
      · have hd : p ^ (k + 1) ∣ a.natAbs :=
          Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using h)
        rw [ite_eq_left h, abs_of_nonneg (by positivity), Int.gcd_eq_natAbs_gcd_natAbs,
          Int.natAbs_natCast, Nat.gcd_eq_right hd]
        exact_mod_cast Nat.totient_le (p ^ (k + 1))
      · rw [ite_eq_right h]
        by_cases h' : (p : ℤ) ^ k ∣ a
        · have hd : p ^ k ∣ a.natAbs :=
            Int.natCast_dvd.mp (by simpa only [Nat.cast_pow] using h')
          rw [ite_eq_left h', abs_neg, abs_of_nonneg (by positivity), Int.gcd_eq_natAbs_gcd_natAbs,
            Int.natAbs_natCast]
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _))
            (Nat.dvd_gcd hd hpow)
        · simp [h']
  | coprime m n _ _ h hm hn =>
      have hg : Int.gcd a ((m * n : ℕ) : ℤ) =
          Int.gcd a (m : ℤ) * Int.gcd a (n : ℤ) := by
        simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
          Nat.gcd_comm] using h.gcd_mul a.natAbs
      rw [ZMod.intRamanujanSum_mul_of_coprime h, abs_mul, hg, Nat.cast_mul]
      exact mul_le_mul hm hn (abs_nonneg _) (by positivity)

/-- The gcd bound retains cancellation at every prime-power factor. -/
theorem abs_localRamanujan_intCast_le_gcd (q : ℕ) [NeZero q] (n : ℕ) (b : ℤ) :
    |localRamanujan q n (b : ZMod q)| ≤ (Int.gcd (b - n) q : ℝ) := by
  rw [localRamanujan_eq_intRamanujanSum]
  exact_mod_cast abs_int_ramanujanSum_le_gcd q (b - n)

private theorem abs_localRamanujan_le_gcd (q : ℕ) [NeZero q] (n : ℕ) (b : ZMod q) :
    |localRamanujan q n b| ≤ (Int.gcd ((b.val : ℤ) - n) q : ℝ) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    abs_localRamanujan_intCast_le_gcd q n (b.val : ℤ)

end Kontorovich.ApollonianLocalGlobal
