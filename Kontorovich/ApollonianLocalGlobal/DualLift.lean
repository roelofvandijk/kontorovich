module

public import Kontorovich.ApollonianLocalGlobal.Conductor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! BK Lemma 5.9. Lift the zero-shift sum from the reduced denominator
and take the fourth root of its dual-cancellation bound. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem totient_mul_le_of_dvd {q c : ℕ} [NeZero c] (h : q ∣ c) :
    c.totient * q ≤ c * q.totient := by
  have hs := Nat.primeFactors_mono h (NeZero.ne c)
  have hprod : (∏ p ∈ c.primeFactors, (1 - (p : ℚ)⁻¹)) ≤
      ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_le_one₀ hs
    · intro p hp
      have hp1 : (1 : ℚ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    · intro p hp _
      exact sub_le_self _ (by positivity)
  have hrat : (c.totient : ℚ) * q ≤ (c : ℚ) * q.totient := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors]
    calc
      _ ≤ ((c : ℚ) * (∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹))) * q := by gcongr
      _ = _ := by ring
  exact_mod_cast hrat

private theorem norm_pairedAt_zero_le {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
    (f g : PhaseData q) (u : (ZMod q)ˣ) :
    ‖pairedAt h f g u 0‖ ≤ ((c : ℝ) / q) * ‖pairedAt (dvd_refl q) f g u 0‖ := by
  have he : (q.totient : ℂ) * pairedAt h f g u 0 =
      (c.totient : ℂ) * pairedAt (dvd_refl q) f g u 0 := by
    simpa [pairedAt] using unit_average_project h (fun x => f.sum (x*u) * star (g.sum (x*u)))
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_natCast] at hn
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hqt : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hr : (c.totient : ℝ) / q.totient ≤ (c : ℝ) / q :=
    (div_le_div_iff₀ hqt hq).mpr (by exact_mod_cast totient_mul_le_of_dvd h)
  calc
    ‖pairedAt h f g u 0‖ =
        ((c.totient : ℝ) / q.totient) * ‖pairedAt (dvd_refl q) f g u 0‖ := by
      rw [div_mul_eq_mul_div, eq_div_iff hqt.ne', mul_comm ‖pairedAt h f g u 0‖]
      exact hn
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)

private theorem dual_fourth_root {q : ℕ} [NeZero q] (N C G : ℝ)
    (hN : 0 ≤ N) (hC : 0 ≤ C) (hG : 0 ≤ G) (D : ℤ)
    (H : (q : ℝ)^8 * N^4 ≤ (C * (q : ℝ)^(1 / 2 : ℝ)) * (q : ℝ)^3 *
      (D.natAbs : ℝ) * G^4) :
    N ≤ C^(1 / 4 : ℝ) * G / (q : ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 4 : ℝ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : (0 : ℝ) ≤ D.natAbs := Nat.cast_nonneg _
  have fourth (x : ℝ) (hx : 0 ≤ x) (t : ℝ) :
      (x^t)^4 = x^(t*4) := by
    rw [Real.rpow_mul hx, Real.rpow_ofNat]
  have hqE : ((q : ℝ)^(9 / 8 : ℝ))^4 = (q : ℝ)^(9 / 2 : ℝ) := by
    rw [fourth _ hq.le]; norm_num
  have hqP : (q : ℝ)^8 =
      ((q : ℝ)^(1 / 2 : ℝ) * (q : ℝ)^3) * (q : ℝ)^(9 / 2 : ℝ) := by
    rw [← Real.rpow_ofNat (q : ℝ) 3, ← Real.rpow_add hq, ← Real.rpow_add hq,
      show (1 / 2 : ℝ) + 3 + 9 / 2 = 8 by norm_num, Real.rpow_ofNat]
  apply (pow_le_pow_iff_left₀ hN (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, div_pow, mul_pow, fourth C hC, fourth _ hd, hqE,
    show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one, Real.rpow_one, div_mul_eq_mul_div]
  rw [hqP] at H
  have hP : (0 : ℝ) < (q : ℝ)^(1 / 2 : ℝ) * (q : ℝ)^3 := by positivity
  have hQ : (0 : ℝ) < (q : ℝ)^(9 / 2 : ℝ) := by positivity
  apply (le_div_iff₀ hQ).2
  apply le_of_mul_le_mul_left _ hP
  calc
    _ = _ := by ring
    _ ≤ _ := H
    _ = _ := by ring

theorem norm_pairedAt_dual_le {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
    (f g : PhaseData q) (u : (ZMod q)ˣ) (a D : ℤ) (hD : D ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (H : (q : ℝ)^8 * ‖pairedAt (dvd_refl q) f g u 0‖^4 ≤
      (C * (q : ℝ)^(1 / 2 : ℝ)) * (q : ℝ)^3 * (D.natAbs : ℝ) *
      (Int.gcd (q : ℤ) (a^2) : ℝ)^4) :
    ‖pairedAt h f g u 0‖ ≤ C^(1 / 4 : ℝ) * ((c : ℝ) / q)^5 *
      (Int.gcd (q : ℤ) (a^2) : ℝ) / (c : ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 2 : ℝ) := by
  let r : ℝ := (c : ℝ) / q
  let G : ℝ := Int.gcd (q : ℤ) (a^2)
  let d : ℝ := D.natAbs
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : 1 ≤ r := (one_le_div hq).mpr (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) h))
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hd : 1 ≤ d := by
    change (1 : ℝ) ≤ (D.natAbs : ℝ)
    exact_mod_cast (Int.natAbs_pos.mpr hD : 1 ≤ D.natAbs)
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have h4 := dual_fourth_root _ C G (norm_nonneg _) hC hG D H
  have hD' : d^(1 / 4 : ℝ) ≤ d^(1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hcp : (c : ℝ)^(9 / 8 : ℝ) = r^(9 / 8 : ℝ) * (q : ℝ)^(9 / 8 : ℝ) := by
    have hcq : (c : ℝ) = r*q := by dsimp [r]; field_simp
    calc
      _ = (r * (q : ℝ))^(9 / 8 : ℝ) := congrArg (· ^ (9 / 8 : ℝ)) hcq
      _ = _ := Real.mul_rpow hr0.le hq.le
  have hR : r * r^(9 / 8 : ℝ) ≤ r^5 := by
    calc
      _ = r^(1 + 9 / 8 : ℝ) := by rw [Real.rpow_add hr0, Real.rpow_one]
      _ ≤ _ := by
        rw [← Real.rpow_ofNat r 5]
        exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  change ‖pairedAt h f g u 0‖ ≤ C^(1 / 4 : ℝ) * r^5 * G / (c : ℝ)^(9 / 8 : ℝ) * d^(1 / 2 : ℝ)
  calc
    _ ≤ r * ‖pairedAt (dvd_refl q) f g u 0‖ := norm_pairedAt_zero_le h f g u
    _ ≤ r * (C^(1 / 4 : ℝ) * G / (q : ℝ)^(9 / 8 : ℝ) * d^(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h4 hr0.le
    _ ≤ r * (C^(1 / 4 : ℝ) * G / (q : ℝ)^(9 / 8 : ℝ) * d^(1 / 2 : ℝ)) := by gcongr
    _ = C^(1 / 4 : ℝ) * (r * r^(9 / 8 : ℝ)) * G / (c : ℝ)^(9 / 8 : ℝ) * d^(1 / 2 : ℝ) := by
      rw [hcp]
      have hne : r^(9 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
      field_simp
    _ ≤ _ := by gcongr

end Kontorovich.ApollonianLocalGlobal
