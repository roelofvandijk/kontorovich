module

public import Kontorovich.ApollonianLocalGlobal.LargeDual
import Mathlib.Data.Nat.Factorization.Basic

/-! BK §9, the modulus sum for the equal-bend terms. Keeping the numerator
count as a totient allows the divisor sum to cost u². -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped BigOperators

private theorem large_equal_bend_pointwise {q c : ℕ} [NeZero q] [NeZero c] (h : q ∣ c)
    (u : ℕ) (A B C A' B' C' a : ℤ) (v v' : ZMod q × ZMod q) (U : (ZMod q)ˣ)
    (hf : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hg : Int.gcd (Int.gcd A' B' : ℤ) C' = 1)
    (hdet : A*C-B^2 = a^2) (hdet' : A'*C'-B'^2 = a^2) :
    ‖pairedAt h (PhaseData.ofMinor u A B C v)
      (PhaseData.ofMinor u A' B' C' v') U 0‖ ≤
      16 * (c.totient : ℝ) * (Int.gcd (q : ℤ) (a^2) : ℝ) / (q : ℝ)^2 := by
  let G : ℝ := Int.gcd (q : ℤ) (a^2)
  have ha (w w' : ZMod q × ZMod q) :
      ‖pairedAt h (minorOriginal A B C w) (minorOriginal A' B' C' w') U 0‖ ≤
        (c.totient : ℝ) * (4 * G / (q : ℝ)^2) := by
    refine (norm_sum_le _ _).trans ?_
    have he (f : PhaseData q) (hd : f.det = a^2) :
        f.amplitude = Real.sqrt G / (q : ℝ) := by rw [PhaseData.amplitude, hd]
    have h₁ := he (minorOriginal A B C w) hdet
    have h₂ := he (minorOriginal A' B' C' w') hdet'
    calc
      _ ≤ ∑ _r : (ZMod c)ˣ, 4 * G / (q : ℝ)^2 := by
        refine sum_le_sum fun r _ => ?_
        simp only [Int.cast_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, norm_mul, norm_star]
        have e₁ := (minorOriginal A B C w).norm_sum_le_twice_amplitude (ZMod.unitsMap h r * U) hf
        have e₂ := (minorOriginal A' B' C' w').norm_sum_le_twice_amplitude (ZMod.unitsMap h r * U) hg
        rw [h₁] at e₁
        rw [h₂] at e₂
        calc
          _ ≤ (2 * (Real.sqrt G / q)) * (2 * (Real.sqrt G / q)) :=
            mul_le_mul e₁ e₂ (norm_nonneg _) (by positivity)
          _ = _ := by
            rw [← sq, mul_pow, div_pow, Real.sq_sqrt (by dsimp [G]; positivity)]
            ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card_units_eq_totient]
  refine (minor_paired_bound h u A B C A' B' C' v v' U 0
    ((c.totient : ℝ) * (4 * G / (q : ℝ)^2)) (by dsimp [G]; positivity)
    (fun w _ w' _ => ha w w')).trans_eq ?_
  dsimp [G]
  ring

private theorem large_weighted_gcd_sum_le (v A B : ℕ) (hv : v ≠ 0) (hA : A ≠ 0) (s : Finset ℕ)
    (hs : s ⊆ Ioc 0 B) :
    (∑ c ∈ s, (v.gcd c) * (v.gcd c).totient * Nat.gcd (c / v.gcd c) A) ≤
      B * v * A.divisors.card := by
  have hcount (g d : ℕ) :
      (∑ c ∈ s, if g*d ∣ c then g*d*g.totient else 0) ≤ B*g.totient := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
    have hc : (s.filter (g*d ∣ ·)).card ≤ B / (g*d) := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      exact card_le_card (filter_subset_filter _ hs)
    calc
      _ = (s.filter (g*d ∣ ·)).card * (g*d) * g.totient := by ring
      _ ≤ (B / (g*d) * (g*d)) * g.totient := by gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  calc
    _ ≤ ∑ c ∈ s, ∑ g ∈ v.divisors, ∑ d ∈ A.divisors,
        if g*d ∣ c then g*d*g.totient else 0 := by
      refine sum_le_sum fun c hc => ?_
      let g := v.gcd c
      let d := Nat.gcd (c/g) A
      have hg : g ∈ v.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hv⟩
      have hd : d ∈ A.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hA⟩
      have hdvd : g*d ∣ c := by
        have he : g*(c/g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        rw [← he]
        exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
      calc
        _ = (if g*d ∣ c then g*d*g.totient else 0) := by rw [ite_eq_left hdvd]; dsimp [g,d]; ring
        _ ≤ ∑ e ∈ A.divisors, if g*e ∣ c then g*e*g.totient else 0 :=
          single_le_sum (f := fun e => if g*e ∣ c then g*e*g.totient else 0) (fun _ _ => Nat.zero_le _) hd
        _ ≤ _ := single_le_sum (f := fun x => ∑ e ∈ A.divisors,
          if x*e ∣ c then x*e*x.totient else 0) (fun _ _ => Nat.zero_le _) hg
    _ = ∑ g ∈ v.divisors, ∑ d ∈ A.divisors, ∑ c ∈ s,
        if g*d ∣ c then g*d*g.totient else 0 := by
      rw [sum_comm (s := s)]
      refine sum_congr rfl fun g _ => sum_comm
    _ ≤ ∑ g ∈ v.divisors, ∑ _d ∈ A.divisors, B*g.totient :=
      sum_le_sum fun g _ => sum_le_sum fun d _ => hcount g d
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      calc
        _ = (B * A.divisors.card) * ∑ g ∈ v.divisors, g.totient := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [Nat.sum_totient]; ring

theorem large_equal_bend_modulus_sum (Q u : ℕ) (hQ : 0 < Q) (hu : 0 < u)
    (s : Finset ℕ) (hs : s ⊆ Ico Q (2*Q))
    (A B C A' B' C' a n m n' m' : ℤ) (ha : a ≠ 0)
    (hf : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hg : Int.gcd (Int.gcd A' B' : ℤ) C' = 1)
    (hdet : A*C-B^2 = a^2) (hdet' : A'*C'-B'^2 = a^2)
    (U : ∀ c : ℕ, (ZMod (minorDenominator c u))ˣ) :
    (∑ c ∈ s.attach,
      letI : NeZero c.val := ⟨(hQ.trans_le (mem_Ico.mp (hs c.property)).1).ne'⟩
      letI := minorDenominator_neZero c.val u
      let hq : minorDenominator c.val u ∣ c.val :=
        Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u^2) c.val)
      ‖pairedAt hq (PhaseData.ofMinor u A B C (n,m))
        (PhaseData.ofMinor u A' B' C' (n',m')) (U c.val) 0‖) ≤
      32 * (u : ℝ)^2 * ((a^2).natAbs.divisors.card : ℝ) := by
  let V := u^2
  let W := (a^2).natAbs
  let F (c : ℕ) := (V.gcd c) * (V.gcd c).totient * Nat.gcd (c / V.gcd c) W
  have hs' : s ⊆ Ioc 0 (2*Q) := fun c hc =>
    mem_Ioc.mpr ⟨hQ.trans_le (mem_Ico.mp (hs hc)).1, (mem_Ico.mp (hs hc)).2.le⟩
  have hW : W ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero _ ha)
  have hV : V ≠ 0 := pow_ne_zero _ hu.ne'
  have hsum : (∑ c ∈ s, (F c : ℝ)) ≤ (2*(Q : ℝ)) * (u : ℝ)^2 * (W.divisors.card : ℝ) := by
    exact_mod_cast large_weighted_gcd_sum_le V W (2*Q) hV hW s hs'
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  calc
    _ ≤ ∑ c ∈ s.attach, (16 / (Q : ℝ)) * (F c.val : ℝ) := by
      refine sum_le_sum fun c _ => ?_
      let g := V.gcd c.val
      let q := minorDenominator c.val u
      let G := Nat.gcd q W
      have hc : 0 < c.val := (mem_Ioc.mp (hs' c.property)).1
      have : NeZero c.val := ⟨hc.ne'⟩
      have : NeZero q := minorDenominator_neZero c.val u
      have hq : q ∣ c.val := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right V c.val)
      have hdvd : g ∣ c.val := Nat.gcd_dvd_right _ _
      have hcancel : g*q = c.val := Nat.mul_div_cancel' hdvd
      have hcancel' : (g : ℝ) * (q : ℝ) = (c.val : ℝ) := by exact_mod_cast hcancel
      have hg0 : (0 : ℝ) < g := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right _ hc)
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
      have hphi : (c.val.totient : ℝ) ≤ (c.val : ℝ) * (g.totient : ℝ) / (g : ℝ) :=
        (le_div_iff₀ hg0).mpr (by exact_mod_cast totient_mul_le_of_dvd hdvd)
      have hcQ : (Q : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast (mem_Ico.mp (hs c.property)).1
      have hb := large_equal_bend_pointwise hq u A B C A' B' C' a (n,m) (n',m')
        (U c.val) hf hg hdet hdet'
      rw [Int.gcd_def, Int.natAbs_natCast] at hb
      refine hb.trans ?_
      change 16 * (c.val.totient : ℝ) * (G : ℝ) / (q : ℝ)^2 ≤
        (16 / (Q : ℝ)) * (F c.val : ℝ)
      have hF : (F c.val : ℝ) = (g : ℝ) * (g.totient : ℝ) * (G : ℝ) := by
        dsimp only [F]
        push_cast
        rfl
      calc
        _ ≤ 16 * ((c.val : ℝ) * (g.totient : ℝ) / (g : ℝ)) * (G : ℝ) / (q : ℝ)^2 := by gcongr
        _ = (16 / (c.val : ℝ)) * (F c.val : ℝ) := by
          rw [hF, ← hcancel']
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hQ' hcQ) (Nat.cast_nonneg _)
    _ = (16 / (Q : ℝ)) * (∑ c ∈ s, (F c : ℝ)) := by
      rw [← mul_sum, sum_attach s (fun c : ℕ => (F c : ℝ))]
    _ ≤ (16 / (Q : ℝ)) * ((2*(Q : ℝ)) * (u : ℝ)^2 * (W.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by field_simp; ring

end Kontorovich.ApollonianLocalGlobal
