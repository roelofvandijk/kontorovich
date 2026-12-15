module

public import Kontorovich.ApollonianLocalGlobal.MinorDual
import Mathlib.Data.Nat.Factorization.Basic

/-! BK §9, the unequal-dual modulus sum for a fixed equal-bend pair.
The divisor sum keeps the full multiplicity in the outer modulus. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped BigOperators

private theorem large_gcd_sum_le (A B : ℕ) (hA : A ≠ 0) (s : Finset ℕ)
    (hs : s ⊆ Ioc 0 B) :
    (∑ c ∈ s, Nat.gcd c A) ≤ B * A.divisors.card := by
  calc
    _ ≤ ∑ c ∈ s, ∑ d ∈ A.divisors, if d ∣ c then d else 0 := by
      refine sum_le_sum fun c hc => ?_
      let g := Nat.gcd c A
      have hg : g ∈ A.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hA⟩
      have hgc : g ∣ c := Nat.gcd_dvd_left _ _
      calc
        Nat.gcd c A = (if g ∣ c then g else 0) := (ite_eq_left hgc).symm
        _ ≤ _ := single_le_sum (f := fun d => if d ∣ c then d else 0) (fun _ _ => Nat.zero_le _) hg
    _ = ∑ d ∈ A.divisors, ∑ c ∈ s, if d ∣ c then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ A.divisors, B := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : (s.filter (d ∣ ·)).card ≤ B / d := by
        rw [← Nat.Ioc_filter_dvd_card_eq_div]
        exact card_le_card (filter_subset_filter _ hs)
      exact (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self B d)
    _ = B * A.divisors.card := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- The integral dual value of the scaled quadratic form at a frequency pair. -/
def largeDualValue (u : ℕ) (A B C n m : ℤ) : ℤ :=
  C*n^2 - 2*(B*minorFirstScale u)*n*m + (A*minorFirstScale u^2)*m^2

private theorem cast_largeDualValue {q : ℕ} (u : ℕ) (A B C n m : ℤ) :
    ((largeDualValue u A B C n m : ℤ) : ZMod q) =
      (PhaseData.ofMinor u A B C (n,m)).dual := by
  simp [largeDualValue, PhaseData.ofMinor, PhaseData.dual]

theorem large_dual_modulus_sum :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q u : ℕ) (hQ : 0 < Q) (_hu : 0 < u)
      (s : Finset ℕ) (hs : s ⊆ Ico Q (2*Q))
      (A B C A' B' C' a n m n' m' : ℤ) (_ha : a ≠ 0)
      (_hf : Int.gcd (Int.gcd A B : ℤ) C = 1)
      (_hg : Int.gcd (Int.gcd A' B' : ℤ) C' = 1)
      (_hdet : A*C-B^2 = a^2) (_hdet' : A'*C'-B'^2 = a^2)
      (U : ∀ c : ℕ, (ZMod (minorDenominator c u))ˣ),
      let D := largeDualValue u A' B' C' n' m' - largeDualValue u A B C n m
      ∀ _hD : D ≠ 0,
      (∑ c ∈ s.attach,
        letI : NeZero c.val := ⟨(hQ.trans_le (mem_Ico.mp (hs c.property)).1).ne'⟩
        letI := minorDenominator_neZero c.val u
        let hq : minorDenominator c.val u ∣ c.val :=
          Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u^2) c.val)
        ‖pairedAt hq (PhaseData.ofMinor u A B C (n,m))
          (PhaseData.ofMinor u A' B' C' (n',m')) (U c.val) 0‖) ≤
        K * (u : ℝ)^10 * (2*(Q : ℝ)) * ((a^2).natAbs.divisors.card : ℝ) /
          (Q : ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 2 : ℝ) := by
  obtain ⟨K,hK,H⟩ := minor_equal_bend_bound
  refine ⟨K,hK,?_⟩
  intro Q u hQ hu s hs A B C A' B' C' a n m n' m' ha hf hg hdet hdet' U D hD
  let L : ℝ := K * (u : ℝ)^10 / (Q : ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 2 : ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have ha2 : (a^2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero _ ha)
  have hs' : s ⊆ Ioc 0 (2*Q) := fun c hc =>
    mem_Ioc.mpr ⟨hQ.trans_le (mem_Ico.mp (hs hc)).1, (mem_Ico.mp (hs hc)).2.le⟩
  have hsum : (∑ c ∈ s, (Nat.gcd c (a^2).natAbs : ℝ)) ≤
      (2*(Q : ℝ)) * ((a^2).natAbs.divisors.card : ℝ) := by
    exact_mod_cast large_gcd_sum_le (a^2).natAbs (2*Q) ha2 s hs'
  calc
    _ ≤ ∑ c ∈ s.attach, L * (Nat.gcd c.val (a^2).natAbs : ℝ) := by
      refine sum_le_sum fun c hc => ?_
      have : NeZero c.val := ⟨(mem_Ioc.mp (hs' c.property)).1.ne'⟩
      let q := minorDenominator c.val u
      have : NeZero q := minorDenominator_neZero c.val u
      have hq : q ∣ c.val := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u^2) c.val)
      have hd : (PhaseData.ofMinor u A' B' C' (n',m')).dual -
          (PhaseData.ofMinor u A B C (n,m)).dual = (D : ZMod q) := by
        dsimp only [D]
        rw [Int.cast_sub, cast_largeDualValue, cast_largeDualValue]
      have hbound := H hq u A B C A' B' C' (n,m) (n',m') (U c.val) a D hf hg hdet hdet' hd hD
      have hcancel : (u^2).gcd c.val * q = c.val := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
      have hratio : (c.val : ℝ) / q = ((u^2).gcd c.val : ℝ) :=
        (div_eq_iff hq0.ne').2 (by exact_mod_cast hcancel.symm)
      have hgcd : ((u^2).gcd c.val : ℝ) ≤ (u : ℝ)^2 := by
        exact_mod_cast Nat.le_of_dvd (pow_pos hu 2) (Nat.gcd_dvd_left (u^2) c.val)
      have hgc : (Int.gcd (q : ℤ) (a^2) : ℝ) ≤ (Nat.gcd c.val (a^2).natAbs : ℝ) := by
        rw [Int.gcd_def, Int.natAbs_natCast]
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos c.val))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left q _).trans hq) (Nat.gcd_dvd_right q _))
      have hcQ : (Q : ℝ)^(9 / 8 : ℝ) ≤ (c.val : ℝ)^(9 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (mem_Ico.mp (hs c.property)).1)
          (by norm_num)
      refine hbound.trans ?_
      rw [hratio]
      calc
        _ ≤ K * ((u:ℝ)^2)^5 * (Nat.gcd c.val (a^2).natAbs : ℝ) /
            (Q:ℝ)^(9 / 8 : ℝ) * (D.natAbs : ℝ)^(1 / 2 : ℝ) := by gcongr
        _ = _ := by dsimp [L]; ring
    _ = L * ∑ c ∈ s, (Nat.gcd c (a^2).natAbs : ℝ) := by
      rw [← mul_sum, sum_attach s (fun c : ℕ => (Nat.gcd c (a^2).natAbs : ℝ))]
    _ ≤ L * ((2*(Q : ℝ)) * ((a^2).natAbs.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by dsimp [L]; ring

theorem large_dual_value_le (u : ℕ) (A B C n m : ℤ) (F R : ℝ)
    (hA : |(A : ℝ)| ≤ F) (hB : |(B : ℝ)| ≤ F) (hC : |(C : ℝ)| ≤ F)
    (hn : |(n : ℝ)| ≤ R) (hm : |(m : ℝ)| ≤ R) :
    |(largeDualValue u A B C n m : ℝ)| ≤ 9 * F * R^2 := by
  let d : ℝ := minorFirstScale u
  have hd : |d| ≤ 2 := by
    unfold d minorFirstScale
    split <;> norm_num
  have hF := (abs_nonneg (A : ℝ)).trans hA
  have hR := (abs_nonneg (n : ℝ)).trans hn
  let x := (C : ℝ)*(n : ℝ)^2
  let y := 2*((B : ℝ)*d)*(n : ℝ)*(m : ℝ)
  let z := ((A : ℝ)*d^2)*(m : ℝ)^2
  have hx : |x| ≤ F*R^2 := by
    dsimp [x]
    rw [abs_mul, abs_pow]
    gcongr
  have hy : |y| ≤ 2*(F*2)*R*R := by
    dsimp [y]
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    gcongr
  have hz : |z| ≤ F*2^2*R^2 := by
    dsimp [z]
    simp only [abs_mul, abs_pow]
    gcongr
  have he : (largeDualValue u A B C n m : ℝ) = x + -y + z := by
    dsimp [largeDualValue, x, y, z, d]
    push_cast
    rw [sub_eq_add_neg]
  rw [he]
  calc
    _ ≤ |x + -y| + |z| := abs_add_le _ _
    _ ≤ (|x| + |-y|) + |z| := (by exact (by
  exact add_le_add_left (abs_add_le x (-y)) |z|))
    _ ≤ (F*R^2 + 2*(F*2)*R*R) + F*2^2*R^2 := by rw [abs_neg]; gcongr
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
