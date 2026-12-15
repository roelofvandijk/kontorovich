module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial lower bound for the complementary-series intertwiner eigenvalues. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators

private theorem bisectorEigenStep {x a s : ℝ} (hx : 1 < x) (ha : 0 ≤ a)
    (has : 2 * a ≤ s) :
    (x - 1) ^ s ≤ (x / (x + 2 * a)) * x ^ s := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hxa : 0 < x + 2 * a := by linarith
  have hs : 0 ≤ s := by linarith
  have hlower : Real.log ((x - 1) / x) ≤ -1 / x := by
    calc
      _ ≤ (x - 1) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
      _ = _ := by field_simp; ring
  have hupper : Real.log ((x + 2 * a) / x) ≤ (2 * a) / x := by
    calc
      _ ≤ (x + 2 * a) / x - 1 := Real.log_le_sub_one_of_pos (div_pos hxa hx0)
      _ = _ := by field_simp; ring
  have hscaled : s * Real.log ((x - 1) / x) ≤ -(s / x) := by
    calc
      _ ≤ s * (-1 / x) := mul_le_mul_of_nonneg_left hlower hs
      _ = _ := by ring
  have hdiv := div_le_div_of_nonneg_right has hx0.le
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx1 s)
    (mul_pos (div_pos hx0 hxa) (Real.rpow_pos_of_pos hx0 s))).mp
  rw [Real.log_rpow hx1, Real.log_mul (div_pos hx0 hxa).ne'
    (Real.rpow_pos_of_pos hx0 s).ne', Real.log_rpow hx0,
    Real.log_div hx0.ne' hxa.ne']
  rw [Real.log_div hx1.ne' hx0.ne'] at hscaled
  rw [Real.log_div hxa.ne' hx0.ne'] at hupper
  linarith

theorem bisectorEigenBound {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ∃ p C : ℝ, 0 < p ∧ p < 1 ∧ 0 < C ∧ ∀ l : ℕ,
      ((l : ℝ) + 1) ^ (-2 * p) ≤ C *
        ∏ j ∈ Finset.Icc 1 l, (((j : ℝ) - (s - 1)) / ((j : ℝ) + (s - 1))) := by
  let a := s - 1
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have has : 2 * a ≤ s := by dsimp [a]; linarith
  let f (j : ℕ) := ((j : ℝ) - a) / ((j : ℝ) + a)
  let P (l : ℕ) := ∏ j ∈ Finset.Icc 1 l, f j
  have hf (j : ℕ) (hj : 1 ≤ j) : 0 < f j := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact div_pos (by linarith) (by linarith)
  have hP (l : ℕ) : 0 < P l :=
    Finset.prod_pos fun j hj => hf j (Finset.mem_Icc.mp hj).1
  let c := f 1 * (1 - a) ^ s
  have hc : 0 < c := mul_pos (hf 1 le_rfl) (Real.rpow_pos_of_pos (sub_pos.mpr ha1) s)
  have hmain (n : ℕ) : c ≤ P (n + 1) * (((n + 1 : ℕ) : ℝ) - a) ^ s := by
    induction n with
    | zero =>
      change c ≤ P 1 * (((1 : ℕ) : ℝ) - a) ^ s
      have hp1 : P 1 = f 1 := by simp [P]
      rw [hp1, Nat.cast_one]
    | succ n ih =>
      have hsplit : P ((n + 1) + 1) = P (n + 1) * f ((n + 1) + 1) :=
        Finset.prod_Icc_succ_top (Nat.le_add_left 1 (n + 1)) f
      let x : ℝ := ((n + 1 + 1 : ℕ) : ℝ) - a
      have hx : 1 < x := by
        dsimp [x]
        push_cast
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith
      have hleft : x - 1 = (((n + 1 : ℕ) : ℝ) - a) := by
        dsimp [x]
        push_cast
        ring
      have hright : x / (x + 2 * a) = f (n + 1 + 1) := by
        dsimp [x, f]
        congr 1
        ring
      have hstep := bisectorEigenStep hx ha has
      rw [hleft, hright] at hstep
      change c ≤ P (n + 1 + 1) * x ^ s
      rw [hsplit, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left hstep (hP _).le)
  let C := 1 + c⁻¹
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  refine ⟨s / 2, C, by linarith, by linarith, by dsimp [C]; positivity, ?_⟩
  intro l
  change ((l : ℝ) + 1) ^ (-2 * (s / 2)) ≤ C * P l
  rw [show -2 * (s / 2) = -s by ring]
  cases l with
  | zero =>
    have hP_zero : P 0 = 1 := by
      simp [P]
    rw [hP_zero, mul_one]
    norm_num
    dsimp [C]
    linarith
  | succ n =>
    have hl : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
    have hu : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    have hv : 0 < ((n + 1 : ℕ) : ℝ) - a := by linarith
    have hpow : (((n + 1 : ℕ) : ℝ) - a) ^ s ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ s :=
      Real.rpow_le_rpow hv.le (by linarith) (by linarith)
    have hprod := (hmain n).trans (mul_le_mul_of_nonneg_left hpow (hP _).le)
    have hunit : 1 ≤ (c⁻¹ * P (n + 1)) * ((((n + 1 : ℕ) : ℝ) + 1) ^ s) := by
      calc
        1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
        _ ≤ c⁻¹ * (P (n + 1) * ((((n + 1 : ℕ) : ℝ) + 1) ^ s)) :=
          mul_le_mul_of_nonneg_left hprod hc_inv.le
        _ = _ := (mul_assoc _ _ _).symm
    have hC : c⁻¹ ≤ C := by dsimp [C]; linarith
    change ((((n + 1 : ℕ) : ℝ) + 1) ^ (-s)) ≤ C * P (n + 1)
    rw [Real.rpow_neg hu.le]
    apply (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hu s)).2
    exact hunit.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (hP _).le) (Real.rpow_nonneg hu.le s))

end Kontorovich.ApollonianLocalGlobal
