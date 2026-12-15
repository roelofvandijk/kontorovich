module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_radial_window {Y N n f F K : ℝ} (hN : 0 < N)
    (hn₁ : N ≤ n) (hn₂ : n ≤ 2 * N) (hf : 0 < f)
    (hF : 1 ≤ F) (hK : 1 ≤ K)
    (hl : (1 + 1 / F) * Y ≤ n / f) (hr : n / f ≤ (2 - 1 / F) * Y) :
    ∃ l b : ℝ, Y ≤ l ∧ l + Y / (8 * F * K) ≤ b ∧ b ≤ 2 * Y ∧
      ∀ H ∈ Set.Ico l b, ∀ z : ℝ, |z - H * f| ≤ N / K → |z - n| < 2 * N / K := by
  have hn : 0 < n := hN.trans_le hn₁
  have hF₀ : 0 < F := zero_lt_one.trans_le hF
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hrec : 0 ≤ 1 / F := div_nonneg zero_le_one hF₀.le
  have hrec₁ : 1 / F ≤ 1 := (div_le_iff₀ hF₀).mpr (by simpa using hF)
  have hY : 0 < Y := by
    by_contra! hY
    have hz : (2 - 1 / F) * Y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hY
    exact (not_le_of_gt (div_pos hn hf)) (hr.trans hz)
  let d := 8 * F * K
  let w := Y / d
  have hdF : F ≤ d := by
    have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ 8 * F by positivity)
    dsimp [d]
    linarith
  have hdK : 4 * K ≤ d := by
    have h := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 8 * F by linarith) hK₀.le
    exact h
  have hd₀ : 0 < d := hF₀.trans_le hdF
  have hYl : Y ≤ n / f := by
    linarith only [hl, mul_nonneg hrec hY.le]
  have hwY : w ≤ Y / F := div_le_div_of_nonneg_left hY.le hF₀ hdF
  have hb : n / f + w ≤ 2 * Y := by
    rw [sub_mul, div_mul_eq_mul_div, one_mul] at hr
    linarith only [hr, hwY]
  have hYf : Y * f ≤ n := (le_div_iff₀ hf).mp hYl
  have hwf : w * f < N / K := by
    calc
      w * f = (Y * f) / d := div_mul_eq_mul_div _ _ _
      _ ≤ (2 * N) / d :=
        (div_le_div_iff_of_pos_right hd₀).mpr (hYf.trans hn₂)
      _ ≤ (2 * N) / (4 * K) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdK
      _ < N / K := by
        apply (div_lt_div_iff₀ (by positivity : 0 < (4 : ℝ) * K) hK₀).mpr
        nlinarith only [mul_pos hN hK₀]
  refine ⟨n / f, n / f + w, hYl, le_rfl, hb, ?_⟩
  intro H hH z hz
  have h₁ : n ≤ H * f := (div_le_iff₀ hf).mp hH.1
  have h₂ : H * f < n + w * f := by
    have h := mul_lt_mul_of_pos_right hH.2 hf
    rw [add_mul, div_mul_cancel₀ _ hf.ne'] at h
    exact h
  have hz' := abs_le.mp hz
  have hNK : 0 < N / K := div_pos hN hK₀
  rw [mul_div_assoc]
  exact abs_lt.mpr ⟨by linarith only [hz'.1, h₁, hNK],
    by linarith only [hz'.2, h₂, hwf]⟩

end Kontorovich.ApollonianLocalGlobal
