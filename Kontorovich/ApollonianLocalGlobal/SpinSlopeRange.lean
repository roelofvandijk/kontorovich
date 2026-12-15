module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_slope_range {X T N C n x y : ℝ} (hX : 100 ≤ X) (hT : 0 < T)
    (hN : 0 < N) (hC : 0 < C) (hscale : C * T * X^2 = (81 / 1000) * (2 * N))
    (hn₁ : N ≤ n) (hn₂ : n ≤ 2 * N)
    (hx : x ∈ Set.Icc (5 / 4) (7 / 4)) (hy : y ∈ Set.Icc (5 / 4) (7 / 4)) :
    let d := C * T * ((x^2 + y^2) * X^2 - 1)
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < 2 ∧ 1 / 10000 ≤ b - a ∧
      ∀ t ∈ Set.Icc a b, ∀ f : ℝ, |f - t * d| ≤ N / 10000 →
        0 < f ∧ 1 + 1 / 10000 ≤ n / f ∧ n / f ≤ 2 - 1 / 10000 := by
  intro d
  have hCT : 0 < C * T := mul_pos hC hT
  have hXsq : 10000 ≤ X^2 := by
    nlinarith only [hX, sq_nonneg (X - 100)]
  have hCTbound : C * T ≤ N / 10000 := by
    have h := mul_le_mul_of_nonneg_left hXsq hCT.le
    (expose_names; nlinarith)
  have hsq (z : ℝ) (hz : z ∈ Set.Icc (5 / 4) (7 / 4)) :
      25 / 16 ≤ z^2 ∧ z^2 ≤ 49 / 16 := by
    have hlo := hz.1
    have hhi := hz.2
    have h₁ := mul_nonneg (show 0 ≤ z - 5 / 4 by linarith) (show 0 ≤ z + 5 / 4 by linarith)
    have h₂ := mul_nonneg (show 0 ≤ 7 / 4 - z by linarith) (show 0 ≤ 7 / 4 + z by linarith)
    constructor <;> nlinarith only [h₁, h₂]
  have hsum₁ : 25 / 8 ≤ x^2 + y^2 := by linarith only [(hsq x hx).1, (hsq y hy).1]
  have hsum₂ : x^2 + y^2 ≤ 49 / 8 := by linarith only [(hsq x hx).2, (hsq y hy).2]
  have hd : d = ((81 / 1000) * (2 * N)) * (x^2 + y^2) - C * T := by
    rw [← hscale]
    dsimp [d]
    ring
  have hd₁ : 505 / 1000 * N ≤ d := by
    have h := mul_le_mul_of_nonneg_left hsum₁ (show 0 ≤ (81 / 1000 : ℝ) * (2 * N) by positivity)
    linarith only [h, hd, hCTbound, hN]
  have hd₂ : d ≤ 995 / 1000 * N := by
    have h := mul_le_mul_of_nonneg_left hsum₂ (show 0 ≤ (81 / 1000 : ℝ) * (2 * N) by positivity)
    linarith only [h, hd, hCT, hN]
  have hd₀ : 0 < d := by linarith only [hd₁, hN]
  let p := n / (2 * d)
  let a := max (1001 / 1000) (p + 1 / 1000)
  let b := a + 1 / 1000
  have hp : p * d = n / 2 := by
    dsimp [p]
    rw [← div_div, div_mul_cancel₀ _ hd₀.ne']
  have hp₂ : p < 1998 / 1000 := by
    apply (div_lt_iff₀ (show 0 < 2 * d by positivity)).mpr
    linarith only [hd₁, hn₂, hN]
  have ha₁ : 1001 / 1000 ≤ a := le_max_left _ _
  have haₚ : p + 1 / 1000 ≤ a := le_max_right _ _
  have ha₂ : a < 1999 / 1000 := max_lt (by norm_num) (by linarith only [hp₂])
  refine ⟨a, b, by linarith only [ha₁], by dsimp [b]; linarith,
    by dsimp [b]; linarith only [ha₂], by dsimp [b]; linarith, ?_⟩
  intro t ht f hf
  have hta : a ≤ t := ht.1
  have htb : t ≤ a + 1 / 1000 := ht.2
  have htd₁ : n / 2 + d / 1000 ≤ t * d := by
    have h := mul_le_mul_of_nonneg_right (haₚ.trans hta) hd₀.le
    linarith only [h, hp]
  have htd₂ : t * d ≤ (999 / 1000) * n := by
    dsimp [a] at htb
    rcases le_total (1001 / 1000 : ℝ) (p + 1 / 1000) with he | he
    · rw [max_eq_right he] at htb
      have h := mul_le_mul_of_nonneg_right htb hd₀.le
      linarith only [h, hp, hn₁, hd₂, hN]
    · rw [max_eq_left he] at htb
      have h := mul_le_mul_of_nonneg_right htb hd₀.le
      linarith only [h, hn₁, hd₂, hN]
  have hf₁ : (5001 / 10000) * n ≤ f := by
    linarith only [(abs_le.mp hf).1, htd₁, hd₁, hn₂, hN]
  have hf₂ : f ≤ (9991 / 10000) * n := by
    linarith only [(abs_le.mp hf).2, htd₂, hn₁]
  have hf₀ : 0 < f := by linarith only [hf₁, hn₁, hN]
  refine ⟨hf₀, (le_div_iff₀ hf₀).mpr ?_, (div_le_iff₀ hf₀).mpr ?_⟩
  · linarith only [hf₂, hn₁, hN]
  · linarith only [hf₁, hn₁, hN]

end Kontorovich.ApollonianLocalGlobal
