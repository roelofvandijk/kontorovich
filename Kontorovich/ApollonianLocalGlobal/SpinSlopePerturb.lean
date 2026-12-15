module

public import Kontorovich.ApollonianLocalGlobal.SpinPhaseCost
import Mathlib.LinearAlgebra.Matrix.Notation

public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_slope_perturb (v : Fin 4 → ℝ) (p : ℕ × ℕ)
    {a C X Y₁ Y₂ N : ℝ} (hC : 1 / 9 ≤ C) (hX : 100 ≤ X)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (ha : 1 ≤ a)
    (hclose : ∀ i, |v i - a * Y₁ * C * (![1, 0, 1, 0] : Fin 4 → ℝ) i| ≤
      Y₁ * C / 1000000)
    (hx : 2 * (p.1 : ℝ) / X ∈ Set.Icc (5 / 4) (7 / 4))
    (hy : (p.2 : ℝ) / X ∈ Set.Icc (5 / 4) (7 / 4))
    (hscale : C * (Y₁ * Y₂) * X^2 = (81 / 1000) * (2 * N)) :
    let x := 2 * (p.1 : ℝ) / X
    let y := (p.2 : ℝ) / X
    let T := Y₁ * Y₂
    T / 50 < Y₂ * v 0 ∧
      |Y₂ * linearValue (2 * (p.1 : ℝ)) (p.2 : ℝ) v -
        a * (C * T * ((x^2 + y^2) * X^2 - 1))| ≤ N / 10000 := by
  intro x y T
  have hC₀ : 0 < C := by linarith only [hC]
  have hX₀ : 0 < X := by linarith only [hX]
  have hN : 0 < N := by
    have hpos : 0 < C * (Y₁ * Y₂) * X^2 := by positivity
    linarith only [hpos, hscale]
  constructor
  · have hh := (abs_le.mp (hclose 0)).1
    simp at hh
    have ha' := mul_le_mul_of_nonneg_right ha (mul_nonneg hY₁.le hC₀.le)
    have hC' := mul_le_mul_of_nonneg_right hC hY₁.le
    have hv : Y₁ / 50 < v 0 := by nlinarith only [hh, ha', hC', hY₁]
    calc
      T / 50 = Y₂ * (Y₁ / 50) := by dsimp [T]; ring
      _ < Y₂ * v 0 := mul_lt_mul_of_pos_left hv hY₂
  · let u : ℝ := 2 * p.1
    let r : ℝ := p.2
    let w : Fin 4 → ℝ := fun i => a * Y₁ * C * (![1, 0, 1, 0] : Fin 4 → ℝ) i
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hux : u = x * X := (div_mul_cancel₀ _ hX₀.ne').symm
    have hry : r = y * X := (div_mul_cancel₀ _ hX₀.ne').symm
    have hu₂ : u ≤ 2 * X := by
      have hh : x ≤ 7 / 4 := hx.2
      rw [hux]
      linarith only [mul_le_mul_of_nonneg_right hh hX₀.le, hX₀]
    have hr₂ : r ≤ 2 * X := by
      have hh : y ≤ 7 / 4 := hy.2
      rw [hry]
      linarith only [mul_le_mul_of_nonneg_right hh hX₀.le, hX₀]
    have hpoly : 2 * u^2 + 4 * u * r + 2 * r^2 + 1 ≤ 33 * X^2 := by
      have h₁ : 0 ≤ 4 * X - (u + r) := by linarith only [hu₂, hr₂]
      have h₂ : 0 ≤ 4 * X + (u + r) := by positivity
      have h₃ : 1 ≤ X^2 := by nlinarith only [hX, sq_nonneg (X - 100)]
      nlinarith only [mul_nonneg h₁ h₂, h₃]
    have hmodel :
        Y₂ * linearValue u r w = a * (C * T * ((x^2 + y^2) * X^2 - 1)) := by
      simp [linearValue, w]
      rw [hux, hry]
      dsimp [T]
      ring
    change |Y₂ * linearValue u r v - _| ≤ _
    rw [← hmodel, ← mul_sub, abs_mul, abs_of_pos hY₂]
    calc
      _ ≤ Y₂ * ((2 * u^2 + 4 * u * r + 2 * r^2 + 1) * (Y₁ * C / 1000000)) :=
        mul_le_mul_of_nonneg_left (spin_linear_diff u r hu hr v w hclose) hY₂.le
      _ ≤ Y₂ * ((33 * X^2) * (Y₁ * C / 1000000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly (by positivity)) hY₂.le
      _ = (33 / 1000000) * (C * (Y₁ * Y₂) * X^2) := by ring
      _ ≤ N / 10000 := by rw [hscale]; linarith only [hN]

end Kontorovich.ApollonianLocalGlobal
