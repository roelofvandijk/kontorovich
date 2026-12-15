module

public import Kontorovich.ApollonianLocalGlobal.Ensemble
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Shortfall allows finitely many small scales and exceptional major arcs.
Keep both L¹ losses separate from the signed minor coefficient. -/
def loss (s : Seed) (W : Window) (n : ℕ) : ℝ :=
  max 0 (2 - major s W exactWeight n) +
  |count s W exactWeight n - count s W (truncatedWeight W) n| +
  |major s W exactWeight n - major s W (truncatedWeight W) n| +
  minor s W n ^ 2

theorem loss_nonneg (s : Seed) (W : Window) (n : ℕ) : 0 ≤ loss s W n :=
  add_nonneg (add_nonneg (add_nonneg (le_max_left _ _) (abs_nonneg _))
    (abs_nonneg _)) (sq_nonneg _)

theorem scalar_transfer (M R U : ℝ) :
    1 ≤ max 0 (2 - M) + |0 - R| + |M - U| + (R - U)^2 := by
  linarith [le_max_right (0 : ℝ) (2 - M), neg_le_abs (0 - R),
    le_abs_self (M - U), sq_nonneg (R - U + 1/2)]

private theorem count_le_loss (s : Seed) (N : ℕ) (W : ℕ → Window) :
    ((exceptions (bends s) N).card : ℝ) ≤
      ∑ n ∈ candidates (bends s) N, loss s (W n) n := by
  classical
  calc
    _ = ∑ _n ∈ exceptions (bends s) N, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ exceptions (bends s) N, loss s (W n) n := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (Finset.mem_filter.mp hn).2
      unfold loss minor
      rw [count_zero s (W n) n h]
      exact scalar_transfer _ _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => loss_nonneg s (W n) n)

end Kontorovich.ApollonianLocalGlobal
