module

public import Kontorovich.ApollonianLocalGlobal.Dyadic

public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Complete shell bounds imply all four global estimates with unchanged η.
One choice of windows serves every cutoff, including partial last shells. -/
theorem analytic_estimate_of_shells (s : Seed)
    (F : Fin 4 → Family) (η D : ℝ) (hη : 0 < η) (hη' : η < 1) (hD : 0 < D)
    (bounds : ∀ j k r,
      let W := F j k r
      let A := shell (labelBends s j) k r
      let B := D * ((2 : ℝ)^k) ^ (1 - η)
      (∑ n ∈ A, max 0 (2 - major s W exactWeight n)) ≤ B ∧
      (∑ n ∈ A, |count s W exactWeight n - count s W (truncatedWeight W) n|) ≤ B ∧
      (∑ n ∈ A, |major s W exactWeight n - major s W (truncatedWeight W) n|) ≤ B ∧
      (∑ n ∈ A, minor s W n ^ 2) ≤ B) :
    ∃ (F : Fin 4 → Family) (C : ℝ), 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (j : Fin 4) (N : ℕ), 1 ≤ N →
        let W := selectWindow (F j)
        let A := candidates (labelBends s j) N
        let B := C * (N : ℝ) ^ (1 - η)
        (∑ n ∈ A, max 0 (2 - major s (W n) exactWeight n)) ≤ B ∧
        (∑ n ∈ A, |count s (W n) exactWeight n -
          count s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, |major s (W n) exactWeight n -
          major s (W n) (truncatedWeight (W n)) n|) ≤ B ∧
        (∑ n ∈ A, minor s (W n) n ^ 2) ≤ B := by
  have hβ : 0 < 1 - η := sub_pos.mpr hη'
  have h2 := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hβ
  refine ⟨F, 24 * D / ((2:ℝ)^(1-η) - 1) * (2:ℝ)^(1-η), hη, hη',
    mul_pos (div_pos (by positivity) (sub_pos.mpr h2)) (by positivity), ?_⟩
  intro j N hN
  have transfer := sum_from_shells (labelBends s j) (F j)
  exact ⟨transfer (fun W n => max 0 (2 - major s W exactWeight n))
      (fun _ _ => le_max_left _ _) _ _ hβ hD (fun k r => (bounds j k r).1) N hN,
    transfer (fun W n => |count s W exactWeight n - count s W (truncatedWeight W) n|)
      (fun _ _ => abs_nonneg _) _ _ hβ hD (fun k r => (bounds j k r).2.1) N hN,
    transfer (fun W n => |major s W exactWeight n - major s W (truncatedWeight W) n|)
      (fun _ _ => abs_nonneg _) _ _ hβ hD (fun k r => (bounds j k r).2.2.1) N hN,
    transfer (fun W n => minor s W n ^ 2) (fun _ _ => sq_nonneg _)
      _ _ hβ hD (fun k r => (bounds j k r).2.2.2) N hN⟩

end Kontorovich.ApollonianLocalGlobal
