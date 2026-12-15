module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase
import Mathlib.Tactic.Linarith

/-! The Rayleigh extremum gives the weak eigenvalue equation on the
mean-zero completion. Testing against one periodized Fourier mode then
isolates the vertical distributional equation. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace

theorem selberg_minimizer_weak {N : ℕ} [NeZero N] {lam : ℝ}
    (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    (v : SobH N) :
    ⟪v, u⟫_ℂ = ((1 + lam : ℝ) : ℂ) * ⟪v.1 0, u.1 0⟫_ℂ := by
  let A : SobH N →L[ℂ] SobH N := 1 - ((1 + lam : ℝ) : ℂ) • gramM N
  have hh (x y : SobH N) : ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
    simp [A, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left]
    exact Or.inl (gramM_herm x y)
  have he (x : SobH N) : (⟪x, A x⟫_ℂ).re = ‖x‖ ^ 2 - (1 + lam) * (⟪x, gramM N x⟫_ℂ).re := by
    simp [A, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.mul_re, pow_two]
  have hn (x : SobH N) : 0 ≤ (⟪x, A x⟫_ℂ).re := by rw [he]; exact sub_nonneg.mpr (hray x)
  have hz : (⟪u, A u⟫_ℂ).re = 0 := by rw [he]; exact sub_eq_zero.mpr (le_antisymm hu (hray u))
  have h := sq_norm_inner_le_of_hermitian_nonneg A hh hn v u
  rw [hz, mul_zero] at h
  have hzero := norm_eq_zero.mp (show ‖⟪v, A u⟫_ℂ‖ = 0 by nlinarith [norm_nonneg ⟪v, A u⟫_ℂ])
  change ⟪v, u - ((1 + lam : ℝ) : ℂ) • gramM N u⟫_ℂ = 0 at hzero
  rw [← inner_gramM]
  simpa [inner_sub_right, inner_smul_right, sub_eq_zero] using hzero

theorem selberg_minimizer_test {N : ℕ} [NeZero N] {lam : ℝ}
    (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ⟪(embedTest N v hv) 1, u.1 1⟫_ℂ + ⟪(embedTest N v hv) 2, u.1 2⟫_ℂ =
      (lam : ℂ) * ⟪(embedTest N v hv) 0, u.1 0⟫_ℂ := by
  let w : SobH N := ⟨embedTest N v hv, (testSubmodule N).le_topologicalClosure ⟨v,hv,rfl⟩⟩
  have h := selberg_minimizer_weak hray hu w
  change ⟪embedTest N v hv, u.1⟫_ℂ = ((1 + lam : ℝ) : ℂ) * ⟪(embedTest N v hv) 0, u.1 0⟫_ℂ at h
  rw [PiLp.inner_apply, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, add_assoc] at h
  exact add_left_cancel h

end Kontorovich.ApollonianLocalGlobal
