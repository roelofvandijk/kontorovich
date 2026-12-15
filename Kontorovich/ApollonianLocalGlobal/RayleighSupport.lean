module

public import Kontorovich.ApollonianLocalGlobal.RayleighSpectral
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positivity of integrated compact tests under Fell approximation. This
supplies the weak containment step when the scalar spectral model furnishes
a separating test for a window outside its support. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
open MeasureTheory

theorem bk_rayleigh_fell_integral_nonneg {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (s : ℝ) (hweak : bkWeaklyContainsSpherical ρ s)
    (μ : Measure BKSpinGroup) (K : Set BKSpinGroup) (hK : IsCompact K)
    (ψ : BKSpinGroup → ℂ) (hψ : Integrable ψ μ) (hc : ∀ g ∉ K, ψ g = 0)
    (hi : Integrable (fun g => ψ g * bkSphericalCoefficient s g) μ)
    (hpos : ∀ v, 0 ≤ (∫ g, ψ g * ⟪ρ.operator g v, v⟫_ℂ ∂μ).re) :
    0 ≤ (∫ g, ψ g * bkSphericalCoefficient s g ∂μ).re := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  apply le_of_forall_pos_lt_add
  intro ε hε
  let I := ∫ g, ‖ψ g‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  let d := ε / (I+1)
  have hd : 0 < d := div_pos hε (by linarith)
  obtain ⟨m, v, hv⟩ := hweak K hK d hd
  let C (g : BKSpinGroup) := ∑ j, ⟪ρ.operator g (v j), v j⟫_ℂ
  have hj (j : Fin m) : Integrable (fun g => ψ g * ⟪ρ.operator g (v j), v j⟫_ℂ) μ := by
    have hcont : Continuous fun g => ⟪ρ.operator g (v j), v j⟫_ℂ :=
      (ρ.strong_continuous (v j)).inner continuous_const
    apply (hψ.norm.mul_const (‖v j‖ * ‖v j‖)).mono'
      (hψ.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    filter_upwards with g
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [norm_mul])
    have hinner : ‖⟪ρ.operator g (v j), v j⟫_ℂ‖ ≤ ‖v j‖ * ‖v j‖ := by
      simpa only [(ρ.operator g).norm_map] using norm_inner_le_norm (ρ.operator g (v j)) (v j)
    exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
  have hC : Integrable (fun g => ψ g * C g) μ := by
    simp only [C, Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun j _ => hj j
  have hCpos : 0 ≤ (∫ g, ψ g * C g ∂μ).re := by
    change 0 ≤ Complex.reCLM (∫ g, ψ g * C g ∂μ)
    simp_rw [C, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun j _ => hj j), map_sum]
    exact Finset.sum_nonneg fun j _ => hpos (v j)
  let A := ∫ g, ψ g * bkSphericalCoefficient s g ∂μ
  let B := ∫ g, ψ g * C g ∂μ
  have hsub : A - B = ∫ g, ψ g * (bkSphericalCoefficient s g - C g) ∂μ := by
    rw [← integral_sub hi hC]
    simp only [mul_sub]
  have hdiff : ‖A - B‖ ≤ I * d := by
    rw [hsub, ← integral_mul_const]
    apply norm_integral_le_of_norm_le (hψ.norm.mul_const d)
    filter_upwards with g
    rw [norm_mul]
    by_cases hg : g ∈ K
    · exact mul_le_mul_of_nonneg_left (hv g hg).le (norm_nonneg _)
    · simp [hc g hg]
  have hdI : I * d < ε := calc
    _ < (I+1) * d := mul_lt_mul_of_pos_right (by linarith) hd
    _ = ε := by
      dsimp [d]
      rw [mul_comm, div_mul_cancel₀ _ (by linarith)]
  have hre : -(A - B).re ≤ ‖A - B‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [Complex.sub_re] at hre
  change 0 < A.re + ε
  change 0 ≤ B.re at hCpos
  linarith

/-- Compact separating tests for missing spectral windows exclude those
windows under Fell containment. The conclusion is the support hypothesis
of `bk_rayleigh_of_spectral_core`. -/
theorem bk_rayleigh_spectral_support_of_separation {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (s : ℝ) (hweak : bkWeaklyContainsSpherical ρ s)
    (μ : Measure BKSpinGroup) (ν : Measure ℝ) (L : ℝ)
    (hsep : ∀ U : Set ℝ, IsOpen U → L ∈ U → ν U = 0 →
      ∃ (K : Set BKSpinGroup) (ψ : BKSpinGroup → ℂ),
        IsCompact K ∧ Integrable ψ μ ∧ (∀ g ∉ K, ψ g = 0) ∧
        Integrable (fun g => ψ g * bkSphericalCoefficient s g) μ ∧
        (∀ v, 0 ≤ (∫ g, ψ g * ⟪ρ.operator g v, v⟫_ℂ ∂μ).re) ∧
        (∫ g, ψ g * bkSphericalCoefficient s g ∂μ).re < 0) :
    ∀ U : Set ℝ, IsOpen U → L ∈ U → ν U ≠ 0 := by
  intro U hU hL hzero
  obtain ⟨K, ψ, hK, hψ, hc, hi, hpos, hneg⟩ := hsep U hU hL hzero
  exact (not_lt_of_ge (bk_rayleigh_fell_integral_nonneg ρ s hweak μ K hK ψ hψ hc hi hpos)) hneg

end Kontorovich.ApollonianLocalGlobal
