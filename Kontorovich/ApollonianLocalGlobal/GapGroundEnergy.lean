module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The local ground-state transform for the positive upper half-space Laplacian. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators ContDiff

theorem bkH3_isOpen : IsOpen bkH3 := by
  exact isOpen_lt continuous_const continuous_snd

private theorem bkH3Partial_mul {f g : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin 3) :
    bkH3Partial j (fun w => f w * g w) z =
      bkH3Partial j f z * g z + f z * bkH3Partial j g z := by
  simp only [bkH3Partial, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem bkH3Partial_div_height {f : BKH3Coordinates → ℝ} {z : BKH3Coordinates}
    (hf : DifferentiableAt ℝ f z) (hz : z ∈ bkH3) (j : Fin 3) :
    bkH3Partial j (fun w => f w / w.2) z =
      bkH3Partial j f z / z.2 - (if j = 2 then f z / z.2^2 else 0) := by
  have hn : z.2 ≠ 0 := ne_of_gt hz
  have hi : HasFDerivAt (fun w : BKH3Coordinates => w.2⁻¹)
      (-(z.2 ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ) z :=
    (hasDerivAt_inv hn).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  simp only [div_eq_mul_inv]
  rw [bkH3Partial_mul hf hi.differentiableAt]
  unfold bkH3Partial
  rw [hi.fderiv]
  have hb : (bkH3Basis j).2 = if j = 2 then 1 else 0 := by
    fin_cases j <;> norm_num [bkH3Basis]
  simp only [smul_apply, smul_eq_mul]
  change _ + f z * (-(z.2 ^ 2)⁻¹ * (bkH3Basis j).2) = _
  rw [hb]
  split <;> ring

theorem bkH3_contDiffOn_partial {f : BKH3Coordinates → ℝ} (j : Fin 3)
    (hf : ContDiffOn ℝ ∞ f bkH3) : ContDiffOn ℝ ∞ (bkH3Partial j f) bkH3 := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen bkH3_isOpen).mp hf).2.clm_apply contDiffOn_const

/-- Euclidean coordinate flux of the ground-state correction, with the
hyperbolic volume density included. -/
def bkH3GroundFlux (φ u : BKH3Coordinates → ℝ) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  u z ^ 2 * φ z * bkH3Partial j φ z / z.2

/-- The ground-state transform before integrating away the divergence. -/
theorem bkH3_ground_energy_density {φ u : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3EnergyDensity (fun w => φ w * u w) z =
      φ z ^ 2 * bkH3EnergyDensity u z + u z ^ 2 * φ z * bkH3Laplace φ z / z.2^3 +
        ∑ j, bkH3Partial j (bkH3GroundFlux φ u j) z := by
  classical
  have hn : z.2 ≠ 0 := ne_of_gt hz
  have hφd := (hφ.differentiableOn (by simp) z hz).differentiableAt (bkH3_isOpen.mem_nhds hz)
  have hud := (hu.differentiableOn (by simp) z hz).differentiableAt (bkH3_isOpen.mem_nhds hz)
  have hpow (j : Fin 3) : bkH3Partial j (fun w => u w ^ 2) z =
      2 * u z * bkH3Partial j u z := by
    simp [bkH3Partial, fderiv_fun_pow 2 hud, smul_apply, smul_eq_mul, two_mul]
  have hcoord (j : Fin 3) : bkH3Partial j (bkH3GroundFlux φ u j) z =
      (bkH3Partial j (fun w => φ w * u w) z ^ 2 -
        φ z ^ 2 * bkH3Partial j u z ^ 2) / z.2 +
      u z ^ 2 * φ z * bkH3Partial j (bkH3Partial j φ) z / z.2 -
        (if j = 2 then u z ^ 2 * φ z * bkH3Partial 2 φ z / z.2^2 else 0) := by
    have hjd : DifferentiableAt ℝ (bkH3Partial j φ) z :=
      ((bkH3_contDiffOn_partial j hφ).differentiableOn (by simp) z hz).differentiableAt
        (bkH3_isOpen.mem_nhds hz)
    have hprod : DifferentiableAt ℝ (fun w => u w ^ 2 * φ w) z :=
      (hud.pow 2).mul hφd
    have hpowd : DifferentiableAt ℝ (fun w => u w ^ 2) z := hud.pow 2
    have hfluxd : DifferentiableAt ℝ (fun w => u w ^ 2 * φ w * bkH3Partial j φ w) z :=
      hprod.mul hjd
    unfold bkH3GroundFlux
    rw [bkH3Partial_div_height hfluxd hz,
      bkH3Partial_mul hprod hjd, bkH3Partial_mul hpowd hφd,
      bkH3Partial_mul hφd hud, hpow j]
    by_cases hj : j = 2
    · subst j
      simp only [ite_true]
      ring
    · simp only [hj, ite_false]
      ring
  simp only [bkH3EnergyDensity, bkH3Laplace, hcoord, div_eq_mul_inv,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

/-- Express the local excess over the ground eigenvalue as a nonnegative
weighted energy and a divergence, for the test function `f`. -/
theorem bkH3_ground_transform {φ f : BKH3Coordinates → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ bkH3) (hf : ContDiffOn ℝ ∞ f bkH3)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z) {e : ℝ}
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = e * φ z)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3EnergyDensity f z - e * (f z * f z / z.2^3) =
      φ z ^ 2 * bkH3EnergyDensity (fun w => f w / φ w) z +
        ∑ j, bkH3Partial j (bkH3GroundFlux φ (fun w => f w / φ w) j) z := by
  let u := fun w => f w / φ w
  have hu : ContDiffOn ℝ ∞ u bkH3 :=
    hf.div hφ fun w hw => ne_of_gt (hφPos w hw)
  have heq : (fun w => φ w * u w) =ᶠ[nhds z] f := by
    filter_upwards [bkH3_isOpen.mem_nhds hz] with w hw
    change φ w * (f w / φ w) = f w
    exact mul_div_cancel₀ _ (ne_of_gt (hφPos w hw))
  have hE : bkH3EnergyDensity (fun w => φ w * u w) z = bkH3EnergyDensity f z := by
    unfold bkH3EnergyDensity bkH3Partial
    rw [heq.fderiv_eq]
  have h := bkH3_ground_energy_density hφ hu hz
  rw [hE, hφEigen z hz] at h
  change _ = _ + ∑ j, bkH3Partial j (bkH3GroundFlux φ u j) z
  rw [h]
  dsimp only [u]
  field_simp [ne_of_gt (hφPos z hz), ne_of_gt (show 0 < z.2 from hz)]
  ring

end Kontorovich.ApollonianLocalGlobal
