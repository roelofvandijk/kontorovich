module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Kontorovich.ApollonianLocalGlobal

open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A real-part bound on all unit pairs in a complex subspace also bounds the modulus. -/
public theorem bk_matrixCoefficient_norm_le_of_re_le
    (W : Submodule ℂ V) (T : V ≃ₗᵢ[ℂ] V) (D : ℝ)
    (hmax : ∀ x ∈ W, ∀ y ∈ W, ‖x‖ = 1 → ‖y‖ = 1 → (⟪T x, y⟫_ℂ).re ≤ D)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hxn : ‖x‖ = 1) (hyn : ‖y‖ = 1) :
    ‖⟪T x, y⟫_ℂ‖ ≤ D := by
  obtain ⟨c, hc, hphase⟩ := Complex.exists_norm_eq_mul_self ⟪T x, y⟫_ℂ
  have h := hmax x hx (c • y) (W.smul_mem c hy) hxn (by rw [norm_smul, hc, hyn, one_mul])
  rw [inner_smul_right, ← hphase, Complex.ofReal_re] at h
  exact h

private theorem eq_smul_of_real_inner_attains_bound
    (W : Submodule ℂ V) {p u : V} (hp : p ∈ W) (hu : ‖u‖ = 1)
    {D : ℝ} (hD : 0 < D) (hatt : (⟪p, u⟫_ℂ).re = D)
    (hb : ∀ x ∈ W, (⟪p, x⟫_ℂ).re ≤ D * ‖x‖) :
    p = (D : ℂ) • u := by
  have hp_sq : ‖p‖ ^ 2 ≤ D * ‖p‖ := by
    have h := hb p hp
    change RCLike.re ⟪p, p⟫_ℂ ≤ D * ‖p‖ at h
    rwa [← norm_sq_eq_re_inner (𝕜 := ℂ)] at h
  have hpn : ‖p‖ ≤ D := by nlinarith
  have hpn_sq : ‖p‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg p) hpn 2
  have hsq : ‖p - (D : ℂ) • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hD.le, hu, mul_one]
    change ‖p‖ ^ 2 - 2 * ((D : ℂ) * ⟪p, u⟫_ℂ).re + D ^ 2 ≤ 0
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hatt]
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - (D : ℂ) • u)]))

/-- At a positive real maximum, each coefficient with one argument fixed agrees with the
corresponding real inner product scaled by the maximum. -/
public theorem bk_matrixCoefficient_real_maximality
    (W : Submodule ℂ V) [CompleteSpace W] (T : V ≃ₗᵢ[ℂ] V) (D : ℝ) (hD : 0 < D)
    {v w : V} (hv : v ∈ W) (hw : w ∈ W) (hvn : ‖v‖ = 1) (hwn : ‖w‖ = 1)
    (hatt : (⟪T v, w⟫_ℂ).re = D)
    (hmax : ∀ x ∈ W, ∀ y ∈ W, ‖x‖ = 1 → ‖y‖ = 1 → (⟪T x, y⟫_ℂ).re ≤ D) :
    (∀ x ∈ W, ∀ y ∈ W, (⟪T x, y⟫_ℂ).re ≤ D * ‖x‖ * ‖y‖) ∧
      (∀ x ∈ W, (⟪T x, w⟫_ℂ).re = D * (⟪x, v⟫_ℂ).re) ∧
      (∀ y ∈ W, (⟪T v, y⟫_ℂ).re = D * (⟪w, y⟫_ℂ).re) := by
  have hbound : ∀ x ∈ W, ∀ y ∈ W, (⟪T x, y⟫_ℂ).re ≤ D * ‖x‖ * ‖y‖ := by
    intro x hx y hy
    by_cases hx0 : x = 0
    · simp [hx0]
    by_cases hy0 : y = 0
    · simp [hy0]
    let x' : V := ((‖x‖ : ℂ)⁻¹) • x
    let y' : V := ((‖y‖ : ℂ)⁻¹) • y
    have hxrep : (‖x‖ : ℂ) • x' = x := by
      dsimp only [x']
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)), one_smul]
    have hyrep : (‖y‖ : ℂ) • y' = y := by
      dsimp only [y']
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy0)), one_smul]
    have hxunit : ‖x'‖ = 1 := by
      dsimp only [x']
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hyunit : ‖y'‖ = 1 := by
      dsimp only [y']
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hunit := hmax x' (W.smul_mem _ hx) y' (W.smul_mem _ hy) hxunit hyunit
    calc
      _ = (⟪T ((‖x‖ : ℂ) • x'), (‖y‖ : ℂ) • y'⟫_ℂ).re := by rw [hxrep, hyrep]
      _ = (‖x‖ * ‖y‖) * (⟪T x', y'⟫_ℂ).re := by
        simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      _ ≤ (‖x‖ * ‖y‖) * D := mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hproj (z x : V) (hx : x ∈ W) : ⟪W.starProjection z, x⟫_ℂ = ⟪z, x⟫_ℂ := by
    have h := W.starProjection_inner_eq_zero z x hx
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  let p := W.starProjection (T.symm w)
  let q := W.starProjection (T v)
  have hleft (x : V) (hx : x ∈ W) : (⟪T x, w⟫_ℂ).re = (⟪p, x⟫_ℂ).re := by
    have h := T.inner_map_map x (T.symm w)
    rw [T.apply_symm_apply] at h
    rw [h, show ⟪p, x⟫_ℂ = _ from hproj (T.symm w) x hx]
    exact inner_re_symm (𝕜 := ℂ) x (T.symm w)
  have hright (y : V) (hy : y ∈ W) : ⟪q, y⟫_ℂ = ⟪T v, y⟫_ℂ := hproj (T v) y hy
  have hp : p = (D : ℂ) • v := by
    refine eq_smul_of_real_inner_attains_bound W (W.starProjection_apply_mem _) hvn hD
      ((hleft v hv).symm.trans hatt) ?_
    intro x hx
    rw [← hleft x hx]
    simpa only [hwn, mul_one] using hbound x hx w hw
  have hq : q = (D : ℂ) • w := by
    refine eq_smul_of_real_inner_attains_bound W (W.starProjection_apply_mem _) hwn hD
      ((congrArg Complex.re (hright w hw)).trans hatt) ?_
    intro y hy
    rw [hright y hy]
    simpa only [hvn, mul_one] using hbound v hv y hy
  refine ⟨hbound, ?_, ?_⟩
  · intro x hx
    rw [hleft x hx, hp, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (⟪v, x⟫_ℂ).re = (⟪x, v⟫_ℂ).re from inner_re_symm (𝕜 := ℂ) v x]
  · intro y hy
    rw [← hright y hy, hq, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end Kontorovich.ApollonianLocalGlobal
