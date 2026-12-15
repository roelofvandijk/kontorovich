module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper half-space Poisson kernel on the sphere at infinity. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff
open Set

abbrev PSBoundaryVector := EuclideanSpace ℝ (Fin 3)

def psCoord (j : Fin 3) : BKH3Coordinates →L[ℝ] ℝ :=
  if j = 0 then Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  else if j = 1 then Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  else ContinuousLinearMap.snd ℝ ℂ ℝ

def psQ (z : BKH3Coordinates) (v : PSBoundaryVector) : ℝ :=
  ((1 - v 2) / 2) * (psCoord 0 z ^ 2 + psCoord 1 z ^ 2 + z.2 ^ 2) -
    v 0 * psCoord 0 z - v 1 * psCoord 1 z + (1 + v 2) / 2

def psDq (v : PSBoundaryVector) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  (1 - v 2) * psCoord j z - if j = 2 then 0 else v j

def psLogKernel (z : BKH3Coordinates) (v : PSBoundaryVector) : ℝ :=
  Real.log z.2 - Real.log (psQ z v)

def psKernel (δ : ℝ) (z : BKH3Coordinates) (v : PSBoundaryVector) : ℝ :=
  Real.exp (δ * psLogKernel z v)

def psKernelDomain : Set (BKH3Coordinates × PSBoundaryVector) :=
  {p | 0 < p.1.2 ∧ 0 < psQ p.1 p.2}

theorem ps_open_h3 : IsOpen bkH3 := by
  exact isOpen_lt continuous_const continuous_snd

theorem ps_coord_basis (i j : Fin 3) :
    psCoord i (bkH3Basis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [psCoord, bkH3Basis]

theorem ps_coord_height (z : BKH3Coordinates) : psCoord 2 z = z.2 := by
  norm_num [psCoord]

private theorem ps_sphere_eq (v : BisectorSphere) : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
  have hn : ‖v.val‖ = 1 := by
    have hv : dist v.val 0 = 1 := v.property
    rwa [dist_zero_right] at hv
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
  rw [hn, Fin.sum_univ_three] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

theorem ps_q_gradient_norm (v : BisectorSphere) (z : BKH3Coordinates) :
    (psDq v.val 0 z) ^ 2 + (psDq v.val 1 z) ^ 2 + (psDq v.val 2 z) ^ 2 =
      2 * (1 - v.val 2) * psQ z v.val := by
  have hv := ps_sphere_eq v
  norm_num [psDq, psQ, ps_coord_height]
  linear_combination hv

theorem ps_q_pos (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    0 < psQ z v.val := by
  have ht : 0 < z.2 := hz
  have hs := ps_sphere_eq v
  have hn : 0 ≤ 1 - v.val 2 := by
    nlinarith [sq_nonneg (v.val 0), sq_nonneg (v.val 1), sq_nonneg (v.val 2 - 1)]
  rcases hn.eq_or_lt with he | hp
  · have h₂ : v.val 2 = 1 := by linarith
    have h₀ : v.val 0 = 0 := by
      rw [h₂] at hs
      nlinarith [sq_nonneg (v.val 1)]
    have h₁ : v.val 1 = 0 := by
      rw [h₂, h₀] at hs
      nlinarith
    norm_num [psQ, h₂, h₀, h₁]
  · have hv : psDq v.val 2 z = (1 - v.val 2) * z.2 := by
      norm_num [psDq, ps_coord_height]
    have hq := ps_q_gradient_norm v z
    rw [hv] at hq
    have hm : 0 < 2 * (1 - v.val 2) * psQ z v.val := by
      rw [← hq]
      positivity
    exact pos_of_mul_pos_right hm (by positivity)

theorem ps_q_smooth :
    ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psQ p.1 p.2) := by
  unfold psQ
  have hv (j : Fin 3) : ContDiff ℝ ∞
      (fun p : BKH3Coordinates × PSBoundaryVector => p.2 j) :=
    (EuclideanSpace.proj j : PSBoundaryVector →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx (j : Fin 3) : ContDiff ℝ ∞
      (fun p : BKH3Coordinates × PSBoundaryVector => psCoord j p.1) :=
    (psCoord j).contDiff.comp contDiff_fst
  fun_prop

theorem ps_kernel_domain_open : IsOpen psKernelDomain := by
  exact (isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).inter
    (isOpen_lt continuous_const ps_q_smooth.continuous)

private theorem ps_log_kernel_smooth :
    ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psLogKernel p.1 p.2)
      psKernelDomain := by
  have ht : ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hy : ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => Real.log p.1.2)
      psKernelDomain :=
    Real.contDiffOn_log.comp ht.contDiffOn (fun p (hp : p ∈ psKernelDomain) => hp.1.ne')
  have hq : ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => Real.log (psQ p.1 p.2))
      psKernelDomain :=
    Real.contDiffOn_log.comp ps_q_smooth.contDiffOn (fun p (hp : p ∈ psKernelDomain) => hp.2.ne')
  exact hy.sub hq

theorem ps_kernel_smooth (δ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psKernel δ p.1 p.2)
      psKernelDomain := by
  exact Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul ps_log_kernel_smooth)

theorem ps_kernel_rpow (δ : ℝ) (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    psKernel δ z v.val = (z.2 / psQ z v.val) ^ δ := by
  have ht : 0 < z.2 := hz
  have hq := ps_q_pos v hz
  rw [Real.rpow_def_of_pos (div_pos ht hq), Real.log_div ht.ne' hq.ne', psKernel, psLogKernel]
  rw [mul_comm]

end Kontorovich.ApollonianLocalGlobal
