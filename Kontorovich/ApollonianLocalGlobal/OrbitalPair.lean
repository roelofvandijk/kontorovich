module

public import Kontorovich.ApollonianLocalGlobal.PSKernel
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.SpinGrowthBridge
import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
public import Kontorovich.ApollonianLocalGlobal.H3Chart
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp

/-! BK (4.3). Polarizing the determinant relates the scalar Poisson
kernel to the spin action without choosing a boundary chart at infinity. -/
noncomputable section
public section
open Filter
open scoped Topology
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix Matrix.Norms.Frobenius

@[expose] def orbitalPair (z : BKH3Coordinates) (X : BisectorMatrix) : ℝ :=
  ((h3Chart z + X).det - (h3Chart z).det - X.det).re

private theorem orbitalPair_covariant (z : BKH3Coordinates) (hz : z ∈ bkH3)
    (g : BKH3Spin) (X : BisectorMatrix) :
    orbitalPair (bkH3Act g z) (bisectorHyperbolicAction g X) = orbitalPair z X := by
  have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction g Y).det = Y.det := by
    simp [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose, g.det_coe]
  have add : bisectorHyperbolicAction g (h3Chart z) + bisectorHyperbolicAction g X =
      bisectorHyperbolicAction g (h3Chart z + X) := by
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  rw [orbitalPair, h3Chart_action g hz, add, hd, hd, hd, orbitalPair]

theorem orbitalPair_scale (z : BKH3Coordinates) (X : BisectorMatrix) (r : ℝ) :
    orbitalPair z ((r : ℂ) • X) = r * orbitalPair z X := by
  simp only [orbitalPair, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.mul_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem orbitalPair_line (z : BKH3Coordinates) (hz : z ∈ bkH3) (v : BisectorSphere) :
    orbitalPair z (spinLine v) = psQ z v.val / z.2 := by
  have hy : 0 < z.2 := hz
  simp [orbitalPair, Matrix.det_fin_two, h3Chart, spinLine, psQ, psCoord,
    Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    div_eq_mul_inv]
  field_simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

theorem orbitalPair_continuous (z : BKH3Coordinates) : Continuous (orbitalPair z) := by
  unfold orbitalPair
  simp only [Matrix.det_fin_two, Matrix.add_apply]
  fun_prop

theorem orbitalPair_ratio (z : BKH3Coordinates) (hz : z ∈ bkH3)
    (v : BisectorSphere) (s : ℝ) :
    |orbitalPair z (spinLine v)| ^ (-s) = psKernel s z v.val := by
  have ht : 0 < z.2 := hz
  have hq := ps_q_pos v hz
  rw [orbitalPair_line z hz, abs_of_pos (div_pos hq ht), ps_kernel_rpow s v hz,
    Real.rpow_neg (div_pos hq ht).le, ← Real.inv_rpow (div_pos hq ht).le, inv_div]

theorem orbitalPair_shift (z : BKH3Coordinates) (hz : z ∈ bkH3)
    (g k : BKH3Spin) :
    orbitalPair (bkH3Act g z) (bisectorHyperbolicAction (g*k) 1) =
      orbitalPair z (bisectorHyperbolicAction k 1) := by
  have he : bisectorHyperbolicAction (g*k) 1 =
      bisectorHyperbolicAction g (bisectorHyperbolicAction k 1) := by
    simp [bisectorHyperbolicAction, Matrix.mul_assoc]
  rw [he, orbitalPair_covariant z hz]

@[expose] def orbitalDirection (A : BisectorCartan) (g : BisectorSL2) : BisectorMatrix :=
  (↑(Real.exp (-A.radial g)) : ℂ) • bisectorHyperbolicAction g 1

theorem orbitalDirection_limit (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite) :
    Tendsto (fun g : Γ => orbitalDirection A g.val - spinLine (A.left g.val)) cofinite (𝓝 0) := by
  have hr : Tendsto (fun g : Γ => A.radial g.val) cofinite atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [show ∀ᶠ g : Γ in cofinite, ¬ A.radial g.val ≤ r from
      by simpa only [eventually_cofinite, not_not] using boundary_radial_finite Γ A hfin r] with g hg
    exact (lt_of_not_ge hg).le
  have hX : Tendsto (fun g : Γ => bisectorFrobeniusSq g.val) cofinite atTop :=
    tendsto_atTop_mono (fun g => (Growth.radial_frobenius A g.val).1) (Real.tendsto_exp_atTop.comp hr)
  have he : Tendsto (fun g : Γ => Real.exp (-A.radial g.val)) cofinite (𝓝 0) :=
    by
      have h := (Real.tendsto_exp_atTop.comp hr).inv_tendsto_atTop
      exact h.congr (fun g ↦ (Real.exp_neg _).symm)
  have ht : Tendsto (fun g : Γ => Real.exp (-A.radial g.val) * bisectorFrobeniusSq g.val)
      cofinite (𝓝 1) := by
    have H := tendsto_const_nhds (x := (1:ℝ)) |>.add (he.mul he)
    simp only [mul_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with g hg
    rw [spin_cartan_height A g.val hg (bisectorEulerSection_unitary _).2
      (bisectorEulerSection_unitary _).2, sq, sq]
    conv_rhs =>
      rw [← Real.exp_add, ← Real.exp_add, add_halves, add_halves, mul_add, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero]
  let P (g : Γ) := ((bisectorFrobeniusSq g.val : ℂ)⁻¹) • bisectorHyperbolicAction g.val 1
  have hv : Tendsto (fun g : Γ => P g - spinLine (A.left g.val)) cofinite (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds (x := 32*‖(1 : BisectorMatrix)‖) |>.div_atTop hX)
    filter_upwards [hX.eventually (eventually_gt_atTop 2)] with g hg
    exact boundary_orbit_projector_error A g.val hg
  have hd : Tendsto (fun g : Γ => orbitalDirection A g.val - P g) cofinite (𝓝 0) := by
    have E := (ht.sub (tendsto_const_nhds (x := (1:ℝ)))).abs.mul_const 5
    simp only [sub_self, abs_zero, zero_mul] at E
    apply squeeze_zero_norm' _ E
    filter_upwards [hv.norm.eventually (gt_mem_nhds (show ‖(0:BisectorMatrix)‖ < 1 by simp))] with g hg
    have hp : ‖P g‖ ≤ 5 := by
      linarith [norm_le_norm_sub_add (P g) (spinLine (A.left g.val)), spinLine_norm_le (A.left g.val)]
    have hn : bisectorFrobeniusSq g.val ≠ 0 :=
      ((Real.exp_pos _).trans_le (Growth.radial_frobenius A g.val).1).ne'
    have hne : (bisectorFrobeniusSq g.val : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [show orbitalDirection A g.val - P g =
      (↑(Real.exp (-A.radial g.val) * bisectorFrobeniusSq g.val - 1) : ℂ) • P g by
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, sub_smul, one_smul,
          mul_smul, show (bisectorFrobeniusSq g.val : ℂ) • P g =
            bisectorHyperbolicAction g.val 1 from smul_inv_smul₀ hne _]; rfl,
      norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  simpa only [sub_add_sub_cancel, add_zero] using hd.add hv

end Kontorovich.ApollonianLocalGlobal
