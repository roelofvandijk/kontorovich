module

public import Kontorovich.ApollonianLocalGlobal.GapGroundEnergy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The directional derivative estimate along the unit-speed paths of Kim's Step II. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators

def bkH3VelocityCoord (w : BKH3Coordinates) (j : Fin 3) : ℝ :=
  if j = 0 then w.1.re else if j = 1 then w.1.im else w.2

/-- A direction with hyperbolic speed at most one has squared directional
derivative at most the squared hyperbolic gradient norm. -/
theorem bkH3_path_deriv_sq_le {f : BKH3Coordinates → ℝ} {γ : ℝ → BKH3Coordinates}
    {t : ℝ} {w : BKH3Coordinates} (hz : γ t ∈ bkH3)
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ w t)
    (hs : (∑ j, bkH3VelocityCoord w j ^ 2) ≤ (γ t).2 ^ 2) :
    deriv (fun s => f (γ s)) t ^ 2 ≤ (γ t).2 ^ 3 * bkH3EnergyDensity f (γ t) := by
  have hb : (∑ j, bkH3VelocityCoord w j • bkH3Basis j) = w := by
    rw [Fin.sum_univ_three]
    apply Prod.ext
    · apply Complex.ext <;> norm_num [bkH3VelocityCoord, bkH3Basis, Complex.real_smul,
        Complex.mul_re, Complex.mul_im]
    · norm_num [bkH3VelocityCoord, bkH3Basis]
  have hderiv : deriv (fun s => f (γ s)) t =
      ∑ j, bkH3VelocityCoord w j * bkH3Partial j f (γ t) := by
    have hc : HasDerivAt (fun s => f (γ s)) (fderiv ℝ f (γ t) w) t :=
      HasFDerivAt.comp_hasDerivAt t (DifferentiableAt.hasFDerivAt hf) hγ
    rw [hc.deriv]
    conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, smul_eq_mul, bkH3Partial]
  rw [hderiv]
  calc
    _ ≤ (∑ j, bkH3VelocityCoord w j ^ 2) * (∑ j, bkH3Partial j f (γ t) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (γ t).2 ^ 2 * (∑ j, bkH3Partial j f (γ t) ^ 2) :=
      mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = _ := by
      unfold bkH3EnergyDensity
      field_simp [ne_of_gt (show 0 < (γ t).2 from hz)]

end Kontorovich.ApollonianLocalGlobal
