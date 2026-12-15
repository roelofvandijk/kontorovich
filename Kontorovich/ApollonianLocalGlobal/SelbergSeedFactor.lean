module

public import Kontorovich.ApollonianLocalGlobal.SelbergPeriodLimit
import Mathlib.Tactic

/-! The real-exponent seed and the two absolute majorants. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped MatrixGroups Topology

theorem selberg_seed_factor (N m : ℕ) (s : ℝ) (z : ℍ) :
    selbergPoincareSeed N m s z =
      Complex.exp (2 * Real.pi * Complex.I * ((m:ℂ)/N) * (z.re : ℂ)) *
        (Real.exp (s * Real.log z.im - 2*Real.pi*((m:ℝ)/N)*z.im) : ℂ) := by
  unfold selbergPoincareSeed
  rw [← Complex.ofReal_cpow z.im_pos.le, Real.rpow_def_of_pos z.im_pos,
    Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have he : (z : ℂ) = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im _).symm
  rw [he]
  push_cast
  linear_combination 2 * Real.pi * ((m:ℂ) / N) * (z.im:ℂ) * Complex.I_sq

theorem selberg_seed_step (N m : ℕ) (s : ℝ) (z : ℍ) :
    selbergPoincareSeed N m ((s:ℂ)+1) z = selbergPoincareSeed N m s z * (z.im:ℂ) := by
  unfold selbergPoincareSeed
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr z.im_pos.ne'),Complex.cpow_one]
  ring

theorem selberg_period_envelope {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {s : ℝ} (hs : 1 < s) (C : ℝ) :
    let b := fun z : ℍ => fun q : Quotient (gammaInfSetoid N) =>
      C * (‖poincareCosetTerm N m s z q‖ + ‖poincareCosetTerm N m ((s:ℂ)+1) z q‖)
    (∀ z, Summable (b z)) ∧ MemLp (fun z => ∑' i, b z i) 2 (hypMeas N) := by
  intro b
  have hs₀ : 1 < (s:ℂ).re := hs
  have hs₁ : 1 < ((s:ℂ)+1).re := by simp; linarith
  have h₀ (z : ℍ) := (poincareSeries_summable (NeZero.pos N) m hs₀ z).norm
  have h₁ (z : ℍ) := (poincareSeries_summable (NeZero.pos N) m hs₁ z).norm
  refine ⟨fun z => ((h₀ z).add (h₁ z)).mul_left C,?_⟩
  have h := ((selbergPoincare_absolute (N := N) hm hs₀).add
    (selbergPoincare_absolute (N := N) hm hs₁)).const_mul C
  convert h using 1
  funext z
  unfold b
  rw [tsum_mul_left, (h₀ z).tsum_add (h₁ z)]
  rfl

end Kontorovich.ApollonianLocalGlobal
