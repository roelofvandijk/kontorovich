module

public import Kontorovich.ApollonianLocalGlobal.SelbergCut
public import Kontorovich.ApollonianLocalGlobal.SelbergSeedFactor
public import Kontorovich.ApollonianLocalGlobal.SelbergGraphContinuation
import Mathlib.Tactic

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped MatrixGroups Topology ContDiff

theorem selberg_cut_values (N m : ℕ) (s : ℝ) (z : ℍ) (t : ℝ) (ht : 0 < t) :
    let a := 2 * Real.pi * ((m:ℝ)/N)
    let φ := selbergCut selbergWindow s a t
    let u := Real.log z.im / t
    let P := selbergPoincareSeed N m s z
    selbergModeSeed N m φ (ofUHP z) = P * (selbergWindow u : ℂ) ∧
    selbergModeSeed N m (selbergModeLap a φ) (ofUHP z) =
      P * (((s*(1-s) + 2*a*s*z.im) * selbergWindow u +
        (1 - 2*(s-a*z.im)) * deriv selbergWindow u / t -
          deriv (deriv selbergWindow) u / t^2 : ℝ) : ℂ) := by
  intro a φ u P
  dsimp only [selbergModeSeed, ofUHP, φ, P]
  rw [selberg_seed_factor,selbergCut_lap selbergWindow_spec.1 s a ht z.im_pos,
    selbergCut,ite_eq_left z.im_pos]
  simp only [u,a,Complex.ofReal_mul,mul_assoc,and_self]

theorem selberg_cut_eventually (N m : ℕ) (s : ℝ) (z : ℍ) :
    let a := 2 * Real.pi * ((m:ℝ)/N)
    let P := selbergPoincareSeed N m s z
    ∀ᶠ n : ℕ in atTop, let φ := selbergCut selbergWindow s a ((n:ℝ)+1);
      selbergModeSeed N m φ (ofUHP z) = P ∧
      selbergModeSeed N m (selbergModeLap a φ) (ofUHP z) =
        ((s:ℂ)*(1-s))*P + (((4 * Real.pi * ((m:ℝ)/N):ℝ):ℂ) * s) *
          selbergPoincareSeed N m ((s:ℂ)+1) z := by
  intro a P
  filter_upwards [selbergWindow_eventually z.im] with n hn
  have hh := selberg_cut_values N m s z ((n:ℝ)+1) (by positivity)
  dsimp only at hn hh ⊢
  rw [hh.1, hh.2,hn.1,hn.2.1,hn.2.2,selberg_seed_step]
  simp only [P, Complex.ofReal_one, mul_one, mul_zero,zero_div,add_zero,sub_zero,true_and]
  push_cast
  ring

theorem selberg_cut_majorant (N m : ℕ) (s : ℝ) :
    let a := 2 * Real.pi * ((m:ℝ)/N)
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℍ),
      let φ := selbergCut selbergWindow s a ((n:ℝ)+1)
      let B := C * (‖selbergPoincareSeed N m s z‖ + ‖selbergPoincareSeed N m ((s:ℂ)+1) z‖)
      ‖selbergModeSeed N m φ (ofUHP z)‖ ≤ B ∧
      ‖selbergModeSeed N m (selbergModeLap a φ) (ofUHP z)‖ ≤ B := by
  intro a
  obtain ⟨C,hC,hb⟩ := selbergCut_coeff_bound s a
  refine ⟨C,fun n z => ?_⟩
  have hh := selberg_cut_values N m s z ((n:ℝ)+1) (by positivity)
  dsimp only at hh ⊢
  rw [hh.1,hh.2,selberg_seed_step,norm_mul,norm_mul,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos]
  have H (r : ℝ) (hr : |r| ≤ C * (1+z.im)) :
      ‖selbergPoincareSeed N m s z‖ * |r| ≤ C * (‖selbergPoincareSeed N m s z‖ +
      ‖selbergPoincareSeed N m s z‖ * z.im) := by
    refine (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  refine ⟨H _ ((selbergWindow_spec.2.2.1 _).trans ?_), H _ (hb _ _ _ (by simp) z.im_pos)⟩
  exact one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right z.im_pos.le)

end Kontorovich.ApollonianLocalGlobal
