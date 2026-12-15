module

public import Kontorovich.ApollonianLocalGlobal.SpinCoercive
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp

/-! The upper half-space chart for the Hermitian model of hyperbolic space. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def h3Chart (z : BKH3Coordinates) : BisectorMatrix :=
  !![(((‖z.1‖^2 + z.2^2)/z.2 : ℝ) : ℂ), z.1 / (z.2 : ℂ);
     star z.1 / (z.2 : ℂ), ((1/z.2 : ℝ) : ℂ)]

theorem h3Chart_point {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bisectorHyperbolicPoint (h3Chart z) := by
  have ht : 0 < z.2 := hz
  have htC : (z.2 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h3Chart, Matrix.conjTranspose_apply]
  · change 0 < ((‖z.1‖^2 + z.2^2)/z.2 : ℝ)
    positivity
  · rw [Matrix.det_fin_two]
    change (((‖z.1‖^2 + z.2^2)/z.2 : ℝ) : ℂ) * ((1/z.2 : ℝ) : ℂ) -
      z.1/(z.2 : ℂ) * (star z.1/(z.2 : ℂ)) = 1
    push_cast
    rw [← Complex.mul_conj']
    change (z.1 * star z.1 + (z.2 : ℂ)^2) / (z.2 : ℂ) * (1/(z.2 : ℂ)) -
      z.1/(z.2 : ℂ) * (star z.1/(z.2 : ℂ)) = 1
    field_simp
    ring

theorem h3Chart_inj : Set.InjOn h3Chart bkH3 := by
  rintro ⟨w,t⟩ ht ⟨v,s⟩ hs he
  have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  have hts : t = s := by
    have hh := congrArg (fun M : BisectorMatrix => (M 1 1).re) he
    simpa [h3Chart, one_div] using hh
  subst s
  have hv : w / (t : ℂ) = v / (t : ℂ) :=
    congrArg (fun M : BisectorMatrix => M 0 1) he
  exact Prod.ext ((div_left_inj₀ ht₀).1 hv) rfl

theorem bkH3_denom_pos (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    0 < ‖g 1 0*z.1 + g 1 1‖^2 + ‖g 1 0‖^2*z.2^2 := by
  have ht : 0 < z.2 := hz
  by_cases hc : g 1 0 = 0
  · have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hd
    have hd' : g 1 1 ≠ 0 := by intro hh; simp [hc, hh] at hd
    simp [hc, sq_pos_of_pos (norm_pos_iff.mpr hd')]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) (sq_pos_of_pos ht))

theorem bkH3Act_mem (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Act g z ∈ bkH3 := by
  exact div_pos hz (bkH3_denom_pos g hz)

theorem h3Chart_action_entry (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (i j : Fin 2) :
    bisectorHyperbolicAction g (h3Chart z) i j =
      ((g i 0*z.1 + g i 1) * star (g j 0*z.1 + g j 1) +
        g i 0 * star (g j 0) * (z.2 : ℂ)^2) / (z.2 : ℂ) := by
  have ht : 0 < z.2 := hz
  have htC : (z.2 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp [bisectorHyperbolicAction, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, h3Chart, star_add, star_mul]
  rw [← Complex.mul_conj']
  field_simp
  ring

private theorem hyperbolicPoint_ext {X Y : BisectorMatrix}
    (hX : bisectorHyperbolicPoint X) (hY : bisectorHyperbolicPoint Y)
    (h₁ : X 0 1 = Y 0 1) (h₂ : X 1 1 = Y 1 1) (hne : Y 1 1 ≠ 0) : X = Y := by
  have h₃ : X 1 0 = Y 1 0 := by
    have hx : star (X 0 1) = X 1 0 := congrArg (fun M : BisectorMatrix => M 1 0) hX.1
    have hy : star (Y 0 1) = Y 1 0 := congrArg (fun M : BisectorMatrix => M 1 0) hY.1
    exact hx.symm.trans ((congrArg star h₁).trans hy)
  have hd := hX.2.2.trans hY.2.2.symm
  rw [Matrix.det_fin_two, Matrix.det_fin_two, h₁, h₃, h₂] at hd
  have h₀ : X 0 0 = Y 0 0 := mul_right_cancel₀ hne (sub_left_inj.mp hd)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem h3Chart_action (g : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    h3Chart (bkH3Act g z) = bisectorHyperbolicAction g (h3Chart z) := by
  have ht : 0 < z.2 := hz
  let b := g 1 0 * z.1 + g 1 1
  let d := ‖b‖^2 + ‖g 1 0‖^2 * z.2^2
  have hd : 0 < d := bkH3_denom_pos g hz
  have htC : (z.2 : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let n := (g 0 0 * z.1 + g 0 1) * star b +
    g 0 0 * star (g 1 0) * (z.2 : ℂ)^2
  have h₁₁ : h3Chart (bkH3Act g z) 1 1 = bisectorHyperbolicAction g (h3Chart z) 1 1 := by
    rw [h3Chart_action_entry g hz]
    change ((1/(z.2/d) : ℝ) : ℂ) =
      (b * star b + g 1 0 * star (g 1 0) * (z.2 : ℂ)^2) / (z.2 : ℂ)
    have hmul (a : ℂ) : a * star a = ((‖a‖^2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact Complex.mul_conj' a
    rw [hmul, hmul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    change ((1/(z.2/d) : ℝ) : ℂ) = (d : ℂ)/(z.2 : ℂ)
    push_cast
    field_simp
  have h₀₁ : h3Chart (bkH3Act g z) 0 1 =
      bisectorHyperbolicAction g (h3Chart z) 0 1 := by
    rw [h3Chart_action_entry g hz]
    change (n/(d : ℂ)) / (((z.2/d : ℝ) : ℂ)) = n / (z.2 : ℂ)
    push_cast
    field_simp
  refine hyperbolicPoint_ext (h3Chart_point (bkH3Act_mem g hz))
    (bisectorHyperbolicAction_point g (h3Chart_point hz)) h₀₁ h₁₁ ?_
  rw [← h₁₁]
  change ((1/(z.2/d) : ℝ) : ℂ) ≠ 0
  exact_mod_cast (one_div_ne_zero (div_ne_zero ht.ne' hd.ne'))

end Kontorovich.ApollonianLocalGlobal
