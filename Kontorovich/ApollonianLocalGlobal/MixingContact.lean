module

public import Kontorovich.ApollonianLocalGlobal.MixingRadialMaximum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Dissipation at an extremal matrix coefficient. The transverse Casimir
energy of a unit vector of compact type n is at least 2n. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

theorem bk_contact_tanh (t : ℝ) :
    Real.sinh (2*t) * Real.tanh t = Real.cosh (2*t) - 1 := by
  rw [Real.sinh_two_mul,Real.tanh_eq_sinh_div_cosh,Real.cosh_two_mul]
  have hc := Real.cosh_pos t
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

public theorem bk_radial_contact {n t D d a b c e x y : ℝ} (hn : 0 < n) (ht : 0 < t)
    (hD : 0 < D) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) (_he : 0 ≤ e)
    (hE : 2*n ≤ a^2+b^2) (heq : a^2+b^2 = c^2+e^2)
    (hx : x ≤ D*a*c) (hy : y ≤ D*b*e)
    (hr : Real.sinh (2*t)*(n*d) = x+y-Real.cosh (2*t)*D*(a^2+b^2)) :
    d ≤ -2 * Real.tanh t * D := by
  have hxy : x+y ≤ D*(a^2+b^2) := by
    have hh : a*c+b*e ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-c),sq_nonneg (b-e)]
    exact (add_le_add hx hy).trans ((le_of_eq (by ring : D*a*c+D*b*e = D*(a*c+b*e))).trans
      (mul_le_mul_of_nonneg_left hh hD.le))
  have hs : 0 < Real.sinh (2*t) := Real.sinh_pos_iff.mpr (by linarith)
  apply le_of_mul_le_mul_left _ (mul_pos hs hn)
  rw [mul_assoc (Real.sinh _) n d,hr]
  have hi := mul_le_mul_of_nonneg_left hE
    (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh (2*t))) hD.le)
  calc
    _ ≤ -((Real.cosh (2*t)-1)*D*(2*n)) := by linarith
    _ = _ := by rw [← bk_contact_tanh]; ring

end Kontorovich.ApollonianLocalGlobal
