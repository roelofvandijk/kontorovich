module

public import Kontorovich.ApollonianLocalGlobal.PSL2Exterior
public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two estimates along the exterior normal in Sullivan (1984), §5. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

/-- Polarized determinant in the Hermitian model. The first entry may be
a tangent vector to the determinant-one hyperboloid. -/
def psL2NormalPair (X Y : BisectorMatrix) : ℝ :=
  ((X + Y).det - X.det - Y.det).re

private theorem ps_l2_normal_pair_linear (X W Y : BisectorMatrix) (a b : ℝ) :
    psL2NormalPair (((a : ℂ) • X) + ((b : ℂ) • W)) Y =
      a * psL2NormalPair X Y + b * psL2NormalPair W Y := by
  simp only [psL2NormalPair, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.mul_im,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem ps_l2_from_supporting_normal {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {p q : BKH3Coordinates} (hp : p ∈ bkH3) (hq : q ∈ bkH3)
    (W : BisectorMatrix)
    (hn : h3Chart p = ((Real.cosh R : ℝ) : ℂ) • h3Chart q +
      ((Real.sinh R : ℝ) : ℂ) • W)
    (hs : ∀ᵐ v : BisectorSphere ∂ν, 0 ≤ psL2NormalPair W (spinLine v)) :
    psPoissonIntegral δ ν p ≤ ((2 : ℝ) ^ δ * Real.exp (-δ * R)) * psPoissonIntegral δ ν q := by
  apply ps_l2_exterior_decay hδ ν hp hq
  filter_upwards [hs] with v hv
  rw [← orbitalPair_line q hq v, ← orbitalPair_line p hp v]
  have hpair : Real.cosh R * psL2NormalPair (h3Chart q) (spinLine v) ≤
      psL2NormalPair (h3Chart p) (spinLine v) := by
    rw [hn, ps_l2_normal_pair_linear]
    exact le_add_of_nonneg_right (mul_nonneg (Real.sinh_nonneg_iff.mpr hR) hv)
  simpa only [orbitalPair, psL2NormalPair] using hpair

/-- The principal-curvature factors in the normal-area Jacobian have
exponential growth at most two when the curvatures are bounded. -/
theorem ps_l2_normal_area_bound {R K κ₁ κ₂ : ℝ} (hR : 0 ≤ R)
    (h₁ : 0 ≤ κ₁) (h₂ : 0 ≤ κ₂) (h₁K : κ₁ ≤ K) (h₂K : κ₂ ≤ K) :
    (Real.cosh R + κ₁ * Real.sinh R) * (Real.cosh R + κ₂ * Real.sinh R) ≤
      (1 + K)^2 * Real.exp (2 * R) := by
  have hK := h₁.trans h₁K
  have hs := Real.sinh_nonneg_iff.mpr hR
  have hc : 0 ≤ Real.cosh R := (Real.cosh_pos R).le
  have he := Real.exp_monotone (show -R ≤ R by linarith)
  have hc' : Real.cosh R ≤ Real.exp R := by rw [Real.cosh_eq]; linarith
  have hs' : Real.sinh R ≤ Real.exp R := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos R, Real.exp_pos (-R)]
  have hb (κ : ℝ) (hκ : 0 ≤ κ) (hκK : κ ≤ K) :
      Real.cosh R + κ * Real.sinh R ≤ (1 + K) * Real.exp R := by
    rw [add_mul, one_mul]
    exact add_le_add hc' (mul_le_mul hκK hs' hs hK)
  calc
    _ ≤ ((1 + K) * Real.exp R) * ((1 + K) * Real.exp R) :=
      mul_le_mul (hb κ₁ h₁ h₁K) (hb κ₂ h₂ h₂K) (add_nonneg hc (mul_nonneg h₂ hs)) (by positivity)
    _ = _ := by
      rw [two_mul, Real.exp_add]
      ring

end Kontorovich.ApollonianLocalGlobal
