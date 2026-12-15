module

public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
public import Kontorovich.ApollonianLocalGlobal.SpinChamber
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Polarization of the Descartes form in the upper half-space chart. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix

theorem h3_cone_pair (z : BKH3Coordinates) (hz : z ∈ bkH3) (v : BisectorSphere) :
    orbitalPair z (spinLine v) =
      2 * (realHeight (decodeSpin (h3Chart z)) * realHeight (decodeSpin (spinLine v)) -
        2 * ∑ i, decodeSpin (h3Chart z) i * decodeSpin (spinLine v) i) := by
  let x := decodeSpin (h3Chart z)
  let y := decodeSpin (spinLine v)
  have hline : (spinLine v)ᴴ = spinLine v := by
    have hP : (!![1, 0; 0, 0] : BisectorMatrix)ᴴ = !![1, 0; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    rw [← bisectorEulerSection_projector v]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP]
    exact (mul_assoc _ _ _).symm
  have hx : encodeSpin x = h3Chart z := encodeSpin_decodeSpin _ (h3Chart_point hz).1
  have hy : encodeSpin y = spinLine v := encodeSpin_decodeSpin _ hline
  have hxy : encodeSpin (x + y) = h3Chart z + spinLine v := by
    change encodeSpinLinear (x + y) = _
    rw [map_add]
    exact congrArg₂ (· + ·) hx hy
  change ((h3Chart z + spinLine v).det - (h3Chart z).det - (spinLine v).det).re =
    2 * (realHeight x * realHeight y - 2 * ∑ i, x i * y i)
  rw [← hxy, ← hx, ← hy, encodeSpin_det, encodeSpin_det, encodeSpin_det]
  simp only [Complex.sub_re, Complex.ofReal_re, realHeight, Pi.add_apply, Fin.sum_univ_four]
  ring

theorem h3_cone_unscale (x y : RealQuad) (hx : 0 < realHeight x) (hy : 0 < realHeight y)
    (hc : 1 / 400 ≤ 1 - 2 * ∑ i, (x i / realHeight x) * (y i / realHeight y)) :
    realHeight x * realHeight y / 400 ≤ realHeight x * realHeight y - 2 * ∑ i, x i * y i := by
  have hpos := mul_pos hx hy
  have hsum : (∑ i, (x i / realHeight x) * (y i / realHeight y)) =
      (∑ i, x i * y i) / (realHeight x * realHeight y) := by
    simp_rw [div_mul_div_comm, Finset.sum_div]
  calc
    _ = (1 / 400 : ℝ) * (realHeight x * realHeight y) := by ring
    _ ≤ (1 - 2 * ∑ i, (x i / realHeight x) * (y i / realHeight y)) *
        (realHeight x * realHeight y) := mul_le_mul_of_nonneg_right hc hpos.le
    _ = _ := by
      rw [hsum, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne']

end Kontorovich.ApollonianLocalGlobal
