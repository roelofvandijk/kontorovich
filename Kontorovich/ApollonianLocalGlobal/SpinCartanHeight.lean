module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix

theorem spin_cartan_height (A : BisectorCartan) (g : BisectorSL2)
    (h : 0 < A.radial g)
    (hL : (bisectorEulerSection (A.left g))ᴴ * bisectorEulerSection (A.left g) = 1)
    (hR : (bisectorEulerSection (A.right g))ᴴ * bisectorEulerSection (A.right g) = 1) :
    bisectorFrobeniusSq g =
      Real.exp (A.radial g / 2)^2 + Real.exp (-(A.radial g) / 2)^2 := by
  have spin_cartan_sum_normSq (M : BisectorMatrix) :
      (Mᴴ * M).trace.re = ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M j i) := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.normSq_apply, mul_comm]
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let B := bisectorCartanDiagonal (A.radial g) * bisectorTwistDiagonal (A.twist g)
  change Lᴴ * L = 1 at hL
  change Rᴴ * R = 1 at hR
  have hg : (g : BisectorMatrix) = L * B * Rᴴ := by
    simpa only [L, R, B, Matrix.mul_assoc] using A.decomposition g h
  have trace_eq : ((L * B * Rᴴ)ᴴ * (L * B * Rᴴ)).trace = (Bᴴ * B).trace := by
    calc
      _ = (R * ((Bᴴ * (Lᴴ * L)) * B) * Rᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = _ := by
        rw [hL, mul_one, Matrix.trace_mul_cycle, hR, one_mul]
  have hphase : Complex.normSq
      (Complex.exp ((2 * Real.pi * A.twist g : ℝ) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hphase
  have hd (x : ℝ) : Complex.normSq (Complex.exp ((x : ℂ) / 2)) =
      Real.exp (x / 2)^2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal]
  have hdNeg : Complex.normSq (Complex.exp (-(A.radial g : ℂ) / 2)) =
      Real.exp (-(A.radial g) / 2)^2 := by
    simpa only [Complex.ofReal_neg] using hd (-(A.radial g))
  calc
    bisectorFrobeniusSq g = (((g : BisectorMatrix)ᴴ) * (g : BisectorMatrix)).trace.re := by
      rw [spin_cartan_sum_normSq, Finset.sum_comm]
      rfl
    _ = (Bᴴ * B).trace.re := by rw [hg, trace_eq]
    _ = _ := by
      rw [spin_cartan_sum_normSq]
      simp [B, bisectorCartanDiagonal, bisectorTwistDiagonal, Fin.sum_univ_two,
        Complex.normSq_mul, Complex.normSq_conj, hphase, hd, hdNeg]

end Kontorovich.ApollonianLocalGlobal
