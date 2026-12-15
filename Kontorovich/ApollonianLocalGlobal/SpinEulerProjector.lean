module

public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

private theorem eulerPhase_mul_star (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) * star (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
  simp

theorem bisectorEulerSection_projector (x : BisectorSphere) :
    bisectorEulerSection x * (!![1, 0; 0, 0] : BisectorMatrix) * (bisectorEulerSection x)ᴴ =
      spinLine x := by
  let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
  let w : ℂ := ⟨v 0, v 1⟩
  let t := Real.arccos (v 2) / 2
  let p := Complex.exp (↑(w.arg / 2) * Complex.I)
  let c := Real.cos t
  let s := Real.sin t
  let a := p * (c : ℂ)
  let b := star p * (s : ℂ)
  let U : BisectorMatrix := !![a, -star b; b, star a]
  change U * (!![1, 0; 0, 0] : BisectorMatrix) * Uᴴ =
    !![(1 + (v 2 : ℂ)) / 2, ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / 2;
      ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / 2, (1 - (v 2 : ℂ)) / 2]
  have hx : ‖x.val‖ = 1 := (dist_zero_right x.val).symm.trans x.property
  have hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    calc
      _ = ‖x.val‖ ^ 2 := by
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc, v]
        dsimp only [EuclideanSpace.equiv]
        exact add_left_cancel_iff.mpr rfl
      _ = 1 := by rw [hx, one_pow]
  have hzsq : v 2 ^ 2 ≤ (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hz : |v 2| ≤ 1 := by simpa only [abs_one] using sq_le_sq.mp hzsq
  have ht : 2 * t = Real.arccos (v 2) := by dsimp [t]; ring
  have hcos : Real.cos (2 * t) = v 2 := by
    rw [ht]
    exact Real.cos_arccos (abs_le.mp hz).1 (abs_le.mp hz).2
  have hc : c ^ 2 = (1 + v 2) / 2 := by
    rw [Real.cos_two_mul] at hcos
    dsimp [c]
    linarith
  have hs : s ^ 2 = (1 - v 2) / 2 := by
    rw [Real.cos_two_mul_eq_one_sub] at hcos
    dsimp [s]
    linarith
  have hnorm : Real.sin (Real.arccos (v 2)) = ‖w‖ := by
    have hsqrt : 0 ≤ 1 - v 2 ^ 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    rw [Real.sin_arccos, Real.sqrt_eq_iff_eq_sq hsqrt (norm_nonneg w), Complex.sq_norm]
    change _ = (v 0 * v 0 + v 1 * v 1)
    nlinarith
  have hp := eulerPhase_mul_star (w.arg / 2)
  change p * star p = 1 at hp
  have hp2 : p * p = Complex.exp (↑w.arg * Complex.I) := by
    dsimp [p]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have haa : a * star a = (1 + (v 2 : ℂ)) / 2 := by
    calc
      a * star a = (p * star p) * ((c : ℂ) ^ 2) := by
        simp [a, star_mul]
        ring
      _ = _ := by rw [hp, one_mul]; exact_mod_cast hc
  have hbb : b * star b = (1 - (v 2 : ℂ)) / 2 := by
    calc
      b * star b = (p * star p) * ((s : ℂ) ^ 2) := by
        simp [b, star_mul]
        ring
      _ = _ := by rw [hp, one_mul]; exact_mod_cast hs
  have hw : w = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
  have hab : a * star b = ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) / 2 := by
    calc
      a * star b = (p * p) * ((↑(2 * s * c) : ℂ) / 2) := by
        simp [a, b, star_mul]
        ring
      _ = (↑‖w‖ * Complex.exp (↑w.arg * Complex.I)) / 2 := by
        rw [hp2, ← Real.sin_two_mul, ht, hnorm]
        ring
      _ = _ := by rw [Complex.norm_mul_exp_arg_mul_I, hw]
  have hba : b * star a = ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / 2 := by
    calc
      b * star a = star (a * star b) := by simp [star_mul]
      _ = _ := by rw [hab]; simp [sub_eq_add_neg, neg_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    first | exact haa | exact hab | exact hba | exact hbb

theorem bisectorEulerSection_unitary (x : BisectorSphere) :
    bisectorEulerSection x * (bisectorEulerSection x)ᴴ = 1 ∧
      (bisectorEulerSection x)ᴴ * bisectorEulerSection x = 1 := by
  let v := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) x.val
  let t := Real.arccos (v 2) / 2
  let u := (Complex.arg ⟨v 0, v 1⟩) / 2
  let p := Complex.exp (↑u * Complex.I)
  let c := Real.cos t
  let s := Real.sin t
  let a := p * (c : ℂ)
  let b := star p * (s : ℂ)
  let U : BisectorMatrix := !![a, -star b; b, star a]
  change U * Uᴴ = 1 ∧ Uᴴ * U = 1
  have hp : p * star p = 1 := eulerPhase_mul_star u
  have haa : a * star a = (c : ℂ) ^ 2 := by
    calc
      a * star a = (p * star p) * ((c : ℂ) ^ 2) := by
        simp [a, star_mul]
        ring
      _ = _ := by rw [hp, one_mul]
  have hbb : b * star b = (s : ℂ) ^ 2 := by
    calc
      b * star b = (p * star p) * ((s : ℂ) ^ 2) := by
        simp [b, star_mul]
        ring
      _ = _ := by rw [hp, one_mul]
  have hsum : a * star a + b * star b = 1 := by
    rw [haa, hbb]
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have spinor_unitary (α β : ℂ) (h : α * star α + β * star β = 1) :
      let M : BisectorMatrix := !![α, -star β; β, star α]
      M * Mᴴ = 1 ∧ Mᴴ * M = 1 := by
    dsimp only
    change α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = 1 at h
    constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    all_goals ring_nf at h ⊢
    all_goals exact h
  exact spinor_unitary a b hsum

end Kontorovich.ApollonianLocalGlobal
