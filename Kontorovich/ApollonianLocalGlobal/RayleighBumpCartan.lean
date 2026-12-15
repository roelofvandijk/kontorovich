module

public import Kontorovich.ApollonianLocalGlobal.SpinDomain
public import Kontorovich.ApollonianLocalGlobal.SpinBallChart
public import Kontorovich.ApollonianLocalGlobal.RayleighCompact
public import Kontorovich.ApollonianLocalGlobal.RayleighSphericalAverage
public import Kontorovich.ApollonianLocalGlobal.RayleighSelection
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit Cartan 1-parameter subgroups in `SL(2, ℂ)` (`BKSpinGroup`),
their upper half-space trajectories, gradient energy and Laplacian identities,
and smooth left-invariant directional derivatives. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff Matrix Topology
open Filter Set

private theorem h3_open_cartan : IsOpen bkH3 :=
  isOpen_lt continuous_const continuous_snd

/-- Three explicit hyperbolic 1-parameter subgroups in `SL(2, ℂ)`. -/
def bkPMatrix (j : Fin 3) (t : ℝ) : BisectorMatrix :=
  if j = 0 then
    !![((Real.cosh (t / 2) : ℝ) : ℂ), ((Real.sinh (t / 2) : ℝ) : ℂ);
       ((Real.sinh (t / 2) : ℝ) : ℂ), ((Real.cosh (t / 2) : ℝ) : ℂ)]
  else if j = 1 then
    !![((Real.cosh (t / 2) : ℝ) : ℂ), Complex.I * ((Real.sinh (t / 2) : ℝ) : ℂ);
       -Complex.I * ((Real.sinh (t / 2) : ℝ) : ℂ), ((Real.cosh (t / 2) : ℝ) : ℂ)]
  else
    !![((Real.exp (t / 2) : ℝ) : ℂ), 0;
       0, ((Real.exp (-(t / 2)) : ℝ) : ℂ)]

theorem bkPMatrix_det (j : Fin 3) (t : ℝ) : (bkPMatrix j t).det = 1 := by
  fin_cases j
  · simp [bkPMatrix, Matrix.det_fin_two]
    have h := Complex.cosh_sq_sub_sinh_sq ((t : ℂ) / 2)
    linear_combination h
  · simp [bkPMatrix, Matrix.det_fin_two]
    have h := Complex.cosh_sq_sub_sinh_sq ((t : ℂ) / 2)
    have hi := Complex.I_sq
    linear_combination h + (Complex.sinh ((t : ℂ) / 2))^2 * hi
  · simp [bkPMatrix, Matrix.det_fin_two]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- Cartan 1-parameter subgroup `j : Fin 3` inside `BKSpinGroup`. -/
def bkPCurve (j : Fin 3) (t : ℝ) : BKSpinGroup :=
  ⟨bkPMatrix j t, bkPMatrix_det j t⟩

theorem bkPCurve_zero (j : Fin 3) : bkPCurve j 0 = 1 := by
  ext a b
  change bkPMatrix j 0 a b = (1 : BisectorMatrix) a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [bkPMatrix]

theorem bkPCurve_add (j : Fin 3) (t τ : ℝ) :
    bkPCurve j (t + τ) = bkPCurve j t * bkPCurve j τ := by
  ext a b
  change bkPMatrix j (t + τ) a b = (bkPMatrix j t * bkPMatrix j τ) a b
  have h1 : ((t : ℂ) + τ) / 2 = (t : ℂ) / 2 + (τ : ℂ) / 2 := by ring
  have hc := Complex.cosh_add ((t : ℂ) / 2) ((τ : ℂ) / 2)
  have hs := Complex.sinh_add ((t : ℂ) / 2) ((τ : ℂ) / 2)
  have hi := Complex.I_sq
  fin_cases j
  · fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, Matrix.mul_apply, Fin.sum_univ_two, h1]
    · linear_combination hc
    · linear_combination hs
    · linear_combination hs
    · linear_combination hc
  · fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, Matrix.mul_apply, Fin.sum_univ_two, h1]
    · linear_combination hc + Complex.sinh ((t : ℂ) / 2) * Complex.sinh ((τ : ℂ) / 2) * hi
    · linear_combination Complex.I * hs
    · linear_combination -Complex.I * hs
    · linear_combination hc + Complex.sinh ((t : ℂ) / 2) * Complex.sinh ((τ : ℂ) / 2) * hi
  · (fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, Matrix.mul_apply, Fin.sum_univ_two, h1, Complex.exp_add]; ((expose_names; exact CommSemigroup.mul_comm (Complex.exp (-(↑τ / 2))) (Complex.exp (-(↑t / 2))))))

theorem bkPCurve_neg (j : Fin 3) (t : ℝ) : bkPCurve j (-t) = (bkPCurve j t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← bkPCurve_add, neg_add_cancel, bkPCurve_zero])

/-- Pauli matrices forming an orthonormal basis of traceless 2×2 Hermitian matrices. -/
def bkPauli (j : Fin 3) : BisectorMatrix :=
  if j = 0 then !![0, 1; 1, 0]
  else if j = 1 then !![0, Complex.I; -Complex.I, 0]
  else !![1, 0; 0, -1]

private theorem bkPauli_hermitian (j : Fin 3) : (bkPauli j)ᴴ = bkPauli j := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [bkPauli, Matrix.conjTranspose_apply]

private theorem bkPauli_trace (j : Fin 3) : (bkPauli j).trace = 0 := by
  fin_cases j <;> simp [bkPauli, Matrix.trace, Fin.sum_univ_two]

private theorem bkPauli_mul_trace (a b : Fin 3) :
    (bkPauli a * bkPauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [bkPauli, Matrix.trace, Fin.sum_univ_two] <;>
    norm_num

private theorem bkPMatrix_hermitian (j : Fin 3) (t : ℝ) : (bkPMatrix j t)ᴴ = bkPMatrix j t := by
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [bkPMatrix, Matrix.conjTranspose_apply, -Complex.ofReal_cosh, -Complex.ofReal_sinh,
      -Complex.ofReal_exp]

private theorem bkPMatrix_mul_adjoint (j : Fin 3) (t : ℝ) :
    bkPMatrix j t * (bkPMatrix j t)ᴴ =
      ((Real.cosh t : ℝ) : ℂ) • (1 : BisectorMatrix) +
        ((Real.sinh t : ℝ) : ℂ) • bkPauli j := by
  rw [bkPMatrix_hermitian]
  have hm : bkPMatrix j t * bkPMatrix j t = bkPMatrix j (t + t) :=
    congrArg (fun g : BKSpinGroup => (g : BisectorMatrix)) (bkPCurve_add j t t).symm
  rw [hm]
  have ht : (t + t) / 2 = t := by ring
  have hcos : Real.cosh t + Real.sinh t = Real.exp t := Real.cosh_add_sinh t
  have hsub : Real.cosh t - Real.sinh t = Real.exp (-t) := Real.cosh_sub_sinh t
  ext a b
  fin_cases j
  · fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, bkPauli, ht, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp]
  · fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, bkPauli, ht, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp] <;>
      ring
  · fin_cases a <;> fin_cases b <;>
      simp [bkPMatrix, bkPauli, ht, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp]
    · rw [← Complex.ofReal_add, hcos]
    · rw [← sub_eq_add_neg, ← Complex.ofReal_sub, hsub]

/-- Adjoint `SO(3)` rotation matrix of `k ∈ SU(2)` acting on Pauli matrices. -/
def bkRotMatrix (k : bkRayleighCompactSubgroup) (j m : Fin 3) : ℝ :=
  (((k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ * bkPauli m).trace).re / 2

private theorem bk_herm_traceless_expand {M : BisectorMatrix} (hH : Mᴴ = M) (hT : M.trace = 0) :
    M = ∑ m : Fin 3, (((M * bkPauli m).trace.re / 2 : ℝ) : ℂ) • bkPauli m := by
  have h00 : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 0
  have h10 : star (M 0 1) = M 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 1) 0
  have htr : M 0 0 + M 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using hT
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  have h00im : (M 0 0).im = 0 := by
    have := congrArg Complex.im h00
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have h0 : (M * bkPauli 0).trace.re / 2 = (M 0 1).re := by
    have htr0 : (M * bkPauli 0).trace = M 0 1 + M 1 0 := by
      simp [bkPauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    rw [htr0, ← h10]
    simp
  have h1 : (M * bkPauli 1).trace.re / 2 = (M 0 1).im := by
    have htr1 : (M * bkPauli 1).trace = M 0 1 * (-Complex.I) + M 1 0 * Complex.I := by
      simp [bkPauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    rw [htr1, ← h10]
    simp
  have h2 : (M * bkPauli 2).trace.re / 2 = (M 0 0).re := by
    have htr2 : (M * bkPauli 2).trace = M 0 0 - M 1 1 := by
      simp [bkPauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [htr2, h11]
    simp
  rw [Fin.sum_univ_three, h0, h1, h2]
  ext a b
  fin_cases a <;> fin_cases b
  · simp [bkPauli]
    exact Complex.ext rfl h00im
  · simp [bkPauli]
  · simp [bkPauli, ← h10]
    apply Complex.ext <;> simp
  · simp [bkPauli, h11]
    apply Complex.ext <;> simp [h00im]

theorem bkRotMatrix_conj_eq (k : bkRayleighCompactSubgroup) (j : Fin 3) :
    (k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ =
      ∑ m : Fin 3, ((bkRotMatrix k j m : ℝ) : ℂ) • bkPauli m := by
  let M : BisectorMatrix := (k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ
  have hH : Mᴴ = M := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, bkPauli_hermitian]
    rw [mul_assoc]
  have hk : (k : BisectorMatrix)ᴴ * (k : BisectorMatrix) = 1 := k.property
  have hT : M.trace = 0 := by
    dsimp only [M]
    rw [Matrix.trace_mul_cycle, hk, one_mul, bkPauli_trace]
  exact bk_herm_traceless_expand hH hT

private theorem bkRotMatrix_transpose (k : bkRayleighCompactSubgroup) (j m : Fin 3) :
    bkRotMatrix k j m = bkRotMatrix k⁻¹ m j := by
  have hkinv : ((k⁻¹ : bkRayleighCompactSubgroup) : BisectorMatrix) = (k : BisectorMatrix)ᴴ :=
    (bk_rayleigh_adjoint_eq_inv k.val k.property).symm
  dsimp only [bkRotMatrix]
  rw [hkinv, Matrix.conjTranspose_conjTranspose]
  have ht : (((k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ * bkPauli m).trace) =
      (((k : BisectorMatrix)ᴴ * bkPauli m * (k : BisectorMatrix) * bkPauli j).trace) := by
    calc
      ((k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ * bkPauli m).trace
        = (((k : BisectorMatrix) * bkPauli j) * ((k : BisectorMatrix)ᴴ * bkPauli m)).trace := by
          simp only [mul_assoc]
      _ = (((k : BisectorMatrix)ᴴ * bkPauli m) * ((k : BisectorMatrix) * bkPauli j)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((k : BisectorMatrix)ᴴ * bkPauli m * (k : BisectorMatrix) * bkPauli j).trace := by
          simp only [mul_assoc]
  rw [ht]

theorem bkRotMatrix_row_dot (k : bkRayleighCompactSubgroup) (a b : Fin 3) :
    ∑ m : Fin 3, bkRotMatrix k a m * bkRotMatrix k b m = if a = b then 1 else 0 := by
  let Ma : BisectorMatrix := (k : BisectorMatrix) * bkPauli a * (k : BisectorMatrix)ᴴ
  let Mb : BisectorMatrix := (k : BisectorMatrix) * bkPauli b * (k : BisectorMatrix)ᴴ
  have hMa := bkRotMatrix_conj_eq k a
  have hMb := bkRotMatrix_conj_eq k b
  have htr : (Ma * Mb).trace = if a = b then 2 else 0 := by
    have hk : (k : BisectorMatrix)ᴴ * (k : BisectorMatrix) = 1 := k.property
    calc
      (Ma * Mb).trace
        = (((k : BisectorMatrix) * (bkPauli a * ((k : BisectorMatrix)ᴴ * (k : BisectorMatrix)) * bkPauli b)) *
            (k : BisectorMatrix)ᴴ).trace := by
          simp only [Ma, Mb, mul_assoc]
      _ = ((k : BisectorMatrix) * ((bkPauli a * bkPauli b) * (k : BisectorMatrix)ᴴ)).trace := by
          rw [hk, mul_one]; simp only [mul_assoc]
      _ = (((bkPauli a * bkPauli b) * (k : BisectorMatrix)ᴴ) * (k : BisectorMatrix)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (bkPauli a * bkPauli b * ((k : BisectorMatrix)ᴴ * (k : BisectorMatrix))).trace := by
          simp only [mul_assoc]
      _ = (bkPauli a * bkPauli b).trace := by rw [hk, mul_one]
      _ = if a = b then 2 else 0 := bkPauli_mul_trace a b
  have hsum : (Ma * Mb).trace =
      ∑ m : Fin 3, ((2 * (bkRotMatrix k a m * bkRotMatrix k b m) : ℝ) : ℂ) := by
    calc
      (Ma * Mb).trace
        = ((∑ m : Fin 3, ((bkRotMatrix k a m : ℝ) : ℂ) • bkPauli m) *
            (∑ n : Fin 3, ((bkRotMatrix k b n : ℝ) : ℂ) • bkPauli n)).trace := by
          rw [← hMa, ← hMb]
      _ = ∑ m : Fin 3, ∑ n : Fin 3,
            ((bkRotMatrix k a m : ℝ) : ℂ) * ((bkRotMatrix k b n : ℝ) : ℂ) *
              (bkPauli m * bkPauli n).trace := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.trace_smul, smul_eq_mul, mul_assoc]
      _ = ∑ m : Fin 3, ((2 * (bkRotMatrix k a m * bkRotMatrix k b m) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_eq_single m]
          · rw [bkPauli_mul_trace, ite_eq_left rfl]; push_cast; ring
          · intro n _ hnm
            rw [bkPauli_mul_trace, ite_eq_right hnm.symm]; ring
          · intro hm; exact absurd (Finset.mem_univ m) hm
  have hre := congrArg (fun z : ℂ => z.re / 2) (htr.symm.trans hsum)
  simp only [Complex.re_sum, Complex.ofReal_re] at hre
  have hreal : (∑ m : Fin 3, 2 * (bkRotMatrix k a m * bkRotMatrix k b m)) / 2 =
      ∑ m : Fin 3, bkRotMatrix k a m * bkRotMatrix k b m := by
    rw [← Finset.mul_sum]; ring
  rw [← hreal, ← hre]
  split_ifs <;> simp

theorem bkRotMatrix_orthog (k : bkRayleighCompactSubgroup) (a b : Fin 3) :
    ∑ j : Fin 3, bkRotMatrix k j a * bkRotMatrix k j b = if a = b then 1 else 0 := by
  have h : ∑ j : Fin 3, bkRotMatrix k j a * bkRotMatrix k j b =
      ∑ j : Fin 3, bkRotMatrix k⁻¹ a j * bkRotMatrix k⁻¹ b j :=
    Finset.sum_congr rfl fun j _ => by rw [bkRotMatrix_transpose k j a, bkRotMatrix_transpose k j b]
  rw [h, bkRotMatrix_row_dot]

theorem bkRotMatrix_row_sq (k : bkRayleighCompactSubgroup) (j : Fin 3) :
    ∑ m : Fin 3, (bkRotMatrix k j m)^2 = 1 := by
  simpa [sq] using bkRotMatrix_row_dot k j j

/-- Unit-speed hyperbolic geodesic in `H³` starting at `(0, 1)` in direction `v ∈ S²`. -/
def bkUnitCurve (v : Fin 3 → ℝ) (t : ℝ) : BKH3Coordinates :=
  let d : ℝ := Real.cosh t - v 2 * Real.sinh t
  ((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) / (d : ℂ),
    1 / d)

private theorem bkUnitCurve_denom_pos {v : Fin 3 → ℝ} (hv : ∑ m : Fin 3, (v m)^2 = 1) (t : ℝ) :
    0 < Real.cosh t - v 2 * Real.sinh t := by
  have hv2 : (v 2)^2 ≤ 1 := by
    have h01 : 0 ≤ (v 0)^2 + (v 1)^2 := by positivity
    rw [Fin.sum_univ_three] at hv
    linarith
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  have hid : (Real.cosh t)^2 - (Real.sinh t)^2 = 1 := Real.cosh_sq_sub_sinh_sq t
  by_contra! hle
  have hsq : (Real.cosh t)^2 ≤ (v 2 * Real.sinh t)^2 := by
    nlinarith [sq_nonneg (Real.cosh t - v 2 * Real.sinh t)]
  have hsq2 : (v 2 * Real.sinh t)^2 ≤ (Real.sinh t)^2 := by
    calc
      (v 2 * Real.sinh t)^2 = (v 2)^2 * (Real.sinh t)^2 := by ring
      _ ≤ 1 * (Real.sinh t)^2 := mul_le_mul_of_nonneg_right hv2 (sq_nonneg _)
      _ = (Real.sinh t)^2 := one_mul _
  linarith

theorem bkUnitCurve_mem {v : Fin 3 → ℝ} (hv : ∑ m : Fin 3, (v m)^2 = 1) (t : ℝ) :
    bkUnitCurve v t ∈ bkH3 :=
  div_pos zero_lt_one (bkUnitCurve_denom_pos hv t)

theorem bkUnitCurve_h3Chart {v : Fin 3 → ℝ} (hv : ∑ m : Fin 3, (v m)^2 = 1) (t : ℝ) :
    h3Chart (bkUnitCurve v t) =
      ((Real.cosh t : ℝ) : ℂ) • (1 : BisectorMatrix) +
        ∑ m : Fin 3, ((v m * Real.sinh t : ℝ) : ℂ) • bkPauli m := by
  let d : ℝ := Real.cosh t - v 2 * Real.sinh t
  have hdpos : 0 < d := bkUnitCurve_denom_pos hv t
  have hdne : d ≠ 0 := hdpos.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdne
  have hnorm : ‖((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) /
      (d : ℂ))‖^2 = ((v 0)^2 + (v 1)^2) * (Real.sinh t)^2 / d^2 := by
    have hre : ((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) /
        (d : ℂ)).re = v 0 * Real.sinh t / d := by
      (simp [Complex.div_ofReal_re]; dsimp only [Complex.ofReal]; (expose_names; exact (div_eq_div_iff_comm d (v 0 * (Complex.sinh { re := t, im := 0 }).re) d).mp rfl))
    have him : ((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) /
        (d : ℂ)).im = v 1 * Real.sinh t / d := by
      (simp [Complex.div_ofReal_im]; dsimp only [Complex.ofReal]; (expose_names; exact (div_eq_div_iff_comm d (v 1 * (Complex.sinh { re := t, im := 0 }).re) d).mp rfl))
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hv01 : (v 0)^2 + (v 1)^2 = 1 - (v 2)^2 := by
    rw [Fin.sum_univ_three] at hv
    linarith
  have h00 : (‖(bkUnitCurve v t).1‖^2 + (bkUnitCurve v t).2^2) / (bkUnitCurve v t).2 =
      Real.cosh t + v 2 * Real.sinh t := by
    change (‖((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) /
        (d : ℂ))‖^2 + (1 / d)^2) / (1 / d) = Real.cosh t + v 2 * Real.sinh t
    rw [hnorm, hv01]
    have hcos : (Real.cosh t)^2 - (Real.sinh t)^2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hnum : (1 - (v 2)^2) * (Real.sinh t)^2 + 1 =
        (Real.cosh t - v 2 * Real.sinh t) * (Real.cosh t + v 2 * Real.sinh t) := by
      linear_combination -hcos
    calc
      (((1 - (v 2)^2) * (Real.sinh t)^2 / d^2) + (1 / d)^2) / (1 / d)
        = ((1 - (v 2)^2) * (Real.sinh t)^2 + 1) / d := by field_simp [hdne]
      _ = (d * (Real.cosh t + v 2 * Real.sinh t)) / d := by rw [hnum]
      _ = Real.cosh t + v 2 * Real.sinh t := by field_simp [hdne]
  have h01 : (h3Chart (bkUnitCurve v t)) 0 1 =
      (((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) := by
    change ((((v 0 : ℝ) : ℂ) + Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) /
        (d : ℂ)) / (((1 / d : ℝ) : ℂ)) = _
    simp only [one_div, Complex.ofReal_inv, div_inv_eq_mul]
    field_simp [hdC]
  have h00C : (h3Chart (bkUnitCurve v t)) 0 0 = ((Real.cosh t + v 2 * Real.sinh t : ℝ) : ℂ) := by
    change (((‖(bkUnitCurve v t).1‖^2 + (bkUnitCurve v t).2^2) / (bkUnitCurve v t).2 : ℝ) : ℂ) = _
    rw [h00]
  have h10 : (h3Chart (bkUnitCurve v t)) 1 0 =
      (((v 0 : ℝ) : ℂ) - Complex.I * ((v 1 : ℝ) : ℂ)) * ((Real.sinh t : ℝ) : ℂ) := by
    have hs : (h3Chart (bkUnitCurve v t)) 1 0 = star ((h3Chart (bkUnitCurve v t)) 0 1) := by
      simp [h3Chart]
    rw [hs, h01, Complex.star_def]
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h11C : (h3Chart (bkUnitCurve v t)) 1 1 = ((Real.cosh t - v 2 * Real.sinh t : ℝ) : ℂ) := by
    change (((1 / (1 / d) : ℝ) : ℂ)) = _
    have h11 : 1 / (1 / d) = Real.cosh t - v 2 * Real.sinh t := by
      field_simp [hdne]; simp [d]
    exact_mod_cast h11
  rw [Fin.sum_univ_three]
  ext a b
  fin_cases a <;> fin_cases b
  · dsimp only
    change (h3Chart (bkUnitCurve v t)) 0 0 = _
    rw [h00C]
    simp [bkPauli]
  · dsimp only
    change (h3Chart (bkUnitCurve v t)) 0 1 = _
    rw [h01]
    simp [bkPauli]
    ring
  · dsimp only
    change (h3Chart (bkUnitCurve v t)) 1 0 = _
    rw [h10]
    simp [bkPauli]
    ring
  · dsimp only
    change (h3Chart (bkUnitCurve v t)) 1 1 = _
    rw [h11C]
    simp [bkPauli]
    ring

theorem bk_compact_spinFoot_pcurve (k : bkRayleighCompactSubgroup) (j : Fin 3) (t : ℝ) :
    spinFoot (k.val * bkPCurve j t) = bkUnitCurve (bkRotMatrix k j) t := by
  have ho : ((0, 1) : BKH3Coordinates) ∈ bkH3 := show (0 : ℝ) < 1 from zero_lt_one
  have hbase : h3Chart (0, 1) = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [h3Chart, Matrix.one_apply]
  have hleft : h3Chart (spinFoot (k.val * bkPCurve j t)) =
      ((Real.cosh t : ℝ) : ℂ) • (1 : BisectorMatrix) +
        ∑ m : Fin 3, ((bkRotMatrix k j m * Real.sinh t : ℝ) : ℂ) • bkPauli m := by
    change h3Chart (bkH3Act (k.val * bkPCurve j t) (0, 1)) = _
    rw [h3Chart_action (k.val * bkPCurve j t) ho, hbase, bisectorHyperbolicAction, mul_one]
    have hcoe : ((k.val * bkPCurve j t : BKSpinGroup) : BisectorMatrix) =
        (k : BisectorMatrix) * bkPMatrix j t := rfl
    rw [hcoe, Matrix.conjTranspose_mul]
    calc
      ((k : BisectorMatrix) * bkPMatrix j t) * ((bkPMatrix j t)ᴴ * (k : BisectorMatrix)ᴴ)
        = (k : BisectorMatrix) * (bkPMatrix j t * (bkPMatrix j t)ᴴ) * (k : BisectorMatrix)ᴴ := by
          simp only [mul_assoc]
      _ = (k : BisectorMatrix) * (((Real.cosh t : ℝ) : ℂ) • (1 : BisectorMatrix) +
            ((Real.sinh t : ℝ) : ℂ) • bkPauli j) * (k : BisectorMatrix)ᴴ := by
          rw [bkPMatrix_mul_adjoint]
      _ = ((Real.cosh t : ℝ) : ℂ) • ((k : BisectorMatrix) * (k : BisectorMatrix)ᴴ) +
            ((Real.sinh t : ℝ) : ℂ) • ((k : BisectorMatrix) * bkPauli j * (k : BisectorMatrix)ᴴ) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
      _ = ((Real.cosh t : ℝ) : ℂ) • (1 : BisectorMatrix) +
            ((Real.sinh t : ℝ) : ℂ) • ∑ m : Fin 3, ((bkRotMatrix k j m : ℝ) : ℂ) • bkPauli m := by
          rw [bk_rayleigh_compact_mul_adjoint k, bkRotMatrix_conj_eq k j]
      _ = _ := by
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [smul_smul]
          push_cast; ring
  exact h3Chart_inj (spinFoot_mem _) (bkUnitCurve_mem (bkRotMatrix_row_sq k j) t)
    (hleft.trans (bkUnitCurve_h3Chart (bkRotMatrix_row_sq k j) t).symm)

/-- Upper-triangular element of `BKSpinGroup` mapping `(0, 1)` to `z ∈ bkH3`. -/
def bkBorelSpin (z : BKH3Coordinates) (hz : z ∈ bkH3) : BKSpinGroup :=
  ⟨!![((Real.sqrt z.2 : ℝ) : ℂ), z.1 / ((Real.sqrt z.2 : ℝ) : ℂ);
       0, ((Real.sqrt z.2 : ℝ) : ℂ)⁻¹], by
    have hr : (Real.sqrt z.2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (show 0 < z.2 from hz)).ne'
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hr]
    ring⟩

theorem bkBorelSpin_act {z : BKH3Coordinates} (hz : z ∈ bkH3) (w : BKH3Coordinates) :
    bkH3Act (bkBorelSpin z hz) w = (z.1 + z.2 * w.1, z.2 * w.2) := by
  have hy : 0 < z.2 := hz
  have hsq : Real.sqrt z.2 * Real.sqrt z.2 = z.2 := Real.mul_self_sqrt hy.le
  have hrpos : 0 < Real.sqrt z.2 := Real.sqrt_pos.mpr hy
  have hnorm : ‖((Real.sqrt z.2 : ℝ) : ℂ)⁻¹‖^2 = z.2⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hrpos.le, inv_pow, sq, hsq]
  have hd : ‖(bkBorelSpin z hz) 1 0 * w.1 + (bkBorelSpin z hz) 1 1‖^2 +
      ‖(bkBorelSpin z hz) 1 0‖^2 * w.2^2 = z.2⁻¹ := by
    have h10 : (bkBorelSpin z hz) 1 0 = 0 := rfl
    have h11 : (bkBorelSpin z hz) 1 1 = ((Real.sqrt z.2 : ℝ) : ℂ)⁻¹ := rfl
    rw [h10, h11]
    simpa using hnorm
  simp only [bkH3Act]
  rw [hd]
  refine Prod.ext ?_ ?_
  · dsimp only
    have h00 : (bkBorelSpin z hz) 0 0 = ((Real.sqrt z.2 : ℝ) : ℂ) := rfl
    have h01 : (bkBorelSpin z hz) 0 1 = z.1 / ((Real.sqrt z.2 : ℝ) : ℂ) := rfl
    have h10 : (bkBorelSpin z hz) 1 0 = 0 := rfl
    have h11 : (bkBorelSpin z hz) 1 1 = ((Real.sqrt z.2 : ℝ) : ℂ)⁻¹ := rfl
    rw [h00, h01, h10, h11]
    have hc : star ((Real.sqrt z.2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt z.2 : ℝ) : ℂ)⁻¹ := by simp
    have hsqC : ((Real.sqrt z.2 : ℝ) : ℂ) * ((Real.sqrt z.2 : ℝ) : ℂ) = (z.2 : ℂ) := by
      exact_mod_cast hsq
    have hrC : ((Real.sqrt z.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have hyC : (z.2 : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    simp only [zero_mul, zero_add, star_zero, hc, mul_zero, add_zero, Complex.ofReal_inv]
    field_simp [hrC, hyC]
    rw [sq, hsqC]
    ring
  · dsimp only
    rw [div_inv_eq_mul, mul_comm]

/-- Stabilizer factor `k ∈ SU(2)` in the Iwasawa decomposition `g = bkBorelSpin (spinFoot g) * k`. -/
def bkSpinCompactPart (g : BKSpinGroup) : bkRayleighCompactSubgroup :=
  ⟨(bkBorelSpin (spinFoot g) (spinFoot_mem g))⁻¹ * g, by
    rw [bk_rayleigh_compact_iff_foot_one]
    have hact := congrArg (spinFoot) (mul_inv_cancel_left (bkBorelSpin (spinFoot g) (spinFoot_mem g)) g)
    rw [spinFoot_mul, bkBorelSpin_act (spinFoot_mem g)] at hact
    have hy : (spinFoot g).2 ≠ 0 := (show 0 < (spinFoot g).2 from spinFoot_mem g).ne'
    have hyC : ((spinFoot g).2 : ℂ) ≠ 0 := by exact_mod_cast hy
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst hact
      dsimp at h1
      have h2 : ((spinFoot g).2 : ℂ) * (spinFoot ((bkBorelSpin (spinFoot g) (spinFoot_mem g))⁻¹ * g)).1 = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left hyC
    · have h1 := congrArg Prod.snd hact
      dsimp at h1
      have h2 : (spinFoot g).2 * (spinFoot ((bkBorelSpin (spinFoot g) (spinFoot_mem g))⁻¹ * g)).2 =
          (spinFoot g).2 * 1 := by linarith
      exact mul_left_cancel₀ hy h2⟩

theorem bk_spinFoot_pcurve (g : BKSpinGroup) (j : Fin 3) (t : ℝ) :
    spinFoot (g * bkPCurve j t) =
      ((spinFoot g).1 + (spinFoot g).2 * (bkUnitCurve (bkRotMatrix (bkSpinCompactPart g) j) t).1,
        (spinFoot g).2 * (bkUnitCurve (bkRotMatrix (bkSpinCompactPart g) j) t).2) := by
  let b := bkBorelSpin (spinFoot g) (spinFoot_mem g)
  let k := bkSpinCompactPart g
  have hmul : g = b * k.val := by
    simp only [b, k, bkSpinCompactPart, mul_inv_cancel_left]
  calc
    spinFoot (g * bkPCurve j t)
      = spinFoot (b * (k.val * bkPCurve j t)) := by rw [hmul, mul_assoc]
    _ = bkH3Act b (spinFoot (k.val * bkPCurve j t)) := spinFoot_mul b (k.val * bkPCurve j t)
    _ = _ := by rw [bk_compact_spinFoot_pcurve k j t, bkBorelSpin_act (spinFoot_mem g)]

private def bkUnitCurveGamma (z : BKH3Coordinates) (v : Fin 3 → ℝ) (t : ℝ) : BKH3Coordinates :=
  (z.1 + z.2 * (bkUnitCurve v t).1, z.2 * (bkUnitCurve v t).2)

private theorem bkUnitCurveGamma_mem {z : BKH3Coordinates} (hz : z ∈ bkH3)
    {v : Fin 3 → ℝ} (hv : ∑ m : Fin 3, (v m)^2 = 1) (t : ℝ) :
    bkUnitCurveGamma z v t ∈ bkH3 :=
  show 0 < z.2 * (bkUnitCurve v t).2 from mul_pos hz (bkUnitCurve_mem hv t)

private theorem bkUnitCurveGamma_deriv (z : BKH3Coordinates)
    {v : Fin 3 → ℝ} (hv : ∑ m : Fin 3, (v m)^2 = 1) (t : ℝ) :
    let d := Real.cosh t - v 2 * Real.sinh t
    HasDerivAt (bkUnitCurveGamma z v)
      ((z.2 * v 0 / d^2) • bkH3Basis 0 + (z.2 * v 1 / d^2) • bkH3Basis 1 +
        (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d^2) • bkH3Basis 2) t := by
  let d : ℝ → ℝ := fun τ => Real.cosh τ - v 2 * Real.sinh τ
  have hd_pos (τ : ℝ) : 0 < d τ := bkUnitCurve_denom_pos hv τ
  have hd_ne (τ : ℝ) : d τ ≠ 0 := (hd_pos τ).ne'
  have hd_deriv : HasDerivAt d (Real.sinh t - v 2 * Real.cosh t) t :=
    (Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).const_mul (v 2))
  have hq : HasDerivAt (fun τ => Real.sinh τ / d τ) (1 / d t ^ 2) t := by
    have hdiv := (Real.hasDerivAt_sinh t).div hd_deriv (hd_ne t)
    have hval : (Real.cosh t * d t - Real.sinh t * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2 =
        1 / d t ^ 2 := by
      congr 1
      have hcos : (Real.cosh t)^2 - (Real.sinh t)^2 = 1 := Real.cosh_sq_sub_sinh_sq t
      dsimp [d]
      linear_combination hcos
    rw [hval] at hdiv
    exact hdiv
  have hp : HasDerivAt (fun τ => 1 / d τ) (-(Real.sinh t - v 2 * Real.cosh t) / d t ^ 2) t := by
    have hdiv := (hasDerivAt_const t (1 : ℝ)).div hd_deriv (hd_ne t)
    convert hdiv using 1
    ring
  have hre : HasDerivAt (fun τ => (bkUnitCurveGamma z v τ).1.re)
      (z.2 * v 0 / d t ^ 2) t := by
    have heq : (fun τ => (bkUnitCurveGamma z v τ).1.re) =
        fun τ => z.1.re + (z.2 * v 0) * (Real.sinh τ / d τ) := by
      ext τ
      simp only [bkUnitCurveGamma, bkUnitCurve, d, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    convert ((hq.const_mul (z.2 * v 0)).const_add z.1.re) using 1
    ring
  have him : HasDerivAt (fun τ => (bkUnitCurveGamma z v τ).1.im)
      (z.2 * v 1 / d t ^ 2) t := by
    have heq : (fun τ => (bkUnitCurveGamma z v τ).1.im) =
        fun τ => z.1.im + (z.2 * v 1) * (Real.sinh τ / d τ) := by
      ext τ
      simp only [bkUnitCurveGamma, bkUnitCurve, d, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.mul_re]
      ring
    rw [heq]
    convert ((hq.const_mul (z.2 * v 1)).const_add z.1.im) using 1
    ring
  have h1 : HasDerivAt (fun τ => (bkUnitCurveGamma z v τ).1)
      (Complex.equivRealProdCLM.symm (z.2 * v 0 / d t ^ 2, z.2 * v 1 / d t ^ 2)) t := by
    have heq : (fun τ => (bkUnitCurveGamma z v τ).1) =
        fun τ => Complex.equivRealProdCLM.symm
          ((bkUnitCurveGamma z v τ).1.re, (bkUnitCurveGamma z v τ).1.im) := by
      ext τ; apply Complex.ext <;> simp
    rw [heq]
    exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (hre.prodMk him)
  have h2 : HasDerivAt (fun τ => (bkUnitCurveGamma z v τ).2)
      (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2) t := by
    have h2' : HasDerivAt (fun τ => z.2 * (1 / d τ))
        (z.2 * (-(Real.sinh t - v 2 * Real.cosh t) / d t ^ 2)) t := hp.const_mul z.2
    have hval : z.2 * (-(Real.sinh t - v 2 * Real.cosh t) / d t ^ 2) =
        -(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2 := by ring
    rw [hval] at h2'
    exact h2'
  have hvec : (Complex.equivRealProdCLM.symm (z.2 * v 0 / d t ^ 2, z.2 * v 1 / d t ^ 2),
      -(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2) =
      (z.2 * v 0 / d t ^ 2) • bkH3Basis 0 + (z.2 * v 1 / d t ^ 2) • bkH3Basis 1 +
        (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2) • bkH3Basis 2 := by
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;>
        simp [bkH3Basis, -Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_div]
    · simp [bkH3Basis]
  have h12 : HasDerivAt (bkUnitCurveGamma z v)
      (Complex.equivRealProdCLM.symm (z.2 * v 0 / d t ^ 2, z.2 * v 1 / d t ^ 2),
        -(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d t ^ 2) t := h1.prodMk h2
  dsimp only
  rw [← hvec]
  exact h12

private theorem bkUnitCurveGamma_coeff0_deriv
    {v : Fin 3 → ℝ} (_hv : ∑ m : Fin 3, (v m)^2 = 1) (c : ℝ) :
    HasDerivAt (fun t => c / (Real.cosh t - v 2 * Real.sinh t)^2) (2 * c * v 2) 0 := by
  let d : ℝ → ℝ := fun τ => Real.cosh τ - v 2 * Real.sinh τ
  have hd0 : d 0 = 1 := by simp [d]
  have hd_deriv : HasDerivAt d (-v 2) 0 := by
    have h := (Real.hasDerivAt_cosh 0).sub ((Real.hasDerivAt_sinh 0).const_mul (v 2))
    have hv' : Real.sinh 0 - v 2 * Real.cosh 0 = -v 2 := by simp
    rw [hv'] at h
    exact h
  have hsq : HasDerivAt (fun τ => d τ * d τ) (-2 * v 2) 0 := by
    convert (hd_deriv.mul hd_deriv) using 1
    rw [hd0]; ring
  have hdiv := (hasDerivAt_const (0 : ℝ) c).div hsq (by simp [d])
  convert hdiv using 1
  · funext t; simp [d, sq]
  · rw [hd0]; ring

private theorem bkUnitCurveGamma_coeff2_deriv (z : BKH3Coordinates)
    {v : Fin 3 → ℝ} (_hv : ∑ m : Fin 3, (v m)^2 = 1) :
    HasDerivAt (fun t => -(z.2 * (Real.sinh t - v 2 * Real.cosh t)) /
      (Real.cosh t - v 2 * Real.sinh t)^2) (z.2 * (2 * (v 2)^2 - 1)) 0 := by
  let d : ℝ → ℝ := fun τ => Real.cosh τ - v 2 * Real.sinh τ
  have hd0 : d 0 = 1 := by simp [d]
  have hd_deriv : HasDerivAt d (-v 2) 0 := by
    have h := (Real.hasDerivAt_cosh 0).sub ((Real.hasDerivAt_sinh 0).const_mul (v 2))
    have hv' : Real.sinh 0 - v 2 * Real.cosh 0 = -v 2 := by simp
    rw [hv'] at h
    exact h
  have hsq : HasDerivAt (fun τ => d τ * d τ) (-2 * v 2) 0 := by
    convert (hd_deriv.mul hd_deriv) using 1
    rw [hd0]; ring
  have hnum : HasDerivAt (fun τ => -(z.2 * (Real.sinh τ - v 2 * Real.cosh τ))) (-z.2) 0 := by
    have hd1 : HasDerivAt (fun τ => Real.sinh τ - v 2 * Real.cosh τ) 1 0 := by
      have h := (Real.hasDerivAt_sinh 0).sub ((Real.hasDerivAt_cosh 0).const_mul (v 2))
      have hv' : Real.cosh 0 - v 2 * Real.sinh 0 = 1 := by simp
      rw [hv'] at h
      exact h
    convert (hd1.const_mul z.2).neg using 1
    ring
  have hdiv := hnum.div hsq (by simp [d])
  convert hdiv using 1
  · funext t; simp [d, sq]
  · rw [hd0]; simp; ring

theorem bk_pcurve_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : BKH3Coordinates → E} (hf : ContDiffOn ℝ ∞ f bkH3)
    (g : BKSpinGroup) (j : Fin 3) :
    HasDerivAt (fun t => f (spinFoot (g * bkPCurve j t)))
      ((spinFoot g).2 • ∑ m : Fin 3, (bkRotMatrix (bkSpinCompactPart g) j m) •
        fderiv ℝ f (spinFoot g) (bkH3Basis m)) 0 := by
  let z := spinFoot g
  have hz : z ∈ bkH3 := spinFoot_mem g
  let v := bkRotMatrix (bkSpinCompactPart g) j
  have hv : ∑ m : Fin 3, (v m)^2 = 1 := bkRotMatrix_row_sq (bkSpinCompactPart g) j
  have hfn : (fun t => f (spinFoot (g * bkPCurve j t))) = fun t => f (bkUnitCurveGamma z v t) := by
    ext t; exact congrArg f (bk_spinFoot_pcurve g j t)
  rw [hfn]
  have hg0 : bkUnitCurveGamma z v 0 = z := by
    ext <;> simp [bkUnitCurveGamma, bkUnitCurve]
  have hf_diff : DifferentiableAt ℝ f (bkUnitCurveGamma z v 0) := by
    rw [hg0]
    exact (hf.contDiffAt (h3_open_cartan.mem_nhds hz)).differentiableAt (by simp)
  have hdγ := bkUnitCurveGamma_deriv z hv 0
  have hd_comp := hf_diff.hasFDerivAt.comp_hasDerivAt 0 hdγ
  have hval : (fderiv ℝ f (bkUnitCurveGamma z v 0))
      ((z.2 * v 0 / (Real.cosh 0 - v 2 * Real.sinh 0) ^ 2) • bkH3Basis 0 +
        (z.2 * v 1 / (Real.cosh 0 - v 2 * Real.sinh 0) ^ 2) • bkH3Basis 1 +
        (-(z.2 * (Real.sinh 0 - v 2 * Real.cosh 0)) / (Real.cosh 0 - v 2 * Real.sinh 0) ^ 2) •
          bkH3Basis 2) =
      z.2 • ∑ m : Fin 3, v m • fderiv ℝ f z (bkH3Basis m) := by
    rw [hg0]
    have hd0 : Real.cosh 0 - v 2 * Real.sinh 0 = 1 := by simp
    have hs0 : -(z.2 * (Real.sinh 0 - v 2 * Real.cosh 0)) = z.2 * v 2 := by simp
    rw [hd0, hs0, one_pow, div_one, div_one, div_one, Fin.sum_univ_three]
    simp only [map_add, map_smul, smul_add, smul_smul]
  rw [← hval]
  exact hd_comp

theorem bk_pcurve_complex_energy {f : BKH3Coordinates → ℂ} (hf : ContDiffOn ℝ ∞ f bkH3)
    (g : BKSpinGroup) :
    ∑ j : Fin 3, Complex.normSq (deriv (fun t => f (spinFoot (g * bkPCurve j t))) 0) =
      (spinFoot g).2^3 * bkH3ComplexEnergyDensity f (spinFoot g) := by
  let z := spinFoot g
  let k := bkSpinCompactPart g
  let D : Fin 3 → ℂ := fun m => fderiv ℝ f z (bkH3Basis m)
  have hderiv (j : Fin 3) :
      deriv (fun t => f (spinFoot (g * bkPCurve j t))) 0 =
        (z.2 : ℂ) * ∑ m : Fin 3, (bkRotMatrix k j m : ℂ) * D m := by
    rw [(bk_pcurve_deriv_zero hf g j).deriv]
    simp only [D, Complex.real_smul, Finset.smul_sum]
    rw [Finset.mul_sum]
  have hmc (w : ℂ) : ((Complex.normSq w : ℝ) : ℂ) = w * starRingEnd ℂ w := by
    apply Complex.ext <;> simp [Complex.normSq_apply]
    ring
  have hy : z.2 ≠ 0 := (show 0 < z.2 from spinFoot_mem g).ne'
  have hexpand (j : Fin 3) :
      ((Complex.normSq (deriv (fun t => f (spinFoot (g * bkPCurve j t))) 0) : ℝ) : ℂ) =
        ∑ m : Fin 3, ∑ n : Fin 3,
          (z.2 : ℂ) * ((bkRotMatrix k j m : ℂ) * D m) *
            ((z.2 : ℂ) * ((bkRotMatrix k j n : ℂ) * starRingEnd ℂ (D n))) := by
    rw [hderiv, hmc, map_mul, map_sum, Complex.conj_ofReal]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hexpand]
  calc
    ∑ j : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        (z.2 : ℂ) * ((bkRotMatrix k j m : ℂ) * D m) *
          ((z.2 : ℂ) * ((bkRotMatrix k j n : ℂ) * starRingEnd ℂ (D n)))
      = (z.2 : ℂ)^2 * ∑ m : Fin 3, ∑ n : Fin 3,
          (D m * starRingEnd ℂ (D n)) *
            ((∑ j : Fin 3, bkRotMatrix k j m * bkRotMatrix k j n : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        have hswap1 : ∑ j : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
              (z.2 : ℂ) * ((bkRotMatrix k j m : ℂ) * D m) *
                ((z.2 : ℂ) * ((bkRotMatrix k j n : ℂ) * starRingEnd ℂ (D n)))
            = ∑ m : Fin 3, ∑ n : Fin 3, ∑ j : Fin 3,
              (z.2 : ℂ) * ((bkRotMatrix k j m : ℂ) * D m) *
                ((z.2 : ℂ) * ((bkRotMatrix k j n : ℂ) * starRingEnd ℂ (D n))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
        rw [hswap1]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = (z.2 : ℂ)^2 * ∑ m : Fin 3, D m * starRingEnd ℂ (D m) := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_eq_single m]
        · rw [bkRotMatrix_orthog, ite_eq_left rfl]; simp
        · intro n _ hnm
          rw [bkRotMatrix_orthog, ite_eq_right hnm.symm]; simp
        · intro hm; exact absurd (Finset.mem_univ m) hm
    _ = ((z.2 : ℂ)^3 * (((∑ m : Fin 3, ((Complex.normSq (D m) : ℝ) : ℂ)) / (z.2 : ℂ)))) := by
        have hsum : ∑ m : Fin 3, D m * starRingEnd ℂ (D m) =
            ∑ m : Fin 3, ((Complex.normSq (D m) : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun m _ => (hmc (D m)).symm
        rw [hsum]
        have hyC : (z.2 : ℂ) ≠ 0 := by exact_mod_cast hy
        field_simp [hyC]
    _ = ((z.2 : ℂ)^3 * ((bkH3ComplexEnergyDensity f z : ℝ) : ℂ)) := by
        congr 1
        simp only [bkH3ComplexEnergyDensity, D]
        push_cast; rfl

theorem bk_pcurve_laplace {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3)
    (g : BKSpinGroup) :
    ∑ j : Fin 3, deriv (fun t => deriv (fun τ => f (spinFoot (g * bkPCurve j (t + τ)))) 0) 0 =
      - bkH3Laplace f (spinFoot g) := by
  let z := spinFoot g
  have hz : z ∈ bkH3 := spinFoot_mem g
  let k := bkSpinCompactPart g
  have hpart_smooth (a : Fin 3) : ContDiffOn ℝ ∞ (bkH3Partial a f) bkH3 := by
    intro w hw
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) w :=
      (hf.contDiffAt (h3_open_cartan.mem_nhds hw)).fderiv_right (by simp)
    exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt
  have hinner (j : Fin 3) (t : ℝ) :
      deriv (fun τ => f (spinFoot (g * bkPCurve j (t + τ)))) 0 =
        let v := bkRotMatrix k j
        let d := Real.cosh t - v 2 * Real.sinh t
        let γt := bkUnitCurveGamma z v t
        bkH3Partial 0 f γt * (z.2 * v 0 / d^2) +
          bkH3Partial 1 f γt * (z.2 * v 1 / d^2) +
          bkH3Partial 2 f γt * (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d^2) := by
    let v := bkRotMatrix k j
    have hv : ∑ m : Fin 3, (v m)^2 = 1 := bkRotMatrix_row_sq k j
    have hfn : (fun τ => f (spinFoot (g * bkPCurve j (t + τ)))) =
        fun τ => f (bkUnitCurveGamma z v (t + τ)) := by
      ext τ; exact congrArg f (bk_spinFoot_pcurve g j (t + τ))
    rw [hfn]
    have hγ : HasDerivAt (fun τ => bkUnitCurveGamma z v (t + τ))
        ((z.2 * v 0 / (Real.cosh t - v 2 * Real.sinh t)^2) • bkH3Basis 0 +
          (z.2 * v 1 / (Real.cosh t - v 2 * Real.sinh t)^2) • bkH3Basis 1 +
          (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / (Real.cosh t - v 2 * Real.sinh t)^2) •
            bkH3Basis 2) 0 := by
      have hshift : HasDerivAt (fun τ : ℝ => t + τ) 1 0 := by
        simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add t
      have hγt : HasDerivAt (bkUnitCurveGamma z v)
          ((z.2 * v 0 / (Real.cosh t - v 2 * Real.sinh t)^2) • bkH3Basis 0 +
            (z.2 * v 1 / (Real.cosh t - v 2 * Real.sinh t)^2) • bkH3Basis 1 +
            (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / (Real.cosh t - v 2 * Real.sinh t)^2) •
              bkH3Basis 2) (t + 0) := by
        simpa only [add_zero] using bkUnitCurveGamma_deriv z hv t
      simpa [Function.comp_def] using hγt.scomp 0 hshift
    have hf_diff : DifferentiableAt ℝ f (bkUnitCurveGamma z v (t + 0)) := by
      rw [add_zero]
      exact (hf.contDiffAt (h3_open_cartan.mem_nhds (bkUnitCurveGamma_mem hz hv t))).differentiableAt (by simp)
    have hcomp := hf_diff.hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [add_zero] at hcomp
    change deriv (f ∘ fun τ => bkUnitCurveGamma z v (t + τ)) 0 = _
    rw [hcomp.deriv]
    simp only [map_add, map_smul, smul_eq_mul, bkH3Partial]
    ring
  have houter (j : Fin 3) :
      deriv (fun t => deriv (fun τ => f (spinFoot (g * bkPCurve j (t + τ)))) 0) 0 =
        let v := bkRotMatrix k j
        (∑ a : Fin 3, ∑ b : Fin 3,
          z.2^2 * (v b * v a) * bkH3Partial b (bkH3Partial a f) z) +
          bkH3Partial 0 f z * (2 * (z.2 * v 0) * v 2) +
          bkH3Partial 1 f z * (2 * (z.2 * v 1) * v 2) +
          bkH3Partial 2 f z * (z.2 * (2 * (v 2)^2 - 1)) := by
    let v := bkRotMatrix k j
    have hv : ∑ m : Fin 3, (v m)^2 = 1 := bkRotMatrix_row_sq k j
    have heq : (fun t => deriv (fun τ => f (spinFoot (g * bkPCurve j (t + τ)))) 0) =
        fun t =>
          let d := Real.cosh t - v 2 * Real.sinh t
          let γt := bkUnitCurveGamma z v t
          bkH3Partial 0 f γt * (z.2 * v 0 / d^2) +
            bkH3Partial 1 f γt * (z.2 * v 1 / d^2) +
            bkH3Partial 2 f γt * (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d^2) :=
      funext (hinner j)
    rw [heq]
    have hpart_deriv (a : Fin 3) :
        HasDerivAt (fun t => bkH3Partial a f (bkUnitCurveGamma z v t))
          (∑ b : Fin 3, z.2 * v b * bkH3Partial b (bkH3Partial a f) z) 0 := by
      have hfn' : (fun t => bkH3Partial a f (bkUnitCurveGamma z v t)) =
          fun t => bkH3Partial a f (spinFoot (g * bkPCurve j t)) := by
        ext t; exact (congrArg (bkH3Partial a f) (bk_spinFoot_pcurve g j t)).symm
      rw [hfn']
      convert bk_pcurve_deriv_zero (hpart_smooth a) g j using 1
      simp only [smul_eq_mul, Finset.mul_sum, bkH3Partial, z, v, k]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have h0 := (hpart_deriv 0).mul (bkUnitCurveGamma_coeff0_deriv hv (z.2 * v 0))
    have h1 := (hpart_deriv 1).mul (bkUnitCurveGamma_coeff0_deriv hv (z.2 * v 1))
    have h2 := (hpart_deriv 2).mul (bkUnitCurveGamma_coeff2_deriv z hv)
    have hsum := (h0.add h1).add h2
    have hγ0 : bkUnitCurveGamma z v 0 = z := by
      ext <;> simp [bkUnitCurveGamma, bkUnitCurve]
    have hsum' : HasDerivAt (fun t =>
        let d := Real.cosh t - v 2 * Real.sinh t
        let γt := bkUnitCurveGamma z v t
        bkH3Partial 0 f γt * (z.2 * v 0 / d^2) +
          bkH3Partial 1 f γt * (z.2 * v 1 / d^2) +
          bkH3Partial 2 f γt * (-(z.2 * (Real.sinh t - v 2 * Real.cosh t)) / d^2))
        _ 0 := hsum
    rw [hsum'.deriv]
    rw [hγ0]
    have hd0 : Real.cosh 0 - v 2 * Real.sinh 0 = 1 := by simp
    have hs0 : -(z.2 * (Real.sinh 0 - v 2 * Real.cosh 0)) = z.2 * v 2 := by simp
    rw [hd0, hs0, one_pow, div_one, div_one, div_one]
    simp only [Fin.sum_univ_three]
    ring
  simp_rw [houter]
  have hs0 : ∑ j : Fin 3, bkRotMatrix k j 0 * bkRotMatrix k j 2 = 0 := by
    rw [bkRotMatrix_orthog, ite_eq_right (by decide)]
  have hs1 : ∑ j : Fin 3, bkRotMatrix k j 1 * bkRotMatrix k j 2 = 0 := by
    rw [bkRotMatrix_orthog, ite_eq_right (by decide)]
  have hs2 : ∑ j : Fin 3, bkRotMatrix k j 2 * bkRotMatrix k j 2 = 1 := by
    rw [bkRotMatrix_orthog, ite_eq_left rfl]
  calc
    ∑ j : Fin 3, ((∑ a : Fin 3, ∑ b : Fin 3,
          z.2^2 * (bkRotMatrix k j b * bkRotMatrix k j a) * bkH3Partial b (bkH3Partial a f) z) +
          bkH3Partial 0 f z * (2 * (z.2 * bkRotMatrix k j 0) * bkRotMatrix k j 2) +
          bkH3Partial 1 f z * (2 * (z.2 * bkRotMatrix k j 1) * bkRotMatrix k j 2) +
          bkH3Partial 2 f z * (z.2 * (2 * (bkRotMatrix k j 2)^2 - 1)))
      = (∑ a : Fin 3, ∑ b : Fin 3, z.2^2 * bkH3Partial b (bkH3Partial a f) z *
            (∑ j : Fin 3, bkRotMatrix k j b * bkRotMatrix k j a)) +
          2 * z.2 * bkH3Partial 0 f z * (∑ j : Fin 3, bkRotMatrix k j 0 * bkRotMatrix k j 2) +
          2 * z.2 * bkH3Partial 1 f z * (∑ j : Fin 3, bkRotMatrix k j 1 * bkRotMatrix k j 2) +
          z.2 * bkH3Partial 2 f z * (2 * (∑ j : Fin 3, bkRotMatrix k j 2 * bkRotMatrix k j 2) - 3) := by
        simp only [Finset.sum_add_distrib]
        have hswap : (∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              z.2^2 * (bkRotMatrix k j b * bkRotMatrix k j a) * bkH3Partial b (bkH3Partial a f) z) =
            ∑ a : Fin 3, ∑ b : Fin 3, z.2^2 * bkH3Partial b (bkH3Partial a f) z *
              (∑ j : Fin 3, bkRotMatrix k j b * bkRotMatrix k j a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hswap]
        congr 1
        · congr 1
          · congr 1
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        · calc
            ∑ j : Fin 3, bkH3Partial 2 f z * (z.2 * (2 * (bkRotMatrix k j 2)^2 - 1))
              = z.2 * bkH3Partial 2 f z * (2 * (∑ j : Fin 3, bkRotMatrix k j 2 * bkRotMatrix k j 2) -
                  (∑ _j : Fin 3, (1 : ℝ))) := by
                rw [Finset.mul_sum]
                simp only [sq]
                rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
            _ = _ := by norm_num
    _ = z.2^2 * (∑ a : Fin 3, bkH3Partial a (bkH3Partial a f) z) - z.2 * bkH3Partial 2 f z := by
        rw [hs0, hs1, hs2]
        have hmain : (∑ a : Fin 3, ∑ b : Fin 3, z.2^2 * bkH3Partial b (bkH3Partial a f) z *
            (∑ j : Fin 3, bkRotMatrix k j b * bkRotMatrix k j a)) =
            z.2^2 * ∑ a : Fin 3, bkH3Partial a (bkH3Partial a f) z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · rw [bkRotMatrix_orthog, ite_eq_left rfl, mul_one]
          · intro b _ hba
            rw [bkRotMatrix_orthog, ite_eq_right hba, mul_zero]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        rw [hmain]; ring
    _ = -bkH3Laplace f z := by
        unfold bkH3Laplace
        ring

/-- Left-invariant directional derivative along `bkPCurve j`. -/
def bkLeftDeriv (j : Fin 3) (φ : BKSpinGroup → ℝ) (h : BKSpinGroup) : ℝ :=
  deriv (fun t => φ (bkPCurve j (-t) * h)) 0

private theorem bkPMatrix_neg_hasDerivAt (j : Fin 3) :
    HasDerivAt (fun t : ℝ => fun a b : Fin 2 => bkPMatrix j (-t) a b)
      (fun a b : Fin 2 => (((-1 / 2 : ℝ) : ℂ) • bkPauli j) a b) 0 := by
  have he (a b : Fin 2) :
      HasDerivAt (fun t : ℝ => bkPMatrix j (-t) a b)
        (((((-1 / 2 : ℝ) : ℂ) • bkPauli j) : BisectorMatrix) a b) 0 := by
    have hneg : HasDerivAt (fun t : ℝ => (-t) / 2) (-1 / 2) 0 := by
      have hd : HasDerivAt (fun t : ℝ => (-1 / 2 : ℝ) * t) (-1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1 / 2 : ℝ)
      have heq : (fun t : ℝ => (-1 / 2 : ℝ) * t) = fun t : ℝ => (-t) / 2 := by ext t; ring
      rwa [heq] at hd
    have hpos : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
      have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
      have heq : (fun t : ℝ => (1 / 2 : ℝ) * t) = fun t : ℝ => t / 2 := by ext t; ring
      rwa [heq] at hd
    have hcosh : HasDerivAt (fun t : ℝ => ((Real.cosh ((-t) / 2) : ℝ) : ℂ)) 0 0 := by
      have hc' : HasDerivAt (fun t : ℝ => Real.cosh ((-t) / 2)) 0 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cosh ((-0) / 2)).comp 0 hneg
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hc'
    have hsinh : HasDerivAt (fun t : ℝ => ((Real.sinh ((-t) / 2) : ℝ) : ℂ)) (-1 / 2 : ℂ) 0 := by
      have hs' : HasDerivAt (fun t : ℝ => Real.sinh ((-t) / 2)) (-1 / 2) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh ((-0) / 2)).comp 0 hneg
      have hsC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hs'
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using hsC
    have hexp_neg : HasDerivAt (fun t : ℝ => ((Real.exp ((-t) / 2) : ℝ) : ℂ)) (-1 / 2 : ℂ) 0 := by
      have he1' : HasDerivAt (fun t : ℝ => Real.exp ((-t) / 2)) (-1 / 2) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp ((-0) / 2)).comp 0 hneg
      have heC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 he1'
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using heC
    have hexp_pos : HasDerivAt (fun t : ℝ => ((Real.exp (-((-t) / 2)) : ℝ) : ℂ)) (1 / 2 : ℂ) 0 := by
      have he1' : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (1 / 2) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 / 2)).comp 0 hpos
      have heq : (fun t : ℝ => Real.exp (t / 2)) = fun t : ℝ => Real.exp (-((-t) / 2)) := by
        ext t; congr 1; ring
      rw [heq] at he1'
      have heC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 he1'
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using heC
    fin_cases j
    · fin_cases a <;> fin_cases b <;>
        simp [bkPMatrix, bkPauli, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp]
      · exact hcosh
      · exact hsinh
      · exact hsinh
      · exact hcosh
    · fin_cases a <;> fin_cases b <;>
        simp [bkPMatrix, bkPauli, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp]
      · exact hcosh
      · have hmul := hsinh.const_mul Complex.I
        have hval : Complex.I * (-1 / 2 : ℂ) = (-1 / 2 : ℂ) * Complex.I := by ring
        rw [hval] at hmul; exact hmul
      · have hmul := hsinh.const_mul (-Complex.I)
        have hfn : (fun y : ℝ => -Complex.I * ((Real.sinh ((-y) / 2) : ℝ) : ℂ)) =
            fun t => -(Complex.I * ((Real.sinh ((-t) / 2) : ℝ) : ℂ)) := by ext t; ring
        have hval : -Complex.I * (-1 / 2 : ℂ) = -((-1 / 2 : ℂ) * Complex.I) := by ring
        rw [hfn, hval] at hmul; exact hmul
      · exact hcosh
    · fin_cases a <;> fin_cases b <;>
        simp [bkPMatrix, bkPauli, -Complex.ofReal_cosh, -Complex.ofReal_sinh, -Complex.ofReal_exp]
      · exact hexp_neg
      · exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
      · exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
      · have hval : (1 / 2 : ℂ) = -(-1 / 2 : ℂ) := by ring
        rw [hval] at hexp_pos; exact hexp_pos
  rw [hasDerivAt_pi]
  intro a
  rw [hasDerivAt_pi]
  intro b
  exact he a b

theorem bkLeftDeriv_entries (j : Fin 3) (φ : BKSpinGroup → ℝ)
    (hφ : ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ g : BKSpinGroup, F (bkSpinEntries g) = φ g) :
    ∃ F' : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F' ∧
      ∀ g : BKSpinGroup, F' (bkSpinEntries g) = bkLeftDeriv j φ g := by
  obtain ⟨F, hF, heq⟩ := hφ
  let A : BisectorMatrix := ((-1 / 2 : ℝ) : ℂ) • bkPauli j
  let L₀ : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun X a b => ∑ c : Fin 2, A a c * X c b
      map_add' := fun X Y => by
        ext a b; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r X => by
        ext a b
        simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring }
  let L : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) := L₀.toContinuousLinearMap
  let F' : (Fin 2 → Fin 2 → ℂ) → ℝ := fun X => fderiv ℝ F X (L X)
  have hF' : ContDiff ℝ ∞ F' := by
    rw [contDiff_iff_contDiffAt]
    intro X
    exact (hF.contDiffAt.fderiv_right (by simp)).clm_apply L.contDiff.contDiffAt
  refine ⟨F', hF', fun g => ?_⟩
  let R₀ : (Fin 2 → Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun M a b => ∑ c : Fin 2, M a c * bkSpinEntries g c b
      map_add' := fun M N => by
        ext a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r M => by
        ext a b
        simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring }
  let R : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) := R₀.toContinuousLinearMap
  have hpath : HasDerivAt (fun t : ℝ => R (fun a b => bkPMatrix j (-t) a b)) (L (bkSpinEntries g)) 0 :=
    R.hasFDerivAt.comp_hasDerivAt 0 (bkPMatrix_neg_hasDerivAt j)
  have hR_eq (t : ℝ) : R (fun a b => bkPMatrix j (-t) a b) = bkSpinEntries (bkPCurve j (-t) * g) := by
    ext a b
    rfl
  have h0 : R (fun a b => bkPMatrix j (-0) a b) = bkSpinEntries g := by
    rw [hR_eq 0, neg_zero, bkPCurve_zero, one_mul]
  have hfn : (fun t => φ (bkPCurve j (-t) * g)) =
      fun t => F (R (fun a b => bkPMatrix j (-t) a b)) := by
    ext t
    rw [← heq (bkPCurve j (-t) * g), hR_eq t]
  have hcomp := (hF.differentiable (by simp) (bkSpinEntries g)).hasFDerivAt
  rw [← h0] at hcomp
  have hd := hcomp.comp_hasDerivAt 0 hpath
  rw [h0] at hd
  rw [bkLeftDeriv, hfn]
  change F' (bkSpinEntries g) = deriv (F ∘ fun t => R (fun a b => bkPMatrix j (-t) a b)) 0
  rw [hd.deriv]

theorem bk_left_deriv_second_sum {φH3 : BKH3Coordinates → ℝ} (hφH3 : ContDiffOn ℝ ∞ φH3 bkH3)
    {φ : BKSpinGroup → ℝ} (hfoot : ∀ g : BKSpinGroup, φ g = φH3 (spinFoot g))
    (hinv : ∀ g : BKSpinGroup, φ g⁻¹ = φ g) (h : BKSpinGroup) :
    ∑ j : Fin 3, bkLeftDeriv j (bkLeftDeriv j φ) h = - bkH3Laplace φH3 (spinFoot h⁻¹) := by
  have hshift (j : Fin 3) (t τ : ℝ) :
      φ (bkPCurve j (-τ) * (bkPCurve j (-t) * h)) = φH3 (spinFoot (h⁻¹ * bkPCurve j (t + τ))) := by
    have hmul : (bkPCurve j (-τ) * (bkPCurve j (-t) * h))⁻¹ = h⁻¹ * bkPCurve j (t + τ) := by
      calc
        (bkPCurve j (-τ) * (bkPCurve j (-t) * h))⁻¹
          = h⁻¹ * ((bkPCurve j (-t))⁻¹ * (bkPCurve j (-τ))⁻¹) := by
            simp only [mul_inv_rev, mul_assoc]
        _ = h⁻¹ * (bkPCurve j t * bkPCurve j τ) := by
            rw [← bkPCurve_neg, neg_neg, ← bkPCurve_neg, neg_neg]
        _ = h⁻¹ * bkPCurve j (t + τ) := by rw [bkPCurve_add]
    rw [← hinv, hmul, hfoot]
  have hfn (j : Fin 3) :
      (fun t => bkLeftDeriv j φ (bkPCurve j (-t) * h)) =
        fun t => deriv (fun τ => φH3 (spinFoot (h⁻¹ * bkPCurve j (t + τ)))) 0 := by
    ext t
    simp only [bkLeftDeriv]
    congr 1
    ext τ
    exact hshift j t τ
  calc
    ∑ j : Fin 3, bkLeftDeriv j (bkLeftDeriv j φ) h
      = ∑ j : Fin 3, deriv (fun t => deriv (fun τ => φH3 (spinFoot (h⁻¹ * bkPCurve j (t + τ)))) 0) 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [bkLeftDeriv, hfn j]
    _ = - bkH3Laplace φH3 (spinFoot h⁻¹) := bk_pcurve_laplace hφH3 h⁻¹

end Kontorovich.ApollonianLocalGlobal
