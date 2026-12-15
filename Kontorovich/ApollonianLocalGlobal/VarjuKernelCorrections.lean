module

public import Kontorovich.ApollonianLocalGlobal.DyadicLift
public import Kontorovich.ApollonianLocalGlobal.VarjuModels
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Integral determinant-one representatives of dyadic tangent corrections. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix
open scoped Matrix

abbrev VarjuMat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def varjuIntMatrix (q : ℕ) : VarjuMat ℤ →+* VarjuMat (BKGaussianResidue q) :=
  (Int.castRingHom (BKGaussianResidue q)).mapMatrix

private theorem varju_kernel_intMatrix_smul (q : ℕ) (d : ℤ) (A : VarjuMat ℤ) :
    varjuIntMatrix q (d • A) = (d : BKGaussianResidue q) • varjuIntMatrix q A := by
  ext i j
  change (((d * A i j : ℤ) : BKGaussianResidue q)) =
    (d : BKGaussianResidue q) * (A i j : BKGaussianResidue q)
  exact Int.cast_mul _ _

private theorem varju_kernel_integral_near_mul (A B : VarjuMat ℤ)
    (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B) :
    dyadicNearIdentity (A * B) := by
  obtain ⟨U, rfl⟩ := hA
  obtain ⟨V, rfl⟩ := hB
  refine ⟨U + V + (16 : ℤ) • (U * V), ?_⟩
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_add]
  abel

theorem varju_kernel_intMatrix_near (q : ℕ) (A : VarjuMat ℤ)
    (hA : dyadicNearIdentity A) : dyadicNearIdentity (varjuIntMatrix q A) := by
  obtain ⟨U, rfl⟩ := hA
  refine ⟨varjuIntMatrix q U, ?_⟩
  rw [map_add, map_one]
  congr 1
  ext i j
  change (((16 : ℤ) * U i j : ℤ) : BKGaussianResidue q) =
    (16 : BKGaussianResidue q) * (U i j : BKGaussianResidue q)
  push_cast
  rfl

/-- Real integral determinant-one factors automatically belong to the first
signed congruence group when they are the identity modulo sixteen. -/
theorem varju_kernel_near_mem_real (A : VarjuRealSL) (hA : dyadicNearIdentity A.val) :
    A ∈ varjuRealGenerated := by
  rw [varjuRealGenerated_eq_congruence]
  change (4 : ℤ) ∣ A 0 1
  obtain ⟨U, hU⟩ := hA
  have he := congrArg (fun M : VarjuMat ℤ => M 0 1) hU
  have h01 : ((1 : VarjuMat ℤ) + (16 : ℤ) • U) 0 1 = 16 * U 0 1 := by
    change 0 + 16 * U 0 1 = 16 * U 0 1
    exact zero_add _
  rw [he, h01]
  exact dvd_mul_of_dvd_left (by decide : (4 : ℤ) ∣ 16) (U 0 1)

/-- For square-zero correction scale, a trace-free correction is the reduction
of a product of integral transvections. The lift keeps the modulo-16 invariant. -/
private theorem varju_kernel_correction (q : ℕ) (d a b c : ℤ)
    (h16 : (16 : ℤ) ∣ d) (hd : (d : BKGaussianResidue q)^2 = 0) :
    ∃ C : VarjuRealSL, dyadicNearIdentity C.val ∧
      varjuIntMatrix q C.val = 1 + (d : BKGaussianResidue q) •
        (!![(a : BKGaussianResidue q), b; c, -(a : BKGaussianResidue q)] : VarjuMat (BKGaussianResidue q)) := by
  let P : VarjuMat ℤ := !![0,a+b;0,0]
  let Q : VarjuMat ℤ := !![0,0;c-a,0]
  let S : VarjuMat ℤ := !![a,-a;a,-a]
  let U := varjuUpper (d*(a+b))
  let V := varjuLower (d*(c-a))
  let W := varjuLower 1 * varjuUpper (-d*a) * varjuLower (-1)
  have hU : U.val = 1 + d • P := by
    rw [varjuUpper_matrix, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hV : V.val = 1 + d • Q := by
    rw [varjuLower_matrix, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hW : W.val = 1 + d • S := by
    change (varjuLower 1).val * (varjuUpper (-d*a)).val * (varjuLower (-1)).val = _
    rw [varjuLower_matrix, varjuUpper_matrix, varjuLower_matrix, Matrix.mul_fin_two,
      Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [S]; ((expose_names; exact Int.add_comm (-(d * a)) 1)))
  have hn (T : VarjuMat ℤ) : dyadicNearIdentity (1 + d • T) := by
    obtain ⟨k, rfl⟩ := h16
    exact ⟨k • T, by rw [smul_smul]⟩
  refine ⟨U*V*W, varju_kernel_integral_near_mul _ _
    (varju_kernel_integral_near_mul _ _ (hU ▸ hn P) (hV ▸ hn Q)) (hW ▸ hn S), ?_⟩
  change varjuIntMatrix q (U.val*V.val*W.val) = _
  rw [hU,hV,hW]
  simp only [map_mul, map_add, map_one, varju_kernel_intMatrix_smul]
  let R := BKGaussianResidue q
  have hpair (X Y : VarjuMat R) :
      (1 + (d : R) • X) * (1 + (d : R) • Y) = 1 + (d : R) • (X + Y) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← pow_two, hd, zero_smul, add_zero, smul_add]
    abel
  rw [hpair, hpair, ← map_add, ← map_add]
  have he : P + Q + S = !![a,b;c,-a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Q, S]
  rw [he]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Right multiplication by an exact integral correction realizes matrix
addition at the lifting precision. -/
theorem varju_kernel_correct_factor (q : ℕ) (d a b c : ℤ)
    (h16 : (16 : ℤ) ∣ d) (hd : (d : BKGaussianResidue q)^2 = 0)
    (h16d : (16 : BKGaussianResidue q) * (d : BKGaussianResidue q) = 0)
    (A : VarjuRealSL) (hA : dyadicNearIdentity A.val) :
    ∃ A' : VarjuRealSL, dyadicNearIdentity A'.val ∧
      varjuIntMatrix q A'.val = varjuIntMatrix q A.val + (d : BKGaussianResidue q) •
        (!![(a : BKGaussianResidue q), b; c, -(a : BKGaussianResidue q)] : VarjuMat (BKGaussianResidue q)) := by
  obtain ⟨C, hC, hCe⟩ := varju_kernel_correction q d a b c h16 hd
  refine ⟨A*C, varju_kernel_integral_near_mul A.val C.val hA hC, ?_⟩
  let X : VarjuMat (BKGaussianResidue q) := !![a,b;c,-(a : BKGaussianResidue q)]
  change varjuIntMatrix q (A.val * C.val) =
    varjuIntMatrix q A.val + (d : BKGaussianResidue q) • X
  rw [map_mul, hCe]
  obtain ⟨V, hV⟩ := varju_kernel_intMatrix_near q A.val hA
  rw [hV]
  change (1 + (16 : BKGaussianResidue q) • V) * (1 + (d : BKGaussianResidue q) • X) = _
  rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    h16d, zero_smul, add_zero]

end Kontorovich.ApollonianLocalGlobal
