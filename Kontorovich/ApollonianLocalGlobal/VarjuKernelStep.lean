module

public import Kontorovich.ApollonianLocalGlobal.VarjuKernelWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! One precision step of the three-factor dyadic induction. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix
open scoped Matrix

private theorem varju_kernel_near_word {R : Type*} [CommRing R] (C D A B E : VarjuMat R)
    (hCD : C * D = 1) (hA : dyadicNearIdentity A) (hB : dyadicNearIdentity B)
    (hE : dyadicNearIdentity E) :
    dyadicNearIdentity (dyadicConjugateWord C D A B E) := by
  have hmul {U V : VarjuMat R} (hU : dyadicNearIdentity U) (hV : dyadicNearIdentity V) :
      dyadicNearIdentity (U * V) := by
    obtain ⟨X,rfl⟩ := hU
    obtain ⟨Y,rfl⟩ := hV
    refine ⟨X + Y + (16 : R) • (X*Y), ?_⟩
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_add]
    abel
  have hconj {U V W : VarjuMat R} (hUV : U * V = 1) (hW : dyadicNearIdentity W) :
      dyadicNearIdentity (U * W * V) := by
    obtain ⟨X,rfl⟩ := hW
    exact ⟨U*X*V, by rw [mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, hUV]⟩
  have hCCD : (C*C)*(D*D) = 1 := by
    calc
      _ = C*(C*D)*D := by simp only [mul_assoc]
      _ = _ := by rw [hCD, mul_one, hCD]
  exact hmul (hmul hA (hconj hCD hB)) (hconj hCCD hE)

private theorem varju_kernel_tracefree_error {R : Type*} [CommRing R] (e : R) (F : VarjuMat R)
    (hF : e * F.trace = 0) :
    e • F = e • (!![F 0 0, F 0 1; F 1 0, -F 0 0] : VarjuMat R) := by
  rw [Matrix.trace_fin_two, mul_add] at hF
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  (expose_names; exact Eq.symm (neg_eq_of_add_eq_zero_right hF))

theorem varju_kernel_dyadic_step (n : ℕ) (g : BKGaussianSL2)
    (A B E : VarjuRealSL) (hA : dyadicNearIdentity A.val) (hB : dyadicNearIdentity B.val)
    (hE : dyadicNearIdentity E.val)
    (hcoarse : bkAppendixReduction (2^(n+7)) g =
      bkAppendixReduction (2^(n+7)) (varjuKernelWord A B E)) :
    ∃ A' B' E' : VarjuRealSL, dyadicNearIdentity A'.val ∧ dyadicNearIdentity B'.val ∧
      dyadicNearIdentity E'.val ∧ bkAppendixReduction (2^(n+8)) (varjuKernelWord A' B' E') =
        bkAppendixReduction (2^(n+8)) g := by
  let q := 2^(n+8)
  let R := BKGaussianResidue q
  let i := varjuGaussianI q
  let C := dyadicConjugator i
  let D := dyadicInverseConjugator i
  let A₀ := varjuIntMatrix q A.val
  let B₀ := varjuIntMatrix q B.val
  let E₀ := varjuIntMatrix q E.val
  let W := dyadicConjugateWord C D A₀ B₀ E₀
  let T := (bkAppendixReduction q g).val
  let d : ℤ := 2^(n+4)
  have hpow : (2 : R)^(n+8) = 0 := varju_kernel_pow_zero _
  have hCD : C * D = 1 := dyadicConjugator_mul_inverse i (varjuGaussianI_sq q)
  have hAn := varju_kernel_intMatrix_near q A.val hA
  have hBn := varju_kernel_intMatrix_near q B.val hB
  have hEn := varju_kernel_intMatrix_near q E.val hE
  have hAd : A₀.det = 1 := by
    change (varjuIntMatrix q A.val).det = 1
    rw [← varju_kernel_embed_matrix]
    exact (bkAppendixReduction q (varjuKernelEmbed A)).property
  have hBd : B₀.det = 1 := by
    change (varjuIntMatrix q B.val).det = 1
    rw [← varju_kernel_embed_matrix]
    exact (bkAppendixReduction q (varjuKernelEmbed B)).property
  have hEd : E₀.det = 1 := by
    change (varjuIntMatrix q E.val).det = 1
    rw [← varju_kernel_embed_matrix]
    exact (bkAppendixReduction q (varjuKernelEmbed E)).property
  have hWd : W.det = 1 := by
    change (dyadicConjugateWord (dyadicConjugator i) (dyadicInverseConjugator i) A₀ B₀ E₀).det = 1
    rw [← varju_kernel_word_matrix q A B E]
    exact (bkAppendixReduction q (varjuKernelWord A B E)).property
  have hTd : T.det = 1 := (bkAppendixReduction q g).property
  obtain ⟨F, hF⟩ := varju_kernel_coarse_error q (2^(n+7)) g (varjuKernelWord A B E) hcoarse
  rw [varju_kernel_word_matrix, Nat.cast_pow] at hF
  have he : T = W + (2 : R)^(n+7) • F := hF
  have htr := dyadic_trace_error n hpow W T F
    (varju_kernel_near_word C D A₀ B₀ E₀ hCD hAn hBn hEn) hWd hTd he
  rw [varju_kernel_tracefree_error _ _ htr] at he
  obtain ⟨a, α, ha⟩ := varju_kernel_real_coeffs q (F 0 0)
  obtain ⟨b, β, hb⟩ := varju_kernel_real_coeffs q (F 0 1)
  obtain ⟨c, γ, hc⟩ := varju_kernel_real_coeffs q (F 1 0)
  rw [ha, hb, hc] at he
  let u : ℤ := -α-β
  let x₀ : ℤ := 8*a + 4*u - 8*γ + 2*β
  let x₁ : ℤ := 8*b + 12*u + 15*β
  let x₂ : ℤ := 8*c + 4*u + 6*γ + 4*β
  let X : VarjuMat R := !![(x₀:R), x₁; x₂, -(x₀:R)]
  let Y : VarjuMat R := !![0,(4:R)*(u:R);(2:R)*(γ:R),0]
  let Z : VarjuMat R := !![0,(β:R);0,0]
  have hcast : (d : R) = (2 : R)^(n+4) := by
    simp [d, Int.cast_pow]
  have h16 : (16 : ℤ) ∣ d := by
    refine ⟨2^n, ?_⟩
    change (2 : ℤ)^(n+4) = 16*2^n
    rw [pow_add]
    norm_num [mul_comm]
  have hd16 : (16 : R)*(2 : R)^(n+4) = 0 := by
    rw [show (16:R) = 2^4 by norm_num, ← pow_add, show 4+(n+4) = n+8 by omega, hpow]
  have hd : (d : R)^2 = 0 := by
    rw [hcast, ← pow_mul, show (n+4)*2 = n+8+n by omega, pow_add, hpow, zero_mul]
  obtain ⟨A', hA', hAe⟩ := varju_kernel_correct_factor q d x₀ x₁ x₂ h16 hd
    (hcast.symm ▸ hd16) A hA
  obtain ⟨B', hB', hBe⟩ := varju_kernel_correct_factor q d 0 (4*u) (2*γ) h16 hd
    (hcast.symm ▸ hd16) B hB
  obtain ⟨E', hE', hEe⟩ := varju_kernel_correct_factor q d 0 β 0 h16 hd
    (hcast.symm ▸ hd16) E hE
  have hA'e : varjuIntMatrix q A'.val = A₀ + (2:R)^(n+4) • X := by
    simpa only [A₀,X,hcast] using hAe
  have hB'e : varjuIntMatrix q B'.val = B₀ + (2:R)^(n+4) • Y := by
    simpa only [B₀,Y,hcast,Int.cast_ofNat,Int.cast_zero,Int.cast_mul,neg_zero] using hBe
  have hE'e : varjuIntMatrix q E'.val = E₀ + (2:R)^(n+4) • Z := by
    simpa only [E₀,Z,hcast,Int.cast_zero,neg_zero] using hEe
  have hcorr := dyadic_gaussian_corrections i (varjuGaussianI_sq q) (a:R) (b:R) (c:R)
    (α:R) (β:R) (γ:R)
  have hc' : X.trace = 0 ∧ Y.trace = 0 ∧ Z.trace = 0 ∧
      X + C * Y * D + (C * C) * Z * (D * D) =
        (8 : R) • (!![(a:R)+i*(α:R), (b:R)+i*(β:R);
          (c:R)+i*(γ:R), -((a:R)+i*(α:R))] : VarjuMat R) +
        (16 : R) • (!![-i*(γ:R), i*(u:R)-2*(γ:R); -i*(γ:R), i*(γ:R)] : VarjuMat R) := by
    simpa only [X,Y,Z,C,D,x₀,x₁,x₂,u,Int.cast_ofNat,Int.cast_add,Int.cast_mul,Int.cast_sub,
      Int.cast_neg] using hcorr
  obtain ⟨hX,hY,hZ,hXYZ⟩ := hc'
  have hlinear : W + (2:R)^(n+4) • (X + C * Y * D + (C * C) * Z * (D * D)) = T := by
    rw [hXYZ, smul_add, smul_smul, smul_smul, mul_comm _ (16:R), hd16, zero_smul, add_zero]
    rw [show (8:R)=2^3 by norm_num, ← pow_add]
    exact he.symm
  have hstep := dyadic_hensel_step n hpow C D A₀ B₀ E₀ X Y Z T hCD hAn hBn hEn
    hAd hBd hEd (by rw [hX,mul_zero]) (by rw [hY,mul_zero]) (by rw [hZ,mul_zero]) hlinear
  refine ⟨A',B',E',hA',hB',hE',?_⟩
  apply Subtype.ext
  rw [varju_kernel_word_matrix, hA'e, hB'e, hE'e]
  exact hstep.2.2.2.2.2.2

end Kontorovich.ApollonianLocalGlobal
