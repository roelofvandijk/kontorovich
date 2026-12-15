module

public import Kontorovich.ApollonianLocalGlobal.VarjuKernelCorrections
public import Kontorovich.ApollonianLocalGlobal.VarjuLargeGaussian

/-! The integral three-factor word and its congruence error. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix
open scoped Matrix

abbrev varjuKernelEmbed : VarjuRealSL →* BKGaussianSL2 :=
  SpecialLinearGroup.map (Int.castRingHom GaussianInt)

def varjuKernelWord (A B E : VarjuRealSL) : BKGaussianSL2 :=
  let c := bkAppendixGenerator 2
  varjuKernelEmbed A * (c * varjuKernelEmbed B * c⁻¹) *
    ((c*c) * varjuKernelEmbed E * (c⁻¹*c⁻¹))

theorem varju_kernel_pow_zero (m : ℕ) : (2 : BKGaussianResidue (2^m))^m = 0 := by
  let _ := varjuResidue_charP (2^m)
  have h := (CharP.cast_eq_zero_iff (BKGaussianResidue (2^m)) (2^m) (2^m)).mpr (dvd_refl _)
  exact (Nat.cast_pow (α := BKGaussianResidue (2^m)) 2 m).symm.trans h

theorem varju_kernel_reduce_dvd {q d : ℕ} (hd : d ∣ q) {g h : BKGaussianSL2}
    (he : bkAppendixReduction q g = bkAppendixReduction q h) :
    bkAppendixReduction d g = bkAppendixReduction d h := by
  have hh : bkGaussianLevelIdeal q ≤ bkGaussianLevelIdeal d := by
    rw [bkGaussianLevelIdeal, bkGaussianLevelIdeal, Ideal.span_singleton_le_span_singleton]
    exact map_dvd (Nat.castRingHom GaussianInt) hd
  apply SpecialLinearGroup.ext
  intro i j
  change Ideal.Quotient.mk (bkGaussianLevelIdeal d) (g i j) =
    Ideal.Quotient.mk (bkGaussianLevelIdeal d) (h i j)
  exact congrArg (Ideal.Quotient.factor hh)
    (congrArg (fun M : SpecialLinearGroup (Fin 2) (BKGaussianResidue q) => M i j) he)

theorem varju_kernel_coarse_error (q d : ℕ) (g h : BKGaussianSL2)
    (he : bkAppendixReduction d g = bkAppendixReduction d h) :
    ∃ X : VarjuMat (BKGaussianResidue q), (bkAppendixReduction q g).val =
      (bkAppendixReduction q h).val + (d : BKGaussianResidue q) • X := by
  have hc (i j : Fin 2) : ∃ z : GaussianInt, g i j - h i j = (d : GaussianInt)*z := by
    have hh := congrArg (fun M : SpecialLinearGroup (Fin 2) (BKGaussianResidue d) => M i j) he
    change Ideal.Quotient.mk (bkGaussianLevelIdeal d) (g i j) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal d) (h i j) at hh
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hh)
  choose X hX using hc
  let φ := Ideal.Quotient.mk (bkGaussianLevelIdeal q)
  refine ⟨fun i j => φ (X i j), ?_⟩
  ext i j
  have hh := congrArg φ (hX i j)
  rw [map_sub, map_mul, map_natCast] at hh
  change φ (g i j) = φ (h i j) + (d : BKGaussianResidue q) * φ (X i j)
  rw [← hh]
  abel

theorem varju_kernel_real_coeffs (q : ℕ) (x : BKGaussianResidue q) :
    ∃ a α : ℤ, x = (a : BKGaussianResidue q) + varjuGaussianI q * (α : BKGaussianResidue q) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := bkGaussianLevelIdeal q) x
  have hz : z = (z.re : GaussianInt) + (⟨0, 1⟩ : GaussianInt) * (z.im : GaussianInt) := by
    ext <;> simp
  exact ⟨z.re, z.im, by
    simpa only [map_add, map_mul, map_intCast, varjuGaussianI] using
      congrArg (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) hz⟩

theorem varju_kernel_embed_matrix (q : ℕ) (A : VarjuRealSL) :
    (bkAppendixReduction q (varjuKernelEmbed A)).val = varjuIntMatrix q A.val := by
  ext i j
  change Ideal.Quotient.mk (bkGaussianLevelIdeal q) ((A i j : ℤ) : GaussianInt) =
    ((A i j : ℤ) : BKGaussianResidue q)
  exact map_intCast _ _

theorem varju_kernel_word_matrix (q : ℕ) (A B E : VarjuRealSL) :
    (bkAppendixReduction q (varjuKernelWord A B E)).val =
      dyadicConjugateWord (dyadicConjugator (varjuGaussianI q))
        (dyadicInverseConjugator (varjuGaussianI q))
        (varjuIntMatrix q A.val) (varjuIntMatrix q B.val) (varjuIntMatrix q E.val) := by
  let c := bkAppendixReduction q (bkAppendixGenerator 2)
  have hc : c.val = dyadicConjugator (varjuGaussianI q) := by
    dsimp [c]
    rw [varju_gaussian_generator_two]
    rfl
  have hd : (c⁻¹).val = dyadicInverseConjugator (varjuGaussianI q) := by
    rw [SpecialLinearGroup.SL2_inv_expl]
    change !![c.val 1 1, -c.val 0 1; -c.val 1 0, c.val 0 0] = _
    rw [hc]
    rfl
  simp only [varjuKernelWord, map_mul, map_inv, SpecialLinearGroup.coe_mul,
    varju_kernel_embed_matrix, dyadicConjugateWord]
  change varjuIntMatrix q A.val * (c.val * varjuIntMatrix q B.val * (c⁻¹).val) *
    ((c.val*c.val) * varjuIntMatrix q E.val * ((c⁻¹).val*(c⁻¹).val)) = _
  rw [hc, hd]

end Kontorovich.ApollonianLocalGlobal
