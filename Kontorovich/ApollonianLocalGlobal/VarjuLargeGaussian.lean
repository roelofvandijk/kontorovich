module

public import Kontorovich.ApollonianLocalGlobal.VarjuLargeReal
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! The concrete Gaussian quotient in Varjú's large-prime argument. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical Matrix

/-- The rational residue map inside the Gaussian quotient. -/
noncomputable def varjuGaussianReal (q : ℕ) : ZMod q →+* BKGaussianResidue q := by
  have hq : (q : BKGaussianResidue q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (bkGaussianLevelIdeal q))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  exact ZMod.castHom ((CharP.cast_eq_zero_iff (BKGaussianResidue q) (ringChar (BKGaussianResidue q)) q).mp hq) _

/-- The class of the imaginary unit. -/
def varjuGaussianI (q : ℕ) : BKGaussianResidue q :=
  Ideal.Quotient.mk (bkGaussianLevelIdeal q) (⟨0, 1⟩ : GaussianInt)

theorem varjuGaussianI_sq (q : ℕ) : varjuGaussianI q ^ 2 = -1 := by
  have h : (⟨0, 1⟩ : GaussianInt)^2 = -1 := by decide
  simpa only [map_pow, map_neg, map_one, varjuGaussianI] using
    congrArg (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) h

private theorem varjuGaussian_span (q : ℕ) (x : BKGaussianResidue q) :
    ∃ a b : ZMod q, x = varjuGaussianReal q a + varjuGaussianReal q b * varjuGaussianI q := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective (I := bkGaussianLevelIdeal q) x
  have hz : z = (z.re : GaussianInt) + (z.im : GaussianInt) * (⟨0, 1⟩ : GaussianInt) := by
    ext <;> simp
  refine ⟨(z.re : ZMod q), (z.im : ZMod q), ?_⟩
  simpa only [map_add, map_mul, map_intCast, varjuGaussianI] using
    congrArg (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) hz

theorem varju_gaussian_generator_zero (q : ℕ) :
    bkAppendixReduction q (bkAppendixGenerator 0) =
      Matrix.SpecialLinearGroup.map (varjuGaussianReal q) (varjuUpperUnipotent 4) := by
  apply Matrix.SpecialLinearGroup.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    norm_num [bkAppendixReduction, bkAppendixGenerator, bkAppendixMatrix,
      Matrix.SpecialLinearGroup.map, varjuUpperUnipotent]
  change (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) ((4 : ℕ) : GaussianInt) =
    varjuGaussianReal q ((4 : ℕ) : ZMod q)
  rw [map_natCast, map_natCast]

theorem varju_gaussian_generator_one (q : ℕ) :
    bkAppendixReduction q (bkAppendixGenerator 1) =
      Matrix.SpecialLinearGroup.map (varjuGaussianReal q) (varjuLowerUnipotent 1) := by
  apply Matrix.SpecialLinearGroup.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    norm_num [bkAppendixReduction, bkAppendixGenerator, bkAppendixMatrix,
      Matrix.SpecialLinearGroup.map, varjuLowerUnipotent]

theorem varju_gaussian_generator_two (q : ℕ) :
    bkAppendixReduction q (bkAppendixGenerator 2) =
      varjuThirdGenerator (varjuGaussianI q) (varjuGaussianI_sq q) := by
  have hp : (⟨1, 2⟩ : GaussianInt) = 1 + 2 * ⟨0, 1⟩ := by decide
  have hn : (⟨1, -2⟩ : GaussianInt) = 1 - 2 * ⟨0, 1⟩ := by decide
  have h₂ : (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) (2 : GaussianInt) = 2 := by
    exact map_natCast _ 2
  have h₄ : (Ideal.Quotient.mk (bkGaussianLevelIdeal q)) (4 : GaussianInt) = 4 := by
    exact map_natCast _ 4
  apply Matrix.SpecialLinearGroup.ext
  intro j k
  fin_cases j <;> fin_cases k <;>
    norm_num [bkAppendixReduction, bkAppendixGenerator, bkAppendixMatrix,
      Matrix.SpecialLinearGroup.map, varjuThirdGenerator, varjuGaussianI, hp, hn, h₂, h₄]

/-- The large-prime product in the concrete quotient, for the two groups
generated respectively by `(γ₁,γ₂)` and `(γ₁,γ₃)`. -/
theorem varju_gaussian_prime_power_product {p m : ℕ} [Fact p.Prime]
    (hp₅ : 5 ≤ p) (hm : 0 < m) (g : Matrix.SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m))) :
    let γ₁ := bkAppendixReduction (p^m) (bkAppendixGenerator 0)
    let γ₂ := bkAppendixReduction (p^m) (bkAppendixGenerator 1)
    let γ₃ := bkAppendixReduction (p^m) (bkAppendixGenerator 2)
    let H₁ := Subgroup.closure {γ₁, γ₂}
    let H₂ := Subgroup.closure {γ₁, γ₃}
    ∃ a : Fin (2 * 10^13) → Matrix.SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
      (∀ j, a j ∈ alternatingSubgroups (10^13) H₁ H₂ j) ∧ (List.ofFn a).prod = g := by
  dsimp only
  let q := p^m
  let _ : NeZero q := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : Finite (BKGaussianResidue q) := bkGaussianResidue_finite q
  let _ : Fintype (BKGaussianResidue q) := Fintype.ofFinite _
  refine varju_large_prime_product_of_generators hp₅ hm (varjuGaussianReal q)
    (varjuGaussianI q) (varjuGaussianI_sq q) (varjuGaussian_span q) _ _ ?_ ?_ ?_ g
  · rw [← varju_gaussian_generator_zero]
    exact Subgroup.subset_closure (by simp [q])
  · rw [← varju_gaussian_generator_one]
    exact Subgroup.subset_closure (by simp [q])
  · rw [← varju_gaussian_generator_two]
    exact Subgroup.subset_closure (by simp [q])

end Kontorovich.ApollonianLocalGlobal
