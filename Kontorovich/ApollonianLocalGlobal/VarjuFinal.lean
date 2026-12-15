module
public import Kontorovich.ApollonianLocalGlobal.VarjuAssembly
public import Kontorovich.ApollonianLocalGlobal.VarjuFinite
public import Kontorovich.ApollonianLocalGlobal.VarjuKernel
public import Kontorovich.ApollonianLocalGlobal.VarjuThree
public import Kontorovich.ApollonianLocalGlobal.VarjuBase

/-! Varjú's Appendix A. The bounded product uses no spectral input.
Theorem A.1 uses the proved arithmetic expansion bound. Uniform decay
combines the geometric gap, spherical exclusion and matrix coefficients. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix

private theorem varju_small_products : ∀ p : ℕ, p = 2 ∨ p = 3 → ∀ m : ℕ, 0 < m →
      ∀ g ∈ bkAppendixGroup,
      ∃ a : Fin (2*10^13) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
        (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuLocalImage (p^m) 0)
          (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g := by
  intro p hp m hm g hg
  rcases hp with rfl | rfl
  · exact varju_product_of_kernel (2^m) 128 (10^13) varju_base_card_two
      (varju_kernel_dyadic_pairs m) g hg
  · exact varju_product_of_kernel (3^m) 3 (10^13) varju_base_card_three
      (varju_three_kernel_word m hm) g hg

theorem varju_lemma_A3
    (q : ℕ) [NeZero q] (y : BKAppendixQuotient q) :
    ∃ a : Fin (2*10^13) → BKAppendixQuotient q,
      (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuSignedAt q 0) (varjuSignedAt q 1) j) ∧
      (List.ofFn a).prod = y := by
  exact varju_signed_product_of_small varju_small_products q y

theorem varju_theorem_A1 :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (bkAppendixGeneratorsAt q) ε := by
  exact varju_gap_of_small varju_small_products

theorem bk_uniform_decay
    (A : BisectorCartan) (hΓ : bisectorFiniteSideDomain (bkAppendixH3Subgroup 1))
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup 1 ∧
      bisectorFrobeniusSq g < T}.Finite)
    (δ : ℝ) (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ bkH3 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D₁ φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) ∧
    ∃ Θ : ℝ, 1 < Θ ∧ Θ < δ ∧ ∃ C > 0,
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V), BKQuotientGroundComplement q D φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖@inner ℂ V _ (ρ.operator g v) w‖ ≤
            C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  exact varju_decay_of_small varju_small_products A hΓ hfinite δ hδ hδ₁ hδ₂ D₁ hD₁

end Kontorovich.ApollonianLocalGlobal
