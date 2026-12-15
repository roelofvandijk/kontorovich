module
public import Kontorovich.ApollonianLocalGlobal.MixingAssembly
public import Kontorovich.ApollonianLocalGlobal.MixingTransfer
public import Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift

/-! BK (4.7)–(4.8). Separate the temperedness assertion immediately
following (4.7) from the estimate of Kontorovich–Oh, Proposition 5.3. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
universe u

theorem bk_mixing_of_tempered (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2)
    (htemp : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), bkKFixedSubspace ρ = ⊥ → BKWeaklyContainedInReg ρ) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s) →
      ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g := by
  obtain ⟨A,hA,hS⟩ := bk_spherical_subspace_mixing_bound.{u} s₀ slack hs hslack hθ
  obtain ⟨B,hB,hN⟩ := bk_nonspherical_of_tempered.{u} s₀ slack hs hslack hθ htemp
  exact bk_coefficient_of_summands.{u} s₀ slack A B hA hB hS hN

end Kontorovich.ApollonianLocalGlobal
