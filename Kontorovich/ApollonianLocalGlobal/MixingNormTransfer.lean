module

public import Kontorovich.ApollonianLocalGlobal.MixingResult

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
universe u

public theorem bk_nonspherical_of_norm_control (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2)
    (htemp : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), bkKFixedSubspace ρ = ⊥ → ∀ f : BKTestFun, ‖bkIntRep ρ f‖ ≤ ‖bkIntRep bkLeftReg f‖) :
    ∃ B > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkNonSphericalSubspace ρ → w ∈ bkNonSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          B * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g := by
  refine bk_nonspherical_subspace_mixing_bound_of_ktype s₀ slack 1 hs hslack hθ (by norm_num) ?_
  intro V _ _ _ ρ hk m n v w g
  rw [bk_isotypic_eq_ktype,bk_isotypic_eq_ktype]
  simpa only [one_mul] using bk_ktype_xi_bound_of_cstar_le_reg ρ (htemp ρ hk) m n v w g

end Kontorovich.ApollonianLocalGlobal
