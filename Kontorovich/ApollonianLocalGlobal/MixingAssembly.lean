module

public import Kontorovich.ApollonianLocalGlobal.MixingRepTempered
import Mathlib.Tactic

/-! Kontorovich–Oh, Proposition 5.3. Apply the two estimates on orthogonal
invariant summands with the same exponent and contract both Sobolev norms. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
universe u

theorem bk_coefficient_of_summands (s₀ slack A B : ℝ) (ha : 0 < A) (hb : 0 < B)
    (hs : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s) →
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkSphericalSubspace ρ → w ∈ bkSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          A * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g)
    (hn : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkNonSphericalSubspace ρ → w ∈ bkNonSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          B * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s) →
      ∀ (v w : V) (g : BKSpinGroup),
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g := by
  refine ⟨A+B,add_pos ha hb,?_⟩
  intro V _ _ _ ρ hρ v w g hv hw
  let S := (bkSphericalSubspace ρ).subtypeL.comp (bkSphericalProj ρ)
  let T := (bkNonSphericalSubspace ρ).subtypeL.comp (bkNonSphericalProj ρ)
  have heS (k : BKSpinGroup) (x : V) : S (ρ.operator k x) = ρ.operator k (S x) :=
    congrArg Subtype.val (bkSphericalProj_equivariant ρ k x).symm
  have heT (k : BKSpinGroup) (x : V) : T (ρ.operator k x) = ρ.operator k (T x) :=
    congrArg Subtype.val (bkNonSphericalProj_equivariant ρ k x).symm
  have hS (x : V) : ‖S x‖ ≤ ‖x‖ := (bkSphericalSubspace ρ).norm_orthogonalProjectionOnto_apply_le x
  have hT (x : V) : ‖T x‖ ≤ ‖x‖ := (bkNonSphericalSubspace ρ).norm_orthogonalProjectionOnto_apply_le x
  obtain ⟨hsv,sv⟩ := bkSmooth_contraction S heS hS hv
  obtain ⟨hsw,sw⟩ := bkSmooth_contraction S heS hS hw
  obtain ⟨htv,tv⟩ := bkSmooth_contraction T heT hT hv
  obtain ⟨htw,tw⟩ := bkSmooth_contraction T heT hT hw
  have h₁ := hs ρ hρ (S v) (S w) g (bkSphericalProj ρ v).2 (bkSphericalProj ρ w).2 hsv hsw
  have h₂ := hn ρ (T v) (T w) g (bkNonSphericalProj ρ v).2 (bkNonSphericalProj ρ w).2 htv htw
  have hpos (x : V) : 0 ≤ bkSobolevTwo ρ x := by unfold bkSobolevTwo; positivity
  have hd : 0 ≤ bkMixingDecay (s₀+slack) g := Real.rpow_nonneg (bkFrobenius_pos g).le _
  rw [bkMatrixCoeff_split_spherical_nonSpherical ρ g v w]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [add_mul A B,add_mul,add_mul]
  have hv0 := hpos v
  have hw0 := hpos w
  have hs0 := hpos (S v)
  have hs1 := hpos (S w)
  have ht0 := hpos (T v)
  have ht1 := hpos (T w)
  gcongr

end Kontorovich.ApollonianLocalGlobal
