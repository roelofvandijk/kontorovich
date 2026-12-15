module

public import Kontorovich.ApollonianLocalGlobal.MixingNormTransfer
import Kontorovich.ApollonianLocalGlobal.MixingInduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
universe u

/-- BK Theorem 4.4 with the positive exponent slack of Kontorovich–Oh,
Proposition 5.3. Their proof tensors with the complementary series at
3 − s₀ and divides by its spherical coefficient. Here we estimate the two
invariant summands separately to avoid a direct integral over the full
unitary dual. The hypothesis excludes weak containment for s in [s₀,2], including
the trivial representation. The compact-fixed cyclic part uses its spectral
measure. For the other summand, the minimal compact type supplies an
almost L² coefficient and the reduced norm estimate passes through pure
states. The constant is uniform over the representation. -/
theorem kontorovich_oh_matrix_coefficient (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ s : ℝ, s₀ ≤ s → s ≤ 2 → ¬bkWeaklyContainsSpherical ρ s) →
      ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g := by
  obtain ⟨A,hA,hS⟩ := bk_spherical_subspace_mixing_bound.{u} s₀ slack hs hslack hθ
  obtain ⟨B,hB,hN⟩ := bk_nonspherical_of_norm_control.{u} s₀ slack hs hslack hθ
    (fun ρ hk => bk_nonspherical_norm ρ hk)
  exact bk_coefficient_of_summands.{u} s₀ slack A B hA hB hS hN

/-- Use any exponent strictly above the exclusion threshold by
allocating half the gap to the positive slack of Prop. 5.3. -/
theorem bk_mixing_with_gap (s Θ : ℝ) (hs : 1 < s) (hgap : s < Θ) (hΘ : Θ < 2) :
    ∃ C > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      (∀ t : ℝ, s < t → t ≤ 2 → ¬bkWeaklyContainsSpherical ρ t) →
      ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  let s₀ := (s+Θ)/2
  let slack := Θ-s₀
  have hs₀ : 1 < s₀ := by dsimp [s₀]; linarith
  have hslack : 0 < slack := by dsimp [slack, s₀]; linarith
  have hsum : s₀ + slack = Θ := by dsimp [slack]; ring
  have hss₀ : s < s₀ := by dsimp [s₀]; linarith
  obtain ⟨C, hC, h⟩ := kontorovich_oh_matrix_coefficient.{u} s₀ slack hs₀ hslack
    (hsum ▸ hΘ)
  refine ⟨C, hC, ?_⟩
  intro V _ _ _ ρ hρ v w g hv hw
  simpa only [hsum] using h ρ (fun t ht ht₂ => hρ t (hss₀.trans_le ht) ht₂) v w g hv hw

end Kontorovich.ApollonianLocalGlobal
