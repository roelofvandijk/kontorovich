module

public import Kontorovich.ApollonianLocalGlobal.MixingRepTempered
public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import Mathlib.Tactic

/-! Identify the compact projections and apply the regular representation bound. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
universe u

theorem bk_isotypic_eq_ktype {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (m : ℕ) (v : V) :
    bkIsotypicProj ρ m v = bkKTypeProj ρ m v := by
  rw [bkIsotypicProj_haar ρ m v bkCHHKHaar]
  have hc : Continuous (fun k : bkRayleighCompactSubgroup => (k.val : BisectorMatrix)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val
  have hd : Continuous (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ)) :=
    Complex.continuous_ofReal.comp ((Polynomial.Chebyshev.U ℝ m).continuous.comp
      (Complex.continuous_re.comp ((continuous_apply 0).comp ((continuous_apply 0).comp hc))))
  let : BorelSpace BKSpinGroup := ⟨rfl⟩
  let : CompactSpace bkRayleighCompactSubgroup := isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
  have hi : MeasureTheory.Integrable (fun k : bkRayleighCompactSubgroup => (bkSU2Char m k : ℂ) • ρ.operator k.val v) bkCHHKHaar := (hd.smul ((ρ.strong_continuous v).comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine ext_inner_right ℂ fun w => ?_
  rw [bkKTypeProj_inner, inner_smul_left, show starRingEnd ℂ ((m : ℂ) + 1) = (m : ℂ) + 1 by simp]
  congr 1
  rw [← inner_conj_symm (∫ k, (bkSU2Char m k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar) w,
    ← integral_inner hi w, ← integral_conj]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k => by
    dsimp only; rw [inner_conj_symm, inner_smul_left, Complex.conj_ofReal])

theorem bk_nonspherical_of_tempered (s₀ slack : ℝ)
    (hs : 1 < s₀) (hslack : 0 < slack) (hθ : s₀ + slack < 2)
    (htemp : ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V), bkKFixedSubspace ρ = ⊥ → BKWeaklyContainedInReg ρ) :
    ∃ B > 0, ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : BKUnitaryAction V),
      ∀ (v w : V) (g : BKSpinGroup),
        v ∈ bkNonSphericalSubspace ρ → w ∈ bkNonSphericalSubspace ρ →
        bkSmoothVector ρ v → bkSmoothVector ρ w →
        ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
          B * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay (s₀+slack) g := by
  refine bk_nonspherical_subspace_mixing_bound_of_ktype s₀ slack 2 hs hslack hθ (by norm_num) ?_
  intro V _ _ _ ρ hk m n v w g
  rw [bk_isotypic_eq_ktype,bk_isotypic_eq_ktype]
  exact bk_ktype_xi_bound_of_weaklyContainedInReg ρ (htemp ρ hk) m n v w g

end Kontorovich.ApollonianLocalGlobal
