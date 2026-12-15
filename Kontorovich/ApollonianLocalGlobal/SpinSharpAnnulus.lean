module
public import Kontorovich.ApollonianLocalGlobal.SpinSignedSum

/-! BK (5.6)–(5.10). Sharp comparison for projective annuli, uniform
over all intermediate subgroups containing the two central lifts. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped InnerProductSpace Classical

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

theorem SpinKernel.compare_test {Y ξ : ℝ} (L : SpinList Y) (hY : 0 < Y)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32) (hK : K.B = spinSmallBall (ξ/128))
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) (hs : spinMinus ∈ S)
    (f : BKSpinGroup → ℂ) (hf : Measurable f) (hn : ∀ g, ‖f g‖ ≤ spinAnnulus Y g)
    (he : ∀ g, f (-g) = f g) (W : BKSpinGroup → ℂ)
    (hw : ∀ g, W g = ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ) :
    ‖(∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then f (spinEmbed (L.lift i)) else 0) -
      ∫ g, f g * ((1/2:ℂ)*W g) ∂μ‖ ≤
      ∑ u ∈ spinSignedRange S a Y, ‖f u - K.average f u‖ := by
  rw [L.signed_sum hY S a hs f hn he,K.signed_integral hξ hξ' hK S a f hf hn W hw,
    ← mul_sub,← sum_sub_distrib,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (norm_sum_le _ _)

private theorem SpinKernel.compare_annulus {Y ξ : ℝ} (L : SpinList Y) (hY : 0 < Y)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32) (hK : K.B = spinSmallBall (ξ/128))
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) (hs : spinMinus ∈ S)
    (W : BKSpinGroup → ℂ) (hw : ∀ g, W g = ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ) :
    ‖(((L.indices.filter (fun i => a⁻¹*L.lift i ∈ S)).card:ℕ):ℂ) -
      ∫ g, (spinAnnulus Y g : ℂ) * ((1/2:ℂ)*W g) ∂μ‖ ≤ spinBoundary Y ξ := by
  have he (g : BKSpinGroup) : (spinAnnulus Y (-g) : ℂ) = (spinAnnulus Y g : ℂ) := by
    simp [spinAnnulus,bisectorFrobeniusSq]
  have hh := K.compare_test L hY hξ hξ' hK S a hs (fun g => (spinAnnulus Y g : ℂ))
    (Complex.continuous_ofReal.measurable.comp (spinAnnulus_measurable Y)) (spinAnnulus_norm Y) he W hw
  have hc : (∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then (spinAnnulus Y (spinEmbed (L.lift i)) : ℂ) else 0)
      = ((L.indices.filter (fun i => a⁻¹*L.lift i ∈ S)).card:ℂ) := by
    rw [← sum_filter]
    refine (sum_congr rfl fun i hi => ?_).trans (show (∑ _ ∈ L.indices.filter
        (fun i => a⁻¹*L.lift i ∈ S), (1:ℂ)) = _ by simp)
    exact_mod_cast L.annulus i (mem_filter.mp hi).1
  rw [hc] at hh
  let T := spinSignedRange S a Y
  have hb (l r : ℝ) : (∑ g ∈ T, if g ∈ spinLayer l r then (1:ℝ) else 0) ≤
      ((spinLayer l r).ncard:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hs : T.filter (· ∈ spinLayer l r) ⊆ (spinLayer_finite l r).toFinset :=
      fun g hg => (Set.Finite.mem_toFinset _).mpr (mem_filter.mp hg).2
    rw [Set.ncard_eq_toFinset_card _ (spinLayer_finite l r)]
    exact Nat.cast_le.mpr (card_le_card hs)
  refine hh.trans ((sum_le_sum (fun u hu => K.annulus_error hY hξ hξ' hK
    (spin_signed_mem (mem_filter.mp hu).2))).trans ?_)
  rw [sum_add_distrib]
  exact add_le_add (hb _ _) (hb _ _)

theorem SpinKernel.sharp_annulus {Y ξ : ℝ} (L : SpinList Y) (hY : 0 < Y)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32) (hK : K.B = spinSmallBall (ξ/128))
    (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (hk : (spinProject q).ker ≤ S) (hs : spinMinus ∈ S) :
    let P := K.level q S a
    let Q := K.base
    let f := fun g => (spinAnnulus Y g : ℂ)
    let F g := f g * ((1/2:ℂ)*P.coefficient g)
    let F₁ g := f g * ((1/2:ℂ)*Q.coefficient g)
    let B := L.indices.filter fun i => a⁻¹ * L.lift i ∈ S
    ‖(B.card:ℂ) - ∫ g, F g ∂μ‖ + ‖(L.indices.card:ℂ) - ∫ g, F₁ g ∂μ‖ ≤ 2*spinBoundary Y ξ := by
  have h := K.compare_annulus L hY hξ hξ' hK S a hs _ (K.level_eq hk a)
  have h' := K.compare_annulus L hY hξ hξ' hK ⊤ 1 (Subgroup.mem_top _) _ K.base_eq
  rw [Finset.filter_true_of_mem (fun i _ => Subgroup.mem_top _)] at h'
  rw [two_mul]
  exact add_le_add h h'

end Kontorovich.ApollonianLocalGlobal
