module
public import Kontorovich.ApollonianLocalGlobal.SpinLevelCoeff
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical InnerProductSpace

variable {μ : Measure BKSpinGroup} (K : SpinKernel μ) {q : ℕ} [NeZero q]
  {S : Subgroup bkAppendixGroup}
local instance spinRangeBorel : BorelSpace BKSpinGroup := ⟨rfl⟩


def spinSignedRange (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) (Y : ℝ) :=
  (spin_height_finite 1 (4*Y)).toFinset.filter (· ∈ spinSignedCoset S a)

theorem SpinKernel.base_eq [μ.IsHaarMeasure] (g : BKSpinGroup) :
    K.base.coefficient g = ∫ y, ⟪K.signed ⊤ 1 (y*g),K.ψ y⟫_ℂ ∂μ := by
  obtain ⟨D,E,hD,hE,_,_,_,_⟩ := K.data 1 ⊤ 1
  have hx := D.base
  have hy := E.base
  rw [hD] at hx
  rw [hE] at hy
  let w (y : BKSpinGroup) := spinPeriod 1 K.ψ (y*g)
  have hw : Measurable w := (spinPeriod_measurable 1 _ K.ψ_continuous.measurable).comp
    (measurable_mul_const g)
  obtain ⟨C,hb⟩ := K.signed_bound ⊤ 1
  have hi (k : bkAppendixH3Subgroup 1) (x : BKSpinGroup) : w (k.val*x) = w x := by
    refine Eq.trans ?_ <| (Equiv.mulRight k).tsum_eq
      (fun l : bkAppendixH3Subgroup 1 => K.ψ (l.val*(x*g)))
    apply tsum_congr
    intro l
    change K.ψ (l.val*(k.val*x*g)) = K.ψ (l.val*k.val*(x*g))
    rw [mul_assoc,mul_assoc]
  have hu : ⇑((spinRegular 1 μ).operator g K.base.x.v) =ᵐ[μ.restrict (spinDomain 1)] w := by
    refine (spinPeriod_right 1 μ K.ψ _ hx g).trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [w,spinPeriod,mul_assoc]
  have h := K.unfold_pair 1 _ K.base.y.v w hw C
    (fun x => by unfold w; rw [← K.signed_base]; exact hb _) hi hu 1 (by simpa using hy)
  simpa only [SpinSmoothPair.coefficient,w,inv_one,one_mul,K.signed_base] using h

private theorem SpinKernel.signed_effective {Y ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (hK : K.B = spinSmallBall (ξ/128)) {a : bkAppendixGroup}
    {u : spinSignedCoset S a} {y g : BKSpinGroup} (hg : bisectorFrobeniusSq g < 2*Y)
    (hy : K.ψ y ≠ 0) (hx : K.ψ (u.val⁻¹*(y*g)) ≠ 0) :
    bisectorFrobeniusSq u.val < 4*Y := by
  have hp (x) (h : K.ψ x ≠ 0) : x ∈ spinSmallBall (ξ/128) := hK ▸
    K.support x (Complex.ofReal_ne_zero.mp h)
  have hr : 0 ≤ ξ/128 := by positivity
  have hh := spin_translate_sq_le hr (hp y hy) (spinSmallBall_inv hr (hp _ hx)) g
  rw [mul_inv_rev,inv_inv,mul_inv_cancel_left] at hh
  have hf := spin_radius_factor hξ.le (by linarith)
  have hc := (mul_le_mul_of_nonneg_right (hf.trans (show 1+ξ ≤ 2 by linarith))
    (bisectorFrobeniusSq_pos g).le)
  exact (hh.trans hc).trans_lt (by linarith)

theorem SpinKernel.signed_finite {Y ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (hK : K.B = spinSmallBall (ξ/128)) (a : bkAppendixGroup)
    {y g : BKSpinGroup} (hg : bisectorFrobeniusSq g < 2*Y) :
    ⟪K.signed S a (y*g),K.ψ y⟫_ℂ =
      ∑ u ∈ spinSignedRange S a Y, K.ψ y * K.ψ (u⁻¹*(y*g)) := by
  by_cases hy : K.ψ y = 0
  · simp [hy]
  have he : K.signed S a (y*g) =
      ∑ u ∈ spinSignedRange S a Y, K.ψ (u⁻¹*(y*g)) := by
    unfold SpinKernel.signed
    rw [tsum_subtype (spinSignedCoset S a) (fun u => K.ψ (u⁻¹*(y*g)))]
    rw [tsum_eq_sum (s := spinSignedRange S a Y)]
    · refine Finset.sum_congr rfl fun u hu => Set.indicator_of_mem (Finset.mem_filter.mp hu).2 _
    intro u hu
    by_cases h : u ∈ spinSignedCoset S a
    · rw [Set.indicator_of_mem h]
      by_contra hn
      exact hu (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨spin_signed_mem h,
        K.signed_effective hξ hξ' hK (u := ⟨u,h⟩) hg hy hn⟩,h⟩)
    exact Set.indicator_of_notMem h _
  rw [he,sum_inner]
  apply Finset.sum_congr rfl
  intro u _
  simp [RCLike.inner_apply,SpinKernel.ψ]

end Kontorovich.ApollonianLocalGlobal
