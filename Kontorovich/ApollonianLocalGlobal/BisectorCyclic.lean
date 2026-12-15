module

public import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
public import Kontorovich.ApollonianLocalGlobal.SpinAverage
public import Kontorovich.ApollonianLocalGlobal.BisectorConcentration
import Kontorovich.ApollonianLocalGlobal.MixingRepTempered
import all Kontorovich.ApollonianLocalGlobal.SpinProjection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! The level-one cyclic projection is characterized by all its pairings
against translates of the ground state. Unfold those pairings before
passing to boundary coordinates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Classical
local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix := inferInstanceAs (SecondCountableTopology SpinEntries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix := inferInstanceAs (LocallyCompactSpace SpinEntries)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

theorem bcr_ground_pair (φ : BKH3Coordinates → ℝ) (hc : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (e : SpinLp 1 μ) (he : e ∈ spinGroundLifts 1 μ φ) (g : BKSpinGroup) :
    ⟪(spinRegular 1 μ).operator g e, K.base.x.v⟫_ℂ =
      ∫ y, K.ψ y * (φ (spinFoot (y*g)) : ℂ) ∂μ := by
  let _ := spin_right_invariant μ
  let f (y : BKSpinGroup) := (φ (spinFoot (y*g)) : ℂ)
  have hc' : Continuous f := Complex.continuous_ofReal.comp
    (hc.comp_continuous (continuous_spinFoot.comp (continuous_mul_const g)) fun y => spinFoot_mem _)
  have hinv (a : bkAppendixH3Subgroup 1) (y : BKSpinGroup) : f (a.val*y) = f y := by
    unfold f
    rw [mul_assoc,spinFoot_mul]
    exact congrArg Complex.ofReal (hi a _ (spinFoot_mem _))
  have hv : ⇑((spinRegular 1 μ).operator g e) =ᵐ[μ.restrict (spinDomain 1)] f := by
    unfold spinRegular
    rw [(spin_regular_action 1 μ).choose_spec]
    exact (spinLp_restricted 1 μ e g).symm.trans
      ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp he).restrict
  obtain ⟨D,_,hD,_,_,_,_,_⟩ := K.data 1 ⊤ 1
  have hx := D.base
  rw [hD] at hx
  have hi' : Integrable (fun y => K.ψ y * f y) μ := by
    refine (K.ψ_continuous.mul hc').integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact K.compact
    intro x h
    exact K.support x (Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul h))
  rw [MeasureTheory.L2.inner_def,← spinPeriod_integral 1 μ _ hi']
  apply integral_congr_ae
  filter_upwards [hv,hx] with x hvx hxx
  rw [hvx,hxx,RCLike.inner_apply]
  simp only [spinPeriod,hinv,tsum_mul_right]
  simp [f]

theorem bcr_ground_translate (φ : BKH3Coordinates → ℝ) (hc : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (e : SpinLp 1 μ) (he : e ∈ spinGroundLifts 1 μ φ) :
    ∃ v : SpinLp 1 μ,
      (∀ g, K.base.ground φ g = ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ) ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
        ∫ y, K.ψ y * (φ (spinFoot (y*g)) : ℂ) ∂μ) ∧
      v ∈ (⨆ g : BKSpinGroup, ℂ ∙ (spinRegular 1 μ).operator g e).topologicalClosure ∧
      bkSmoothVector (spinRegular 1 μ) v ∧
      bkSobolevTwo (spinRegular 1 μ) v ≤ bkSobolevTwo (spinRegular 1 μ) K.base.x.v := by
  let _ := spin_right_invariant μ
  let ρ := spinRegular 1 μ
  let H := spin_translate_orthogonal ρ (spinGroundLifts 1 μ φ)
  let W := H.choose
  let _ : CompleteSpace W := H.choose_spec.choose
  let v := K.base.x.v - W.starProjection K.base.x.v
  have hm := H.choose_spec.choose_spec.2
  obtain ⟨_,_,_,_,_,_,hxy,_⟩ := K.data 1 ⊤ 1
  refine ⟨v,?_,?_,?_,?_⟩
  · intro g
    unfold SpinSmoothPair.ground
    rw [← hxy]
  · intro g
    unfold v
    rw [inner_sub_right,(hm _).mp (W.starProjection_apply_mem _) e he g,sub_zero]
    (expose_names; exact bcr_ground_pair K φ hc hi e he g)
  · let S := ⨆ g : BKSpinGroup, ℂ ∙ ρ.operator g e
    have hsw : Sᗮ ≤ W := by
      intro w hw
      apply (hm w).mpr
      intro u hu g
      have heq : u = e := spin_rep_ext 1 μ (EventuallyEq.trans hu (EventuallyEq.symm he))
      subst u
      exact (Submodule.mem_orthogonal S w).mp hw _ (le_iSup (fun k : BKSpinGroup => ℂ ∙ ρ.operator k e)
        g (Submodule.mem_span_singleton_self _))
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le hsw (W.sub_starProjection_mem_orthogonal _)
  · have hcomm (g : BKSpinGroup) (w : SpinLp 1 μ) :
        Wᗮ.starProjection (ρ.operator g w) = ρ.operator g (Wᗮ.starProjection w) := by
      simp only [Submodule.starProjection_orthogonal_val]
      rw [spin_project_commute ρ W H.choose_spec.choose_spec.1, map_sub]
    simpa only [Submodule.starProjection_orthogonal_val] using
      bkSmooth_contraction Wᗮ.starProjection hcomm Wᗮ.norm_starProjection_apply_le K.base.x.smooth

theorem bcr_ground_poisson_pair (s c : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral s ν))
    (e : SpinLp 1 μ) (he : e ∈ spinGroundLifts 1 μ (c • psPoissonIntegral s ν)) :
    ∃ v : SpinLp 1 μ,
      (∀ g, K.base.ground (c • psPoissonIntegral s ν) g =
        ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ) ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
        ∫ y, K.ψ y * ((c * ∫ ξ : BisectorSphere, psKernel s (spinFoot y) ξ.val *
          psKernel s (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ) ∧
      v ∈ (⨆ g : BKSpinGroup, ℂ ∙ (spinRegular 1 μ).operator g e).topologicalClosure ∧
      bkSmoothVector (spinRegular 1 μ) v ∧
      bkSobolevTwo (spinRegular 1 μ) v ≤ bkSobolevTwo (spinRegular 1 μ) K.base.x.v := by
  have hc : ContinuousOn (c • psPoissonIntegral s ν) bkH3 :=
    continuousOn_const.smul (ps_poisson_integral_smooth s ν).continuousOn
  have hi' : bkH3Invariant (bkAppendixH3Subgroup 1) (c • psPoissonIntegral s ν) := by
    intro a z hz
    simp only [Pi.smul_apply,hi a z hz]
  obtain ⟨v,hv,hp,hcl,hvs,hvnorm⟩ := bcr_ground_translate K _ hc hi' e he
  refine ⟨v,hv,fun g => ?_,hcl,hvs,hvnorm⟩
  rw [hp]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.smul_apply,smul_eq_mul,psPoissonIntegral,psKernel_cocycle]
  rfl

end Kontorovich.ApollonianLocalGlobal
