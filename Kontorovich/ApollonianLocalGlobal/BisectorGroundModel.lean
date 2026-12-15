module
public import Kontorovich.ApollonianLocalGlobal.BisectorCyclic
import Kontorovich.ApollonianLocalGlobal.SpinCover
import Kontorovich.ApollonianLocalGlobal.SpinScalar

/-! BK (4.7). Normalize the generator in Haar measure on the quotient.
The scalar normalization on hyperbolic space need not equal this one. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Classical

theorem bcr_ground_model_with_sobolev {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] {s c : ℝ}
    (hs : 1 < s) (hc : 0 < c) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral s ν))
    (hn : bkH3ScalarProduct (h3BaseDomain 1) (c • psPoissonIntegral s ν) (c • psPoissonIntegral s ν) = 1) :
    ∃ (e : SpinLp 1 μ) (d : ℝ), 0 < d ∧ ‖e‖ = 1 ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ = bkSphericalCoefficient s g) ∧
      ∀ K : SpinKernel μ,
    ∃ v : SpinLp 1 μ,
      (∀ g, K.base.ground (c • psPoissonIntegral s ν) g =
        ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ) ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
        ∫ y, K.ψ y * ((d * ∫ ξ : BisectorSphere, psKernel s (spinFoot y) ξ.val *
          psKernel s (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ) ∧
      v ∈ (⨆ g : BKSpinGroup, ℂ ∙ (spinRegular 1 μ).operator g e).topologicalClosure ∧
      bkSmoothVector (spinRegular 1 μ) v ∧
      bkSobolevTwo (spinRegular 1 μ) v ≤ bkSobolevTwo (spinRegular 1 μ) K.base.x.v := by
  let _ := spin_right_invariant μ
  let φ := c • psPoissonIntegral s ν
  have hi' : bkH3Invariant (bkAppendixH3Subgroup 1) φ := by
    intro a z hz
    simp only [φ,Pi.smul_apply,hi a z hz]
  have hφ : ContinuousOn φ bkH3 := continuousOn_const.smul (ps_poisson_integral_smooth s ν).continuousOn
  have hl := spinGround_memLp 1 μ φ hφ hi' hn (spin_scalar_measure 1 μ)
  obtain ⟨u,hu,he⟩ := spinGround_rep 1 μ φ hi' (fun z hz =>
    mul_pos hc (ps_poisson_integral_pos s ν (NeZero.ne ν) hz)) hl
  let a := ‖u‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hu)
  let e := (a:ℂ) • u
  have hne : ‖e‖ = 1 := by
    rw [show e = (a:ℂ) • u from rfl,norm_smul,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)
  have he' : spinLpRep 1 μ e =ᵐ[μ] fun g => ((a*c*psPoissonIntegral s ν (spinFoot g) : ℝ) : ℂ) := by
    have hm := hl.const_smul (a:ℂ)
    have hrep := spinLp_lift 1 μ _ hm (by
      intro b x
      simp only [Pi.smul_apply,spinFoot_mul,hi' b _ (spinFoot_mem x)])
    have heq : e = hm.toLp _ := by
      apply Lp.ext
      exact (Lp.coeFn_smul (a:ℂ) u).trans (((spinLpRep_fixed 1 μ u).symm.trans he.restrict).const_smul _ |>.trans hm.coeFn_toLp.symm)
    rw [heq]
    refine hrep.trans (Eventually.of_forall fun x => ?_)
    simp [φ,mul_assoc]
  refine ⟨e,a*c,mul_pos ha hc,hne,bcr_ground_spherical_coeff μ hs hne he',fun K => ?_⟩
  obtain ⟨v,hv,hp,hcl,hvs,hvnorm⟩ := bcr_ground_poisson_pair K s c ν hi u he
  refine ⟨v,hv,fun g => ?_,?_,hvs,hvnorm⟩
  · rw [show e = (a:ℂ) • u from rfl,map_smul,inner_smul_left,Complex.conj_ofReal,hp,← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by simp only [Complex.ofReal_mul]; ring
  · refine (Submodule.topologicalClosure_mono ?_) hcl
    apply iSup_le
    intro g
    apply le_iSup_of_le g
    rw [Submodule.span_singleton_le_iff_mem,Submodule.mem_span_singleton]
    exact ⟨(a:ℂ)⁻¹,by rw [show e = (a:ℂ) • u from rfl,map_smul,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]⟩

theorem bcr_ground_model {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] {s c : ℝ}
    (hs : 1 < s) (hc : 0 < c) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral s ν))
    (hn : bkH3ScalarProduct (h3BaseDomain 1) (c • psPoissonIntegral s ν) (c • psPoissonIntegral s ν) = 1) :
    ∃ (e : SpinLp 1 μ) (d : ℝ), 0 < d ∧ ‖e‖ = 1 ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ = bkSphericalCoefficient s g) ∧
      ∀ K : SpinKernel μ,
    ∃ v : SpinLp 1 μ,
      (∀ g, K.base.ground (c • psPoissonIntegral s ν) g =
        ⟪(spinRegular 1 μ).operator g v, v⟫_ℂ) ∧
      (∀ g, ⟪(spinRegular 1 μ).operator g e, v⟫_ℂ =
        ∫ y, K.ψ y * ((d * ∫ ξ : BisectorSphere, psKernel s (spinFoot y) ξ.val *
          psKernel s (spinFoot g) (bkBoundaryAction y⁻¹ ξ).val ∂ν : ℝ) : ℂ) ∂μ) ∧
      v ∈ (⨆ g : BKSpinGroup, ℂ ∙ (spinRegular 1 μ).operator g e).topologicalClosure := by
  obtain ⟨e,d,hd,he,hcoeff,hground⟩ :=
    bcr_ground_model_with_sobolev (μ := μ) hs hc ν hi hn
  refine ⟨e,d,hd,he,hcoeff,fun K => ?_⟩
  obtain ⟨v,hv,hpair,hclosure,_,_⟩ := hground K
  exact ⟨v,hv,hpair,hclosure⟩

end Kontorovich.ApollonianLocalGlobal
