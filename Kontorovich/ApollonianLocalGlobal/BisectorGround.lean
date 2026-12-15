module

public import Kontorovich.ApollonianLocalGlobal.SpinPullback
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.RayleighSphericalAverage
import TauCeti.RepresentationTheory.Compact.Haar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The spherical coefficient of a normalized Poisson ground state, for BK §4. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

private theorem bcr_ground_integral (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {e : SpinLp 1 μ} {f : BKSpinGroup → ℝ}
    (hrep : spinLpRep 1 μ e =ᵐ[μ] fun x => (f x : ℂ)) (g : BKSpinGroup) :
    Integrable (fun x => f (x*g) * f x) (μ.restrict (spinDomain 1)) ∧
    ⟪(spinRegular 1 μ).operator g e, e⟫_ℂ =
      ((∫ x in spinDomain 1, f (x*g) * f x ∂μ : ℝ) : ℂ) := by
  let v := (spinRegular 1 μ).operator g e
  have he : (⇑e) =ᵐ[μ.restrict (spinDomain 1)] fun x => (f x : ℂ) :=
    (spinLpRep_fixed 1 μ e).symm.trans hrep.restrict
  have hv : (⇑v) =ᵐ[μ.restrict (spinDomain 1)] fun x => (f (x*g) : ℂ) := by
    unfold v spinRegular
    rw [(spin_regular_action 1 μ).choose_spec]
    exact (spinLp_restricted 1 μ e g).symm.trans
      ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp hrep).restrict
  have heq : (fun x => ⟪v x, e x⟫_ℂ) =ᵐ[μ.restrict (spinDomain 1)]
      fun x => ((f (x*g) * f x : ℝ) : ℂ) := by
    filter_upwards [hv, he] with x hx hy
    simp only [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  constructor
  · have hi := ((MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v e).congr heq).re
    simpa using (hi)
  · change ⟪v, e⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def, integral_congr_ae heq, integral_complex_ofReal]

theorem bcr_ground_spherical_coeff (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant]
    {δ : ℝ} (hδ₁ : 1 < δ) {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    {e₀ : SpinLp 1 μ} (he₀ : ‖e₀‖ = 1) {c₀ : ℝ}
    (hrep : spinLpRep 1 μ e₀ =ᵐ[μ] fun g => ((c₀ * psPoissonIntegral δ ν (spinFoot g) : ℝ) : ℂ))
    (g : BKSpinGroup) :
    ⟪(spinRegular 1 μ).operator g e₀, e₀⟫_ℂ = bkSphericalCoefficient δ g := by
  let ρ := spinRegular 1 μ
  let f (x : BKSpinGroup) := c₀ * psPoissonIntegral δ ν (spinFoot x)
  let m := μ.restrict (spinDomain 1)
  have hc : Continuous f := continuous_const.mul
    ((ps_poisson_integral_smooth δ ν).continuousOn.comp_continuous continuous_spinFoot
      (fun x => spinFoot_mem x))
  have hi (a : BKSpinGroup) := bcr_ground_integral μ (f := f) hrep a
  have hk (k : bkRayleighCompactSubgroup) : ρ.operator k.val e₀ = e₀ := by
    apply spin_rep_ext
    unfold ρ spinRegular
    rw [(spin_regular_action 1 μ).choose_spec]
    refine (spinLpRep_right 1 μ k.val e₀).trans (Filter.EventuallyEq.trans ?_ hrep.symm)
    filter_upwards [(measurePreserving_mul_right μ k.val).quasiMeasurePreserving.ae_eq_comp hrep] with x hx
    change spinLpRep 1 μ e₀ (x*k.val) = (f (x*k.val) : ℂ) at hx
    rw [hx]
    unfold f
    rw [spinFoot_mul, (bk_rayleigh_compact_iff_foot_one k.val).mp k.property]
    rfl
  let : CompactSpace bkRayleighCompactSubgroup :=
    isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  let μK := TauCeti.haarProb bkRayleighCompactSubgroup
  let : IsProbabilityMeasure μK := TauCeti.isProbabilityMeasure_haarProb _
  let : μK.IsHaarMeasure := TauCeti.isHaarMeasure_haarProb _
  let F (p : bkRayleighCompactSubgroup × BKSpinGroup) := f (p.2 * (p.1.val * g)) * f p.2
  let C := (⟪ρ.operator g e₀, e₀⟫_ℂ).re
  have hC (k : bkRayleighCompactSubgroup) : (∫ x, F (k,x) ∂m) = C := by
    have h := (hi (k.val * g)).2
    change ⟪ρ.operator (k.val * g) e₀,e₀⟫_ℂ = ((∫ x, F (k,x) ∂m : ℝ) : ℂ) at h
    rw [ρ.map_mul, show ⟪ρ.operator k.val (ρ.operator g e₀), e₀⟫_ℂ = ⟪ρ.operator k.val (ρ.operator g e₀), ρ.operator k.val e₀⟫_ℂ from congrArg (fun z => ⟪ρ.operator k.val (ρ.operator g e₀), z⟫_ℂ) (hk k).symm, LinearIsometryEquiv.inner_map_map] at h
    exact (congrArg Complex.re h).symm
  have hp (x : BKSpinGroup) := (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero ν) (spinFoot_mem x)).le
  have hn (k : bkRayleighCompactSubgroup) (x : BKSpinGroup) : ‖F (k,x)‖ = F (k,x) := by
    rw [Real.norm_of_nonneg]
    unfold F f
    dsimp only
    rw [mul_mul_mul_comm]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg (hp _) (hp _))
  have hfc : Continuous F :=
    (hc.comp (continuous_snd.mul ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).mul
      (hc.comp continuous_snd)
  have hI : Integrable F (μK.prod m) := by
    refine (integrable_prod_iff hfc.aestronglyMeasurable).mpr ⟨Filter.Eventually.of_forall
      (fun k => (hi (k.val * g)).1), ?_⟩
    simp_rw [hn, hC]
    exact integrable_const _
  have h1 : (∫ x, f x * f x ∂m) = 1 := by
    have h := (hi 1).2
    rw [BKUnitaryAction.map_one, inner_self_eq_norm_sq_to_K, he₀] at h
    simpa [m] using (congrArg Complex.re h).symm
  have he (x : BKSpinGroup) : (∫ k, F (k,x) ∂μK) =
      f x * f x * psPoissonIntegral δ bkSphereArea (spinFoot g) := by
    simp only [F, f, ← mul_assoc x, integral_mul_const, integral_const_mul,
      psPoissonIntegral_compact_mean μK ν δ x g]
    ring
  have hval : C = psPoissonIntegral δ bkSphereArea (spinFoot g) := by
    calc
      C = ∫ k, ∫ x, F (k,x) ∂m ∂μK := by simp [hC]
      _ = _ := by rw [integral_integral_swap hI]; simp_rw [he]; rw [integral_mul_const, h1, one_mul]
  rw [(hi g).2, bkSphericalCoefficient_eq_poisson hδ₁.ne']
  exact congrArg Complex.ofReal ((congrArg Complex.re (hi g).2).symm.trans hval)

end Kontorovich.ApollonianLocalGlobal
