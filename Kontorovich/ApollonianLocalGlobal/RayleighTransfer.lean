module

public import Kontorovich.ApollonianLocalGlobal.DualityModel
public import Kontorovich.ApollonianLocalGlobal.RayleighSelection
public import Kontorovich.ApollonianLocalGlobal.SpinDomain
import Kontorovich.ApollonianLocalGlobal.SpinFootMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Weighted scalar integrals from the frame-domain measure formula. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace
open MeasureTheory

theorem bk_rayleigh_scalar_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (D : Set BKH3Coordinates) (hD : MeasurableSet D) (hDH : D ⊆ bkH3)
    (μ : Measure BKSpinGroup) (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : μ.map spinFoot = c • (volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (1/z.2^3)))
    (f : BKH3Coordinates → E) (hf : ContinuousOn f bkH3)
    (hI : Integrable (f ∘ spinFoot) μ) :
    IntegrableOn (fun z => (1/z.2^3 : ℝ) • f z) D ∧
    (∫ g, f (spinFoot g) ∂μ) = c.toReal • ∫ z in D, (1/z.2^3 : ℝ) • f z := by
  let w (z : BKH3Coordinates) := ENNReal.ofReal (1/z.2^3)
  have hw : Measurable w := by unfold w; fun_prop
  have hwt : ∀ᵐ z ∂volume.restrict D, w z < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hfoot : Measurable spinFoot := measurable_subtype_coe.comp spinFootPoint_measurable
  have hac : μ.map spinFoot ≪ (volume.restrict D) := by
    rw [hm]
    exact (withDensity_absolutelyContinuous _ _).smul_left c
  have hmf : AEStronglyMeasurable f (μ.map spinFoot) :=
    ((hf.mono hDH).aestronglyMeasurable hD).mono_ac hac
  have hmap := (integrable_map_measure hmf hfoot.aemeasurable).2 hI
  have he : (fun z => (w z).toReal • f z) =ᵐ[volume.restrict D]
      fun z => (1/z.2^3 : ℝ) • f z := by
    filter_upwards [ae_restrict_mem hD] with z hz
    rw [show (w z).toReal = 1/z.2^3 from ENNReal.toReal_ofReal
      (div_nonneg zero_le_one (pow_nonneg (show 0 ≤ z.2 from (hDH hz).le) 3))]
  refine ⟨?_, ?_⟩
  · rw [hm, integrable_smul_measure hc.ne' hct.ne] at hmap
    exact ((integrable_withDensity_iff_integrable_smul' hw hwt).1 hmap).congr he
  · calc
      _ = ∫ z, f z ∂(μ.map spinFoot) := (integral_map hfoot.aemeasurable hmf).symm
      _ = _ := by
        rw [hm, integral_smul_measure,
          integral_withDensity_eq_integral_toReal_smul hw hwt, integral_congr_ae he]

/-- The frame lift of two continuous scalar functions has the weighted
scalar pairing, multiplied by the same positive Haar normalization. -/
theorem bk_rayleigh_l2_pairing (D : Set BKH3Coordinates)
    (hD : MeasurableSet D) (hDH : D ⊆ bkH3)
    (μ : Measure BKSpinGroup) (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : μ.map spinFoot = c • (volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (1/z.2^3)))
    (u v : Lp ℂ 2 μ) (f g : BKH3Coordinates → ℂ)
    (hf : ContinuousOn f bkH3) (hg : ContinuousOn g bkH3)
    (hu : f ∘ spinFoot =ᵐ[μ] u) (hv : g ∘ spinFoot =ᵐ[μ] v) :
    IntegrableOn (fun z => ⟪f z, g z⟫_ℂ / (↑(z.2^3) : ℂ)) D ∧
    ⟪u, v⟫_ℂ = (c.toReal : ℂ) * ∫ z in D, ⟪f z, g z⟫_ℂ / (↑(z.2^3) : ℂ) := by
  let p (z : BKH3Coordinates) := ⟪f z, g z⟫_ℂ
  have hae : p ∘ spinFoot =ᵐ[μ] fun a => ⟪u a, v a⟫_ℂ := by
    filter_upwards [hu, hv] with a ha hb
    exact congrArg₂ (inner ℂ) ha hb
  have hi := (L2.integrable_inner (𝕜 := ℂ) u v).congr hae.symm
  obtain ⟨hit, hEq⟩ := bk_rayleigh_scalar_integral D hD hDH μ c hc hct hm p (hf.inner hg) hi
  have he (z : BKH3Coordinates) : (1/z.2^3 : ℝ) • p z = p z / (↑(z.2^3) : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm]
  simp only [he, Complex.real_smul] at hit hEq
  exact ⟨hit, (L2.inner_def u v).trans ((integral_congr_ae hae.symm).trans hEq)⟩

/-- A continuous scalar representative of a complementary quotient vector
has the required weighted mass and is orthogonal to the scalar ground state. -/
theorem bk_rayleigh_model_scalar_data
    (q : ℕ) (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    (hφ : ContinuousOn φ bkH3)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : (model.μ.restrict model.F).map spinFoot = c • (volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (1/z.2^3)))
    (v : V) (f : BKH3Coordinates → ℂ) (hf : ContinuousOn f bkH3)
    (hrep : model.rep (model.embed v) =ᵐ[model.μ.restrict model.F] fun a => f (spinFoot a)) :
    IntegrableOn (fun z => Complex.normSq (f z) / z.2^3) D ∧
    c.toReal * (∫ z in D, Complex.normSq (f z) / z.2^3) = ‖v‖^2 ∧
    IntegrableOn (fun z => f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) D ∧
    (∫ z in D, f z * (φ z : ℂ) / (↑(z.2^3) : ℂ)) = 0 := by
  let μ := model.μ.restrict model.F
  let u := model.embed v
  let g (z : BKH3Coordinates) := (φ z : ℂ)
  have hc' : c.toReal ≠ 0 := (ENNReal.toReal_pos hc.ne' hct.ne).ne'
  have hu : f ∘ spinFoot =ᵐ[μ] u := hrep.symm.trans (model.rep_ae u)
  have hg : g ∘ spinFoot =ᵐ[μ] model.ground :=
    have hg' : g ∘ spinFoot =ᵐ[μ] model.rep model.ground :=
      ae_restrict_of_ae model.ground_lift.symm
    hg'.trans (model.rep_ae model.ground)
  have hgc : ContinuousOn g bkH3 := Complex.continuous_ofReal.comp_continuousOn hφ
  have pair := bk_rayleigh_l2_pairing D model.scalar_fundamental.1 model.scalar_fundamental.2.1
    μ c hc hct hm
  obtain ⟨hNI, hN⟩ := pair u u f f hf hf hu hu
  obtain ⟨hOI, hO⟩ := pair model.ground u g f hgc hf hg hu
  have hn (z : BKH3Coordinates) :
      (⟪f z, f z⟫_ℂ / (↑(z.2^3) : ℂ)).re = Complex.normSq (f z) / z.2^3 := by
    have hs : ⟪f z, f z⟫_ℂ = (↑(‖f z‖ ^ 2) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K _
    rw [Complex.div_ofReal_re, hs, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have ho (z : BKH3Coordinates) : ⟪g z, f z⟫_ℂ = f z * (φ z : ℂ) := by
    simp [RCLike.inner_apply, g]
  have hzero : ⟪model.ground, u⟫_ℂ = 0 := by
    have hu' : u ∈ Set.range model.embed := ⟨v, rfl⟩
    rw [model.complement] at hu'
    simpa only [model.regular.map_one] using hu' 1
  have hpart := congrArg Complex.re hN
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpart
  have hintr : (∫ z in D, (⟪f z, f z⟫_ℂ / (↑(z.2^3) : ℂ)).re) =
      (∫ z in D, ⟪f z, f z⟫_ℂ / (↑(z.2^3) : ℂ)).re := integral_re hNI
  rw [← hintr] at hpart
  simp only [hn] at hpart
  have huNorm : ⟪u, u⟫_ℂ = (↑(‖v‖ ^ 2) : ℂ) := by
    rw [← model.embed.norm_map v, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K u
  rw [huNorm, Complex.ofReal_re] at hpart
  simp only [ho] at hOI hO
  refine ⟨?_, ?_, hOI, ?_⟩
  · have hh := hNI.re
    change Integrable (fun z => (⟪f z, f z⟫_ℂ / (↑(z.2^3) : ℂ)).re) (volume.restrict D) at hh
    simpa only [IntegrableOn, hn] using hh
  · exact hpart.symm
  · exact (mul_eq_zero.mp (hO.symm.trans hzero)).resolve_left (by exact_mod_cast hc')

/-- A frame-energy density equal to the squared hyperbolic gradient
transfers with the quotient Haar normalization. -/
theorem bk_rayleigh_scalar_energy
    (D : Set BKH3Coordinates) (hD : MeasurableSet D) (hDH : D ⊆ bkH3)
    (μ : Measure BKSpinGroup) (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : μ.map spinFoot = c • (volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (1/z.2^3)))
    (f : BKH3Coordinates → ℂ) (hf : ContDiffOn ℝ ∞ f bkH3) (e : BKSpinGroup → ℝ)
    (he : e =ᵐ[μ] fun a => (spinFoot a).2^3 * bkH3ComplexEnergyDensity f (spinFoot a))
    (hI : Integrable e μ) :
    IntegrableOn (bkH3ComplexEnergyDensity f) D ∧
    (∫ g, e g ∂μ) = c.toReal * ∫ z in D, bkH3ComplexEnergyDensity f z := by
  let P (z : BKH3Coordinates) := z.2^3 * bkH3ComplexEnergyDensity f z
  have hp (j : Fin 3) : ContinuousOn (fun z => Complex.normSq (fderiv ℝ f z (bkH3Basis j))) bkH3 :=
    Complex.continuous_normSq.comp_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (by simp)).clm_apply
        continuousOn_const)
  have hcP : ContinuousOn P bkH3 := by
    change ContinuousOn (fun z => z.2^3 * ((∑ j, Complex.normSq (fderiv ℝ f z (bkH3Basis j))) / z.2)) bkH3
    simp_rw [Fin.sum_univ_three]
    exact (continuous_snd.continuousOn.pow 3).mul <|
      (((hp 0).add (hp 1)).add (hp 2)).div continuous_snd.continuousOn
        (fun z hz => (show 0 < z.2 from hz).ne')
  obtain ⟨hit, hEq⟩ := bk_rayleigh_scalar_integral D hD hDH μ c hc hct hm P hcP (hI.congr he)
  have hP : (fun z => (1/z.2^3 : ℝ) • P z) =ᵐ[volume.restrict D] bkH3ComplexEnergyDensity f := by
    filter_upwards [ae_restrict_mem hD] with z hz
    change 1 / z.2^3 * (z.2^3 * bkH3ComplexEnergyDensity f z) = _
    rw [← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero _ (show 0 < z.2 from hDH hz).ne'), one_mul]
  refine ⟨hit.congr hP, ?_⟩
  rw [integral_congr_ae he, hEq, integral_congr_ae hP, smul_eq_mul]

/-- The frame-norm comparison needed to finish the scalar witness.
Mass and ground orthogonality are supplied by the quotient model. -/
theorem bk_rayleigh_of_model_complex_family {ι : Type*} [Fintype ι]
    (q : ℕ) (D : Set BKH3Coordinates)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : (model.μ.restrict model.F).map spinFoot = c • (volume.restrict D).withDensity
      (fun z => ENNReal.ofReal (1/z.2^3)))
    (Q : ℝ) (v : ι → V) (f : ι → BKH3Coordinates → ℂ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) bkH3)
    (hinv : ∀ i (γ : bkAppendixH3Subgroup q) z, z ∈ bkH3 → f i (bkH3Act γ z) = f i z)
    (hrep : ∀ i, model.rep (model.embed (v i)) =ᵐ[model.μ.restrict model.F]
      fun a => f i (spinFoot a))
    (e : ι → BKSpinGroup → ℝ)
    (he : ∀ i, e i =ᵐ[model.μ.restrict model.F]
      fun a => (spinFoot a).2^3 * bkH3ComplexEnergyDensity (f i) (spinFoot a))
    (hEi : ∀ i, Integrable (e i) (model.μ.restrict model.F))
    (hQ : (∑ i, ∫ a, e i a ∂(model.μ.restrict model.F)) < Q * ∑ i, ‖v i‖^2) :
    ∃ F : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ F bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) F ∧
      IntegrableOn (fun z => F z * F z / z.2^3) D ∧
      IntegrableOn (bkH3EnergyDensity F) D ∧
      bkH3ScalarProduct D F φ = 0 ∧ bkH3ScalarProduct D F F = 1 ∧
      (∫ z in D, bkH3EnergyDensity F z) ≤ Q := by
  have H (i) := bk_rayleigh_model_scalar_data q D φ hφ ρ model c hc hct hm (v i) (f i)
    (hf i).continuousOn (hrep i)
  have E (i) := bk_rayleigh_scalar_energy D model.scalar_fundamental.1 model.scalar_fundamental.2.1
    (model.μ.restrict model.F) c hc hct hm (f i) (hf i) (e i) (he i) (hEi i)
  have heq : (∑ i, ∫ a, e i a ∂(model.μ.restrict model.F)) =
      c.toReal * (∑ i, ∫ z in D, bkH3ComplexEnergyDensity (f i) z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (E i).2
  refine bk_rayleigh_of_complex_family q D model.scalar_fundamental φ Q f hf hinv
    (fun i => (H i).1) (fun i => (E i).1) (fun i => (H i).2.2.1) (fun i => (H i).2.2.2) ?_
  have hmass : c.toReal * (∑ i, ∫ z in D, Complex.normSq (f i z) / z.2^3) =
      ∑ i, ‖v i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (H i).2.1
  apply (mul_lt_mul_iff_right₀ (ENNReal.toReal_pos hc.ne' hct.ne)).mp
  calc
    _ < Q * ∑ i, ‖v i‖^2 := by simpa only [heq] using hQ
    _ = _ := by
      rw [← hmass]
      ring

end Kontorovich.ApollonianLocalGlobal
