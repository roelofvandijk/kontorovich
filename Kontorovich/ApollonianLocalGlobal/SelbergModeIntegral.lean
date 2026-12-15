module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapMode
import Kontorovich.ApollonianLocalGlobal.RellichGrid
import Kontorovich.ApollonianLocalGlobal.SelbergGapData
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! Horizontal Fourier coefficients of the periodic lift of an L² vector.
Every positive truncation of the full period strip has finite overlap.
The lower row of a nontriangular translate bounds the product of heights,
while triangular translates can be tested at the truncation height. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical InnerProductSpace MatrixGroups Pointwise Real Topology

private instance selbergStrip_count : Countable SL(2, ℤ) :=
  Function.Injective.countable
    (f := fun g : SL(2, ℤ) => ((g 0 0, g 0 1), (g 1 0, g 1 1)))
    (fun g₁ g₂ h => by
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [Prod.mk.injEq])

private instance selbergStrip_cont : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private instance selbergStrip_inv : SMulInvariantMeasure SL(2, ℤ) ℍ volume where
  measure_preimage_smul g _ hs := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact SMulInvariantMeasure.measure_preimage_smul gR hs

private instance selbergStrip_sub_inv (H : Subgroup SL(2, ℤ)) : SMulInvariantMeasure H ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (g : SL(2, ℤ)) hs

private instance selbergStrip_sub_meas (H : Subgroup SL(2, ℤ)) : MeasurableConstSMul H ℍ where
  measurable_const_smul g := (continuous_const_smul (g : SL(2, ℤ))).measurable

private theorem stripHeight_product (g : SL(2,ℤ)) (z : ℍ) (hc : g 1 0 ≠ 0) :
    z.im * (g • z).im ≤ 1 := by
  have him : (g • z).im = z.im / mobiusDenom g (ofUHP z) :=
    congrArg Prod.snd (mobiusAct_ofUHP g z).symm
  have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    nlinarith [sq_abs (g 1 0 : ℝ)]
  have hd : z.im ^ 2 ≤ mobiusDenom g (ofUHP z) := by
    unfold mobiusDenom ofUHP
    dsimp only
    rw [mul_pow]
    exact (le_mul_of_one_le_left (sq_nonneg _) hc1).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [him, ← mul_div_assoc, div_le_iff₀ ((sq_pos_of_pos z.im_pos).trans_le hd), one_mul, ← sq]
  exact hd

private theorem stripHeight_flat (g : SL(2,ℤ)) (z w : ℍ) (hc : g 1 0 = 0)
    (hre : w.re = z.re) :
    (g • w).re = (g • z).re ∧ (g • w).im = w.im := by
  have hdet := g.property
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
  constructor
  · have hw := congrArg Prod.fst (mobiusAct_ofUHP g w).symm
    have hz := congrArg Prod.fst (mobiusAct_ofUHP g z).symm
    simp [ofUHP, mobiusAct, mobiusDenom, hc, hre] at hw hz
    exact hw.trans hz.symm
  · simpa [ofUHP, mobiusAct, mobiusDenom, hc, hd] using congrArg Prod.snd (mobiusAct_ofUHP g w).symm

private theorem stripHeight_compact (N : ℕ) {b : ℝ} (hb : 0 < b) :
    IsCompact (ofUHP ⁻¹' (Icc (0:ℝ) N ×ˢ Icc b (max b b⁻¹))) := by
  let s := Icc (0:ℝ) N ×ˢ Icc b (max b b⁻¹)
  let g (p : s) : ℍ := ⟨⟨p.val.1,p.val.2⟩, hb.trans_le p.property.2.1⟩
  have hgc : Continuous g := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  have hK : ofUHP ⁻¹' s = range g := by
    ext z
    constructor
    · intro hz
      refine ⟨⟨ofUHP z,hz⟩, ?_⟩
      apply UpperHalfPlane.ext
      apply Complex.ext <;> rfl
    · rintro ⟨p,rfl⟩
      exact p.property
  change IsCompact (ofUHP ⁻¹' s)
  rw [hK]
  have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  exact isCompact_range hgc

private theorem stripHeight_overlap (N : ℕ) {b : ℝ} (hb : 0 < b) :
    let K := ofUHP ⁻¹' (Ioc (0:ℝ) N ×ˢ Ioi b)
    {g : CongruenceSubgroup.Gamma N | (g • K ∩ K).Nonempty}.Finite := by
  intro K
  let S := ofUHP ⁻¹' (Icc (0:ℝ) N ×ˢ Icc b (max b b⁻¹))
  have hK : IsCompact S := stripHeight_compact N hb
  have hf : {g : CongruenceSubgroup.Gamma N | (g • S ∩ S).Nonempty}.Finite := by
    let φ : SL(2,ℤ) →* SL(2,ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
    let e (g : CongruenceSubgroup.Gamma N) : φ.range := ⟨φ g.val, g.val, rfl⟩
    have he : Function.Injective e := by
      intro g g' h
      apply Subtype.ext
      have hφ : Topology.IsClosedEmbedding φ := Real.isClosedEmbedding_intCast.specialLinearGroup_map
      apply hφ.injective
      exact congrArg Subtype.val h
    have hf : {g : φ.range | (g • S ∩ S).Nonempty}.Finite :=
      properlyDiscontinuousSMul_iff.mp (by unfold φ; infer_instance) hK hK
    exact hf.preimage he.injOn
  apply hf.subset
  rintro γ ⟨_,⟨z,hz,rfl⟩,hw⟩
  let g : SL(2,ℤ) := γ.val
  have hz' : z.re ∈ Ioc (0:ℝ) N ∧ b < z.im := hz
  have hw' : (g • z).re ∈ Ioc (0:ℝ) N ∧ b < (g • z).im := hw
  by_cases hc : g 1 0 = 0
  · let w : ℍ := ⟨⟨z.re, b⟩, hb⟩
    obtain ⟨hre, him⟩ := stripHeight_flat g z w hc rfl
    have hu : w.im ∈ Icc b (max b b⁻¹) := ⟨le_rfl, le_max_left _ _⟩
    have hwS : w ∈ S := ⟨Ioc_subset_Icc_self hz'.1,hu⟩
    refine ⟨g • w, ⟨w, hwS, rfl⟩, ?_⟩
    change (g • w).re ∈ Icc (0:ℝ) N ∧ (g • w).im ∈ Icc b (max b b⁻¹)
    rw [hre, him]
    exact ⟨Ioc_subset_Icc_self hw'.1, hu⟩
  · have hprod := stripHeight_product g z hc
    have hu : z.im ≤ b⁻¹ := by
      rw [← one_div, le_div_iff₀ hb]
      exact (mul_le_mul_of_nonneg_left hw'.2.le z.im_pos.le).trans hprod
    have hv : (g • z).im ≤ b⁻¹ := by
      rw [← one_div, le_div_iff₀ hb, mul_comm]
      exact (mul_le_mul_of_nonneg_right hz'.2.le (g • z).im_pos.le).trans hprod
    exact ⟨g • z, ⟨z, ⟨Ioc_subset_Icc_self hz'.1,hz'.2.le,hu.trans (le_max_right _ _)⟩,rfl⟩,
      ⟨Ioc_subset_Icc_self hw'.1,hw'.2.le,hv.trans (le_max_right _ _)⟩⟩

private theorem stripHeight_integrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (F : ℍ → ℝ) (hF : Measurable F) (hint : Integrable F (hypMeas N))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    {b : ℝ} (hb : 0 < b) : IntegrableOn F (ofUHP ⁻¹' (Ioc (0:ℝ) N ×ˢ Ioi b)) := by
  let K := ofUHP ⁻¹' (Ioc (0:ℝ) N ×ˢ Ioi b)
  have hm : MeasurableSet K :=
    (measurableSet_Ioc.prod measurableSet_Ioi).preimage
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  let D := (stripHeight_overlap N hb).toFinset
  let f (z : ℍ) := K.indicator (fun w => ‖F w‖ₑ) z
  have hf : Measurable f := hF.eNorm.indicator hm
  have hsum (z : ℍ) : (∑' g : CongruenceSubgroup.Gamma N, f (g • z)) ≤ (D.card:ENNReal) * ‖F z‖ₑ := by
    by_cases h : ∃ γ : CongruenceSubgroup.Gamma N, γ • z ∈ K
    · obtain ⟨γ,hγ⟩ := h
      rw [← (Equiv.mulRight γ).tsum_eq (fun g : CongruenceSubgroup.Gamma N => f (g • z))]
      have hout (g : CongruenceSubgroup.Gamma N) (hg : g ∉ D) : f ((g * γ) • z) = 0 := by
        apply indicator_of_notMem
        intro hmem
        apply hg
        exact (stripHeight_overlap N hb).mem_toFinset.mpr
          ⟨(g * γ) • z, ⟨γ • z, hγ, (mul_smul g γ z).symm⟩, hmem⟩
      change (∑' g : CongruenceSubgroup.Gamma N, f ((g * γ) • z)) ≤ _
      rw [tsum_eq_sum (s := D) hout]
      calc
        _ ≤ ∑ _g ∈ D, ‖F z‖ₑ := Finset.sum_le_sum fun g _ => by
          change f ((g * γ) • z) ≤ _
          unfold f
          rw [Set.indicator]
          split
          · exact le_of_eq (congrArg (fun w => ‖w‖ₑ) (hinv _ (g * γ).property z))
          · exact zero_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · have hzero (g : CongruenceSubgroup.Gamma N) : f (g • z) = 0 :=
        indicator_of_notMem (fun hg => h ⟨g,hg⟩) _
      simp [hzero]
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator hm]
  change ∫⁻ z, f z < ⊤
  rw [(isFundamentalDomain_fundDom N h4).lintegral_eq_tsum'',
    ← lintegral_tsum (f := fun (g : CongruenceSubgroup.Gamma N) z => f (g • z)) (fun g : CongruenceSubgroup.Gamma N =>
      (hf.comp (measurable_const_smul g)).aemeasurable)]
  exact (lintegral_mono hsum).trans_lt (by
    rw [lintegral_const_mul _ hF.eNorm]
    exact ENNReal.mul_lt_top (by simp) hint.2)

private theorem stripHeight_chart {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (F : ℍ → ℂ) (hF : Measurable F) (hint : MemLp F 2 (hypMeas N))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ •
      ‖if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0‖ ^ 2)
      ((volume.restrict (Ioc (0:ℝ) N)).prod (volume.restrict (Ioi b))) := by
  let G (p : ℝ × ℝ) := if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0
  let s := Ioc (0:ℝ) N ×ˢ Ioi b
  let K := ofUHP ⁻¹' s
  have hm : MeasurableSet K :=
    (measurableSet_Ioc.prod measurableSet_Ioi).preimage
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  have hS : ofUHP '' K = s := by
    ext p
    refine ⟨by rintro ⟨z,hz,rfl⟩; exact hz, fun hp => ⟨⟨⟨p.1,p.2⟩,hb.trans hp.2⟩,hp,rfl⟩⟩
  have hKint := stripHeight_integrable h4 (fun z => ‖F z‖ ^ 2) (hF.norm.pow_const 2)
    ((memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mp hint)
    (fun γ hγ z => by rw [hinv γ hγ]) hb
  have hKvol : (volume : Measure ℍ).restrict K =
      ((volume.comap UpperHalfPlane.coe).restrict K).withDensity
        fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
    rw [UpperHalfPlane.volume_def, restrict_withDensity hm]
  rw [IntegrableOn, hKvol] at hKint
  have hdens_meas : Measurable (fun z : ℍ => (↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) : ENNReal)) := by
    have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp
        ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
    convert hmeas using 1; ext z
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
  have h2 := (integrable_withDensity_iff_integrable_smul₀' hdens_meas.aemeasurable
    (Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top)).mp hKint
  have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have h3 : IntegrableOn (fun z : ℂ => if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • ‖F ⟨z,hz⟩‖ ^ 2 else 0)
      (UpperHalfPlane.coe '' K) volume := by
    rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← (hmp.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe K).integrable_comp_emb
        UpperHalfPlane.measurableEmbedding_coe]
    exact h2.congr (Filter.Eventually.of_forall fun z => by simp [z.im_pos, one_div])
  have h4' : Integrable (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • ‖G p‖ ^ 2)
      ((volume.restrict (Ioc (0:ℝ) N)).prod (volume.restrict (Ioi b))) := by
    rw [Measure.prod_restrict]
    change Integrable _ (volume.restrict s)
    rw [← hS]
    have heq : ofUHP '' K = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' K) := by
      ext p; simp [ofUHP, Set.mem_image]
    change Integrable _ (volume.restrict (ofUHP '' K))
    rw [heq, ← (Complex.volume_preserving_equiv_real_prod.restrict_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding _).integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    exact h3.congr (Filter.Eventually.of_forall fun z => by simp [G]; split <;> simp)
  exact h4'

private theorem stripHeight_slice_measurable (F : ℍ → ℂ) (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ => if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0) := by
  let G (p : ℝ × ℝ) : ℍ := if hy : 0 < p.2 then ⟨⟨p.1,p.2⟩,hy⟩ else default
  have hG : Measurable G := by
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    have he : UpperHalfPlane.coe ∘ G = fun p : ℝ × ℝ =>
        if 0 < p.2 then Complex.mk p.1 p.2 else (↑(default : ℍ) : ℂ) := by
      funext p; simp only [Function.comp_apply, G]; split <;> rfl
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      Complex.measurableEquivRealProd.symm.measurable measurable_const
  have he : (fun p : ℝ × ℝ => if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0) =
      fun p => if 0 < p.2 then F (G p) else 0 := by
    funext p; simp only [G]; split <;> simp_all
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (hF.comp hG) measurable_const

/-- The non-normalized horizontal Fourier coefficient used in the Bessel
equation has finite hyperbolic square integral above every positive height. -/
public theorem selberg_mode_cusp_integrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (u : SobH N) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y : ℝ =>
      ‖∫ x in Ioc (0 : ℝ) N,
        (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))‖ ^ 2 / y ^ 2)
      (Ioi b) := by
  let F := extendGamma N (u.1 0)
  have hF : Measurable F := extendGamma_measurable h4 _
  have hF2 : MemLp F 2 (hypMeas N) := (Lp.memLp _).ae_eq (extendGamma_ae h4 _).symm
  have hI := stripHeight_chart h4 F hF hF2 (fun γ hγ => extendGamma_invariant h4 _ ⟨γ,hγ⟩) hb
  let G (p : ℝ × ℝ) := if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0
  let phase (x : ℝ) := Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))
  let H (p : ℝ × ℝ) := G p * phase p.1
  have hH : Measurable H := (stripHeight_slice_measurable F hF).mul
    ((show Continuous phase by unfold phase; fun_prop).measurable.comp measurable_fst)
  have hn (p : ℝ × ℝ) : ‖H p‖ = ‖G p‖ := by
    simp [H, phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hi : Integrable (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ * ‖H p‖ ^ 2)
      ((volume.restrict (Ioc (0:ℝ) N)).prod (volume.restrict (Ioi b))) := by
    simp_rw [hn]
    exact hI
  let A := (volume : Measure ℝ).real (Ioc 0 (N:ℝ))
  have hmeas : Measurable (fun y : ℝ => ∫ x in Ioc (0:ℝ) N, H (x,y)) :=
    (hH.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) N))).measurable
  apply (hi.integral_prod_right.const_mul A).mono' ((hmeas.norm.pow_const 2).div
    (measurable_id.pow_const 2)).aestronglyMeasurable
  filter_upwards [hi.prod_left_ae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy hyb
  have hy0 : 0 < y := hb.trans hyb
  have hi2 : IntegrableOn (fun x : ℝ => ‖H (x,y)‖ ^ 2) (Ioc (0:ℝ) N) :=
    (hy.const_mul (y ^ 2)).congr (Filter.Eventually.of_forall fun x => by
      change y ^ 2 * ((y ^ 2)⁻¹ * ‖H (x,y)‖ ^ 2) = _
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hy0.ne')])
  have hi1 : IntegrableOn (fun x : ℝ => H (x,y)) (Ioc (0:ℝ) N) :=
    ((memLp_two_iff_integrable_sq_norm
      (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr hi2).integrable
        (by norm_num)
  have hj := jensen_setIntegral_sq (by simp) hi1 hi2
  change ‖‖∫ x in Ioc (0:ℝ) N, H (x,y)‖ ^ 2 / y ^ 2‖ ≤
    A * ∫ x in Ioc (0:ℝ) N, (y ^ 2)⁻¹ * ‖H (x,y)‖ ^ 2
  rw [Real.norm_of_nonneg (by positivity), integral_const_mul, div_eq_inv_mul, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

/-- Local integrability needed to test the Fourier mode against compactly
supported smooth functions on the open positive half-line. -/
public theorem selberg_mode_locallyIntegrable {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (u : SobH N) (m : ℕ) :
    LocallyIntegrableOn (fun y : ℝ =>
      ∫ x in Ioc (0 : ℝ) N,
        (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ)))
      (Ioi 0) := by
  let F := extendGamma N (u.1 0)
  let G (p : ℝ × ℝ) := if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0
  let phase (x : ℝ) := Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))
  let H (p : ℝ × ℝ) := G p * phase p.1
  let U (y : ℝ) := ∫ x in Ioc (0:ℝ) N, H (x,y)
  have hH : Measurable H := (stripHeight_slice_measurable F (extendGamma_measurable h4 _)).mul
    ((show Continuous phase by unfold phase; fun_prop).measurable.comp measurable_fst)
  have hm : Measurable U :=
    (hH.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioc (0:ℝ) N))).measurable
  intro t ht
  have ht0 : 0 < t := ht
  have ht2 : 0 < t / 2 := by positivity
  let K := Ioc (t / 2) (t + 1)
  have hI : IntegrableOn (fun y => ‖U y‖ ^ 2 / y ^ 2) K :=
    (selberg_mode_cusp_integrable h4 u m ht2).mono_set Ioc_subset_Ioi_self
  have hsq : IntegrableOn (fun y : ℝ => y ^ 2) K :=
    ((continuous_id.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine ⟨K, mem_nhdsWithin_of_mem_nhds (Ioc_mem_nhds (by linarith) (by linarith)), ?_⟩
  apply (hsq.add hI).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
  have hpos := ht2.trans hy.1
  change ‖U y‖ ≤ y ^ 2 + ‖U y‖ ^ 2 / y ^ 2
  rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hpos)]
  nlinarith only [sq_nonneg (‖U y‖ - y ^ 2), mul_nonneg (norm_nonneg (U y)) (sq_nonneg y)]

end Kontorovich.ApollonianLocalGlobal
