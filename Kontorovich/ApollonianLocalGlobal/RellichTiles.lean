module

public import Kontorovich.ApollonianLocalGlobal.RellichGrid

import Kontorovich.ApollonianLocalGlobal.SelbergGapLubotzky
import Kontorovich.ApollonianLocalGlobal.SelbergGapPoincare
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Pointwise Real Topology

noncomputable section

/-! ### 3. Shared Hyperbolic Helpers, Finite `SL(2, ℤ)`-Tile Covers & `congruenceIntegral` Bounds -/

scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

scoped instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume where
  measure_preimage_smul g _ hs := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact SMulInvariantMeasure.measure_preimage_smul gR hs

scoped instance : MeasurableConstSMul SL(2, ℤ) ℍ where
  measurable_const_smul g := (continuous_const_smul g).measurable

def hypGradSqC (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 * (‖partialX v p‖ ^ 2 + ‖partialY v p‖ ^ 2)

lemma isOpen_uhp_local : IsOpen upperHalfPlaneSet :=
  isOpen_lt continuous_const continuous_snd

lemma isOpen_modularD0_local : IsOpen modularD0 :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        isOpen_uhp_local))

lemma measurableSet_fundDom_local (N : ℕ) [NeZero N] : MeasurableSet (fundDom N) :=
  MeasurableSet.iUnion fun c => ModularGroup.isOpen_fdo.measurableSet.const_smul (tileLift N c)

private lemma mobiusDenom_pos_local (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    0 < mobiusDenom g p := by
  unfold mobiusDenom
  by_cases hc : g 1 0 = 0
  · have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [hc, h1]
  · have hc2 : (0 : ℝ) < (g 1 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc)
    have : 0 < ((g 1 0 : ℝ) * p.2) ^ 2 := by rw [mul_pow]; exact mul_pos hc2 (sq_pos_of_pos hp)
    linarith [sq_nonneg ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ))]

lemma mobiusAct_contDiff (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (mobiusAct g) upperHalfPlaneSet := by
  unfold mobiusAct mobiusDenom
  have hne : ∀ p ∈ upperHalfPlaneSet, ((g 1 0 : ℝ) * p.1 + (g 1 1 : ℝ)) ^ 2 +
      ((g 1 0 : ℝ) * p.2) ^ 2 ≠ 0 := fun p hp => (mobiusDenom_pos_local g hp).ne'
  exact (ContDiffOn.div (by fun_prop) (by fun_prop) hne).prodMk (contDiffOn_snd.div (by fun_prop) hne)

lemma mobiusAct_mem_uhp (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    mobiusAct g p ∈ upperHalfPlaneSet := by
  rw [show p = ofUHP ⟨⟨p.1, p.2⟩, hp⟩ from rfl, mobiusAct_ofUHP]; exact ofUHP_mem_uhp _

lemma measurable_uhp_ite {F : ℝ × ℝ → ℝ} (hFc : ContinuousOn F upperHalfPlaneSet) :
    Measurable (fun p => if p ∈ upperHalfPlaneSet then F p else 0) := by
  refine measurable_of_isOpen fun U hU => ?_
  have h1 : IsOpen ((fun p => if p ∈ upperHalfPlaneSet then F p else 0) ⁻¹' U ∩ upperHalfPlaneSet) := by
    have heq : (fun p => if p ∈ upperHalfPlaneSet then F p else 0) ⁻¹' U ∩ upperHalfPlaneSet =
        upperHalfPlaneSet ∩ F ⁻¹' U := by ext p; by_cases hp : p ∈ upperHalfPlaneSet <;> simp [hp]
    rw [heq]
    exact hFc.isOpen_inter_preimage isOpen_uhp_local hU
  have hsplit : (fun p => if p ∈ upperHalfPlaneSet then F p else 0) ⁻¹' U =
      ((fun p => if p ∈ upperHalfPlaneSet then F p else 0) ⁻¹' U ∩ upperHalfPlaneSet) ∪
      (if (0 : ℝ) ∈ U then upperHalfPlaneSetᶜ else ∅) := by
    ext p; by_cases hp : p ∈ upperHalfPlaneSet <;> simp [hp]
  rw [hsplit]
  refine h1.measurableSet.union ?_
  split_ifs
  · exact isOpen_uhp_local.measurableSet.compl
  · exact MeasurableSet.empty

private lemma mem_gamma_iff_mem_ker (N : ℕ) (x : SL(2, ℤ)) :
    x ∈ CongruenceSubgroup.Gamma N ↔ x ∈ (sl2CongruenceReduction N).ker := by
  rw [CongruenceSubgroup.Gamma_mem, MonoidHom.mem_ker]
  constructor
  · intro ⟨h00, h01, h10, h11⟩; ext i j
    fin_cases i <;> fin_cases j <;>
      simpa [sl2CongruenceReduction, Matrix.SpecialLinearGroup.map_apply_coe] using
        (by first | exact h00 | exact h01 | exact h10 | exact h11)
  · intro hx
    have h (i j : Fin 2) := congrArg (fun m : SL(2, ZMod N) => (m : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hx
    exact ⟨by simpa [sl2CongruenceReduction, Matrix.SpecialLinearGroup.map_apply_coe] using h 0 0,
      by simpa [sl2CongruenceReduction, Matrix.SpecialLinearGroup.map_apply_coe] using h 0 1,
      by simpa [sl2CongruenceReduction, Matrix.SpecialLinearGroup.map_apply_coe] using h 1 0,
      by simpa [sl2CongruenceReduction, Matrix.SpecialLinearGroup.map_apply_coe] using h 1 1⟩

private lemma gamma_conj_mem (N : ℕ) (g : SL(2, ℤ)) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) : g * γ * g⁻¹ ∈ CongruenceSubgroup.Gamma N := by
  rw [mem_gamma_iff_mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    (mem_gamma_iff_mem_ker N γ).mp hγ, mul_one, mul_inv_cancel]

private lemma hypGradSqC_re_eq (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    (hypGradInner f f p).re = hypGradSqC f p := by
  unfold hypGradInner hypGradSqC
  simp [Complex.mul_re, Complex.add_re, RCLike.star_def, Complex.conj_mul', sq]

lemma hypGradSqC_comp_mobius (g : SL(2, ℤ)) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    hypGradSqC f (mobiusAct g p) = hypGradSqC (fun q => f (mobiusAct g q)) p := by
  have hgp := mobiusAct_mem_uhp g hp
  have hd1 := (hf.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds hgp)
  rw [← hypGradSqC_re_eq, ← hypGradSqC_re_eq, hypGradInner_comp_mobius g f f hp hd1 hd1]

lemma hypGradSqC_continuousOn {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet) :
    ContinuousOn (hypGradSqC f) upperHalfPlaneSet := by
  have hfd := hf.continuousOn_fderiv_of_isOpen isOpen_uhp_local (by simp)
  unfold hypGradSqC partialX partialY
  exact (continuousOn_snd.pow 2).mul
    (((hfd.clm_apply continuousOn_const).norm.pow 2).add
      ((hfd.clm_apply continuousOn_const).norm.pow 2))

lemma hypGradSqC_inv {N : ℕ} {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet,
      hypGradSqC v (mobiusAct γ p) = hypGradSqC v p := fun γ hγ p hp => by
  rw [hypGradSqC_comp_mobius γ hv.1 hp]
  have hfd_eq : fderiv ℝ (fun q => v (mobiusAct γ q)) p = fderiv ℝ v p :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds hp)
      fun q hq => hv.2.1 γ hγ q hq)
  unfold hypGradSqC partialX partialY; rw [hfd_eq]

lemma isTestFn_grad_sq_le {N : ℕ} [NeZero N] {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, ‖v (ofUHP z)‖ ≤ M ∧ hypGradSqC v (ofUHP z) ≤ 2 * M ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := isTestFn_bounded_and_grad hv
  refine ⟨M, hM0, fun z => ⟨(hM z).1, ?_⟩⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hM z).2.1 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hM z).2.2 2
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le, mul_pow] at h1 h2
  unfold hypGradSqC; dsimp only [ofUHP] at h1 h2 ⊢; linarith

lemma volume_fdo_lt_top_local : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := by
  have hsub : ModularGroup.fdo ⊆ {z : ℍ | -1 / 2 < z.re ∧ z.re < 1 / 2 ∧ 1 / 2 < z.im} := fun z hz => by
    have hre := abs_lt.mp hz.2
    have h1 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
    exact ⟨by linarith, hre.2, by nlinarith [z.im_pos]⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [UpperHalfPlane.volume_eq_lintegral]
  have him : UpperHalfPlane.coe '' {z : ℍ | -1 / 2 < z.re ∧ z.re < 1 / 2 ∧ 1 / 2 < z.im} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ)) := by
    ext w; constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h1' : -1 / 2 < w.re := h1; have h2' : w.re < 1 / 2 := h2; have h3' : 1 / 2 < w.im := h3
      exact ⟨⟨w, by linarith⟩, ⟨h1', h2', h3'⟩, rfl⟩
  rw [him]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hl : (∫⁻ z in Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ)),
      (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) ∂volume) =
      ∫⁻ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ), ENNReal.ofReal ((p.2 ^ 2)⁻¹) ∂volume := by
    rw [← hmp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding]
    refine setLIntegral_congr_fun
      ((measurableSet_Ioo.prod measurableSet_Ioi).preimage Complex.measurableEquivRealProd.measurable)
      fun z hz => ?_
    have hy : 0 < z.im := by linarith [show (1 / 2 : ℝ) < z.im from hz.2]
    simp only [Complex.measurableEquivRealProd_apply]
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sq_nonneg _))]
    congr 1; apply NNReal.eq; simp [Real.nnNorm_of_nonneg hy.le, one_div]
  rw [hl, show (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ)) =
      (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioi (1 / 2 : ℝ))) from
    (Measure.prod_restrict _ _).symm, lintegral_prod _ (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable]
  have hint : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi (1 / 2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1 / 2) (by norm_num) (by norm_num)).congr_fun
      (fun y hy => by dsimp only; rw [Real.rpow_neg (by linarith [show (1 / 2 : ℝ) < y from hy]), Real.rpow_two])
      measurableSet_Ioi
  have hlt : (∫⁻ y in Ioi (1 / 2 : ℝ), ENNReal.ofReal ((y ^ 2)⁻¹)) < ⊤ := by
    simpa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => inv_nonneg.mpr (sq_nonneg y))]
      using hint.2
  dsimp only; rw [lintegral_const]; exact ENNReal.mul_lt_top hlt (by simp)

private lemma volume_fdo_pos : 0 < (volume : Measure ℍ) ModularGroup.fdo := by
  have hsub : {z : ℍ | -1 / 4 < z.re ∧ z.re < 1 / 4 ∧ 2 < z.im ∧ z.im < 3} ⊆ ModularGroup.fdo := by
    intro z ⟨h1, h2, h3, _⟩
    exact ⟨by simp [Complex.normSq_apply]; nlinarith [sq_nonneg z.re], abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [UpperHalfPlane.volume_eq_lintegral]
  have him : UpperHalfPlane.coe '' {z : ℍ | -1 / 4 < z.re ∧ z.re < 1 / 4 ∧ 2 < z.im ∧ z.im < 3} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo 2 3) := by
    ext w; constructor
    · rintro ⟨z, ⟨h1, h2, h3, h4⟩, rfl⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have h3' : 2 < w.im := h3; exact ⟨⟨w, by linarith⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
  rw [him]
  have hmeas : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo 2 3)) :=
    (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
  have hge : ENNReal.ofReal (1 / 9 : ℝ) * volume (Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo 2 3)) ≤
      ∫⁻ z in Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioo 2 3),
        (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hmeas fun z hz => ?_
    have h1 : (0 : ℝ) < z.im := by linarith [show (2 : ℝ) < z.im from hz.2.1]
    have h2 : z.im < 3 := hz.2.2
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    apply ENNReal.coe_le_coe.mpr
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.norm_of_nonneg h1.le, div_pow, one_pow,
      div_le_div_iff₀ (by norm_num) (sq_pos_of_pos h1)]
    nlinarith
  refine lt_of_lt_of_le ?_ hge
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne').ne'

lemma volume_fundDom_pos (N : ℕ) [NeZero N] : 0 < (volume : Measure ℍ) (fundDom N) :=
  lt_of_lt_of_le (by rw [measure_smul]; exact volume_fdo_pos)
    (measure_mono (Set.subset_iUnion (fun c => tileLift N c • ModularGroup.fdo) ⟦1⟧))

lemma integrableOn_modularD0_of_bdd {F : ℝ × ℝ → ℝ} (hFc : ContinuousOn F modularD0)
    {B : ℝ} (hB : ∀ p ∈ modularD0, |F p| ≤ B) :
    IntegrableOn (fun p => F p / p.2 ^ 2) modularD0 := by
  have hsub : modularD0 ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ) := fun p hp =>
    ⟨⟨hp.1, hp.2.1⟩, by
      have : p.1 ^ 2 < 1 / 4 := by nlinarith [hp.1, hp.2.1]
      change 1 / 2 < p.2; nlinarith [hp.2.2.1, hp.2.2.2]⟩
  have hint_y1 : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi (1 / 2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1 / 2) (by norm_num) (by norm_num)).congr_fun
      (fun y hy => by dsimp only; rw [Real.rpow_neg (by linarith [show (1 / 2 : ℝ) < y from hy]), Real.rpow_two])
      measurableSet_Ioi
  have hint_y : IntegrableOn (fun y : ℝ => B / y ^ 2) (Ioi (1 / 2 : ℝ)) :=
    IntegrableOn.congr_fun (hint_y1.const_mul B) (fun y _ => by ring) measurableSet_Ioi
  have hprod : IntegrableOn (fun p : ℝ × ℝ => B / p.2 ^ 2) (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ)) := by
    have h := hint_y.comp_snd (μ := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2)))
    rwa [Measure.prod_restrict] at h
  refine (hprod.mono_set hsub).mono'
    ((hFc.div (continuousOn_snd.pow 2) fun p hp => pow_ne_zero 2 hp.2.2.2.ne').aestronglyMeasurable
      isOpen_modularD0_local.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_modularD0_local.measurableSet] with p hp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hp.2.2.2)]
  exact div_le_div_of_nonneg_right (hB p hp) (sq_nonneg _)

lemma integrableOn_tile_of_bounded {N : ℕ} [NeZero N] {F : ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn F upperHalfPlaneSet) {B : ℝ} (hB : ∀ z : ℍ, ‖F (ofUHP z)‖ ≤ B)
    (c : Quotient (negIdSetoid N)) :
    IntegrableOn (fun z => F (ofUHP z)) ((tileLift N c) • ModularGroup.fdo) volume := by
  have : IsFiniteMeasure (volume.restrict ((tileLift N c) • ModularGroup.fdo)) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_smul]; exact volume_fdo_lt_top_local⟩
  exact Integrable.of_bound
    (hF_cont.comp_continuous (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
      ofUHP_mem_uhp).aestronglyMeasurable B (Filter.Eventually.of_forall hB)

lemma L2_norm_sq_eq_integral {N : ℕ} [NeZero N] (f : Lp ℂ 2 (hypMeas N)) :
    ‖f‖ ^ 2 = ∫ z in fundDom N, ‖f z‖ ^ 2 ∂volume := by
  have h1 := congrArg Complex.re (L2.inner_def f f)
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : (∫ a : ℍ, ⟪f a, f a⟫_ℂ ∂hypMeas N).re = ∫ a : ℍ, (⟪f a, f a⟫_ℂ).re ∂hypMeas N :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
  have h1' : ‖f‖ ^ 2 = ∫ a : ℍ, (⟪f a, f a⟫_ℂ).re ∂hypMeas N := by
    rw [h2] at h1; simpa [pow_two] using h1
  rw [h1']; exact setIntegral_congr_fun (measurableSet_fundDom_local N) fun _ _ => by simp [pow_two]

lemma embedTest_L2_eq_congruenceIntegral {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ‖(embedTest N v hv) 0‖ ^ 2 = congruenceIntegral N (fun p => ‖v p‖ ^ 2) := by
  obtain ⟨M, -, hM⟩ := isTestFn_bounded_and_grad hv
  have hcont : ContinuousOn (fun p => ‖v p‖ ^ 2) upperHalfPlaneSet := hv.1.continuousOn.norm.pow 2
  rw [congruenceIntegral_eq_integral_fundDom h4 (fun γ hγ p hp => by simp [hv.2.1 γ hγ p hp])
    (integrableOn_tile_of_bounded hcont (B := M ^ 2) fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z).1 2)]
  rw [L2_norm_sq_eq_integral]
  refine setIntegral_congr_ae (measurableSet_fundDom_local N) ?_
  rw [← ae_restrict_iff' (measurableSet_fundDom_local N)]
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z hz
  change ‖((isTestFn_memLp hv).1.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 = ‖v (ofUHP z)‖ ^ 2
  rw [hz]

lemma embedTest_grad_eq_congruenceIntegral {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ‖(embedTest N v hv) 1‖ ^ 2 + ‖(embedTest N v hv) 2‖ ^ 2 =
      congruenceIntegral N (hypGradSqC v) := by
  obtain ⟨M, -, hM⟩ := isTestFn_grad_sq_le hv
  rw [congruenceIntegral_eq_integral_fundDom h4 (hypGradSqC_inv hv)
    (integrableOn_tile_of_bounded (hypGradSqC_continuousOn hv.1) (B := 2 * M ^ 2) fun z => by
      rw [Real.norm_of_nonneg (by unfold hypGradSqC; positivity)]; exact (hM z).2)]
  rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral,
    ← integral_add (Lp.memLp _).norm.integrable_sq (Lp.memLp _).norm.integrable_sq]
  refine setIntegral_congr_ae (measurableSet_fundDom_local N) ?_
  rw [← ae_restrict_iff' (measurableSet_fundDom_local N)]
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hv).2.1,
    MemLp.coeFn_toLp (isTestFn_memLp hv).2.2] with z h1 h2
  change ‖((isTestFn_memLp hv).2.1.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 +
    ‖((isTestFn_memLp hv).2.2.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 = hypGradSqC v (ofUHP z)
  rw [h1, h2]; unfold hypGradSqC
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg z.im_pos.le, mul_pow]
  dsimp [ofUHP]; ring

private lemma congruenceIntegral_comp_sl2 {N : ℕ} [NeZero N] (g : SL(2, ℤ))
    {F : ℝ × ℝ → ℝ}
    (hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p) :
    congruenceIntegral N (fun p => F (mobiusAct g p)) = congruenceIntegral N F := by
  unfold congruenceIntegral; congr 1
  let e : (sl2CongruenceReduction N).range ≃ (sl2CongruenceReduction N).range :=
    Equiv.mulLeft ((sl2CongruenceReduction N).rangeRestrict g)
  rw [← e.sum_comp (fun q => hypIntegralD0 (fun p => F (mobiusAct (congruenceLift N q) p)))]
  refine Finset.sum_congr rfl fun q _ => setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => ?_
  dsimp only; congr 1
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp.2.2.2⟩
  have hγ : g * congruenceLift N q * (congruenceLift N (e q))⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    rw [mem_gamma_iff_mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    have hq : sl2CongruenceReduction N (congruenceLift N q) = q.1 := q.2.choose_spec
    have heq : sl2CongruenceReduction N (congruenceLift N (e q)) = sl2CongruenceReduction N g * q.1 :=
      (e q).2.choose_spec
    rw [hq, heq, mul_inv_cancel]
  have hact : mobiusAct g (mobiusAct (congruenceLift N q) p) =
      mobiusAct (g * congruenceLift N q * (congruenceLift N (e q))⁻¹) (mobiusAct (congruenceLift N (e q)) p) := by
    rw [show p = ofUHP z from rfl, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP,
      ← mul_smul, ← mul_smul, inv_mul_cancel_right]
  rw [hact, hF_inv _ hγ _ (mobiusAct_mem_uhp _ hp.2.2.2)]

private lemma integral_uhp_eq_realProd_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set ℍ) (hs : MeasurableSet s) (f : ℍ → E) :
    (∫ z in s, f z ∂volume) =
      ∫ p in ofUHP '' s,
        (p.2 ^ 2)⁻¹ • (if hp : 0 < p.2 then f ⟨⟨p.1, p.2⟩, hp⟩ else 0) ∂volume := by
  have h1 : (volume : Measure ℍ).restrict s =
      ((volume.comap UpperHalfPlane.coe).restrict s).withDensity
        fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
    rw [UpperHalfPlane.volume_def, restrict_withDensity hs]
  rw [h1, integral_withDensity_eq_integral_toReal_smul]
  · have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    have hcomp := hmp.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe
      (fun z : ℂ => if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • f ⟨z, hz⟩ else 0) s
    have hL : (∫ z in s, ((↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) : ENNReal).toReal) • f z
        ∂(volume.comap UpperHalfPlane.coe)) =
        ∫ z in UpperHalfPlane.coe '' s,
          (if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • f ⟨z, hz⟩ else 0) ∂volume := by
      rw [Measure.restrict_restrict_of_subset (Set.image_subset_range _ _)] at hcomp
      rw [hcomp]; refine setIntegral_congr_fun hs fun z _ => ?_; simp [z.im_pos, one_div]
    rw [hL]
    have heq : ofUHP '' s = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' s) := by
      ext p; simp [ofUHP, Set.mem_image]
    rw [heq, Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine setIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs) fun z hz => ?_
    rcases hz with ⟨w, -, rfl⟩
    simp only [Complex.measurableEquivRealProd_apply]
    have hw : 0 < (w : ℂ).im := w.im_pos
    simp only [hw, dite_true, ← UpperHalfPlane.ofComplex_apply_of_im_pos]
  · have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp
        ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
    convert hmeas using 1; ext z
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
  · exact Filter.Eventually.of_forall fun _ => ENNReal.coe_lt_top

lemma setIntegral_uhp_eq_realProd_nonneg {s : Set (ℝ × ℝ)} (hs_meas : MeasurableSet s)
    (hs_uhp : s ⊆ upperHalfPlaneSet) {F : ℝ × ℝ → ℝ} (_hF_nn : ∀ p, 0 ≤ F p)
    (_hF_meas : Measurable F) :
    (∫ z in ofUHP ⁻¹' s, F (ofUHP z) ∂volume) = ∫ p in s, F p / p.2 ^ 2 := by
  have him : ofUHP '' (ofUHP ⁻¹' s) = s := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨z, hz, heq⟩; rw [← heq]; exact hz
    · intro hxy; exact ⟨⟨⟨x, y⟩, hs_uhp hxy⟩, hxy, rfl⟩
  have hmeas_pre : MeasurableSet (ofUHP ⁻¹' s) :=
    hs_meas.preimage (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable
  rw [integral_uhp_eq_realProd_local (ofUHP ⁻¹' s) hmeas_pre, him]
  refine setIntegral_congr_fun hs_meas fun p hp => ?_
  have hy : 0 < p.2 := hs_uhp hp
  simp [hy, ofUHP, div_eq_inv_mul]

private lemma hypIntegralD0_eq_setIntegral_fdo_nonneg {F : ℝ × ℝ → ℝ}
    (hF_nn : ∀ p, 0 ≤ F p) (hF_meas : Measurable F) :
    hypIntegralD0 F = ∫ z in ModularGroup.fdo, F (ofUHP z) ∂volume := by
  have hpre : ofUHP ⁻¹' modularD0 = ModularGroup.fdo := by
    ext z; simp only [Set.mem_preimage, modularD0, ModularGroup.fdo, Set.mem_ofPred_eq, ofUHP]
    have hns : (z : ℂ).normSq = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
    rw [hns, abs_lt]
    exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h3, by linarith, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨by linarith, h2, h3, z.im_pos⟩⟩
  rw [hypIntegralD0, ← setIntegral_uhp_eq_realProd_nonneg isOpen_modularD0_local.measurableSet
    (fun _ hp => hp.2.2.2) hF_nn hF_meas, hpre]

private lemma setIntegral_smul_fdo_le_congruence {N : ℕ} [NeZero N]
    {F : ℝ × ℝ → ℝ} (hF_nn : ∀ p, 0 ≤ F p) (hF_meas : Measurable F)
    (hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p)
    (g : SL(2, ℤ)) :
    (∫ z in g • ModularGroup.fdo, F (ofUHP z) ∂volume) ≤ 2 * congruenceIntegral N F := by
  rw [← Set.image_smul, (measurePreserving_smul g volume).setIntegral_image_emb
    (measurableEmbedding_const_smul g)]
  let q := (sl2CongruenceReduction N).rangeRestrict g
  have hγ : g * (congruenceLift N q)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    rw [mem_gamma_iff_mem_ker, MonoidHom.mem_ker, map_mul, map_inv]
    have hq : sl2CongruenceReduction N (congruenceLift N q) = sl2CongruenceReduction N g := q.2.choose_spec
    rw [hq, mul_inv_cancel]
  have heq : (∫ z in ModularGroup.fdo, F (ofUHP (g • z)) ∂volume) =
      hypIntegralD0 (fun p => F (mobiusAct (congruenceLift N q) p)) := by
    rw [hypIntegralD0_eq_setIntegral_fdo_nonneg (fun _ => hF_nn _)
      (hF_meas.comp (by unfold mobiusAct mobiusDenom; fun_prop))]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ => ?_
    rw [mobiusAct_ofUHP, show g • z = (g * (congruenceLift N q)⁻¹) • ((congruenceLift N q) • z) by
      rw [← mul_smul, inv_mul_cancel_right], ← mobiusAct_ofUHP, hF_inv _ hγ _ (ofUHP_mem_uhp _)]
  rw [heq, congruenceIntegral]
  have hle := Finset.single_le_sum (f := fun q' => hypIntegralD0 (fun p => F (mobiusAct (congruenceLift N q') p)))
    (fun _ _ => integral_nonneg fun _ => div_nonneg (hF_nn _) (sq_nonneg _)) (Finset.mem_univ q)
  linarith

lemma measure_fd_sdiff_fdo_local : (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine setLIntegral_measure_zero _ _ ?_
  have hsub : UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      {z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)} ∪ {z : ℂ | ‖z‖ = 1} := by
    rintro _ ⟨z, ⟨⟨hn, hr⟩, hnot⟩, rfl⟩
    by_cases h1 : (z : ℂ).normSq = 1
    · right
      have hsq : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, h1]
      change ‖(z : ℂ)‖ = 1; nlinarith [norm_nonneg (z : ℂ)]
    · have hgt : 1 < (z : ℂ).normSq := lt_of_le_of_ne hn (Ne.symm h1)
      have habs : |z.re| = 1 / 2 := le_antisymm hr (not_lt.mp fun hlt => hnot ⟨hgt, hlt⟩)
      left; rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp habs with h | h
      · left; exact h
      · right; exact h
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · have : {z : ℂ | z.re = 1 / 2} = Complex.measurableEquivRealProd ⁻¹' ({1 / 2} ×ˢ univ) := by ext z; simp
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]; simp
  · have : {z : ℂ | z.re = -(1 / 2)} = Complex.measurableEquivRealProd ⁻¹' ({-(1 / 2)} ×ˢ univ) := by ext z; simp
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]; simp
  · simpa [Metric.sphere, dist_zero_right] using Measure.addHaar_sphere (volume : Measure ℂ) 0 1

lemma rect_subset_finset_tiles {a b c d : ℝ} (hc : 0 < c) {S : Finset SL(2, ℤ)}
    (hcov : ∀ z : ℍ, z.re ∈ Ioc a b → z.im ∈ Ioc c d → ∃ g ∈ S, g⁻¹ • z ∈ ModularGroup.fd)
    {N : ℕ} [NeZero N] {F : ℝ × ℝ → ℝ} (hF_nn : ∀ p, 0 ≤ F p) (hF_meas : Measurable F)
    (hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p)
    (hF_int : ∀ g ∈ S, IntegrableOn (fun z => F (ofUHP z)) (g • ModularGroup.fdo) volume) :
    (∫ p in Ioc a b ×ˢ Ioc c d, F p / p.2 ^ 2) ≤ (S.card : ℝ) * (2 * congruenceIntegral N F) := by
  rw [← setIntegral_uhp_eq_realProd_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
    (fun _ hp => lt_of_lt_of_le hc hp.2.1.le) hF_nn hF_meas]
  have hae : (ofUHP ⁻¹' (Ioc a b ×ˢ Ioc c d)) ≤ᵐ[volume] ⋃ g ∈ S, g • ModularGroup.fdo := by
    have hnull : (volume : Measure ℍ) (⋃ g ∈ S, g • (ModularGroup.fd \ ModularGroup.fdo)) = 0 :=
      (measure_biUnion_null_iff S.countable_toSet).mpr fun g _ => by rw [measure_smul]; exact measure_fd_sdiff_fdo_local
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz hzin
    obtain ⟨g, hgS, hgfd⟩ := hcov z hzin.1 hzin.2
    refine Set.mem_biUnion hgS ?_
    by_contra hnot
    exact hz (Set.mem_biUnion hgS ⟨g⁻¹ • z, ⟨hgfd, fun h => hnot ⟨g⁻¹ • z, h, smul_inv_smul g z⟩⟩,
      smul_inv_smul g z⟩)
  have h1 := setIntegral_mono_set (integrableOn_finset_iUnion.mpr hF_int)
    (Filter.Eventually.of_forall fun _ => hF_nn _) hae
  have h2 : ∀ (T : Finset SL(2, ℤ)),
      (∀ g ∈ T, IntegrableOn (fun z => F (ofUHP z)) (g • ModularGroup.fdo) volume) →
      (∫ z in ⋃ g ∈ T, g • ModularGroup.fdo, F (ofUHP z) ∂volume) ≤
      ∑ g ∈ T, ∫ z in g • ModularGroup.fdo, F (ofUHP z) ∂volume := fun T => by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert g s hgs ih =>
      intro hT_int
      simp only [Finset.set_biUnion_insert, Finset.sum_insert hgs]
      have h1' := hT_int g (Finset.mem_insert_self g s)
      have h2' := integrableOn_finset_iUnion.mpr fun h hs => hT_int h (Finset.mem_insert_of_mem hs)
      have hmeas_g : MeasurableSet (g • ModularGroup.fdo) := ModularGroup.isOpen_fdo.measurableSet.const_smul g
      have hmeas_s : MeasurableSet (⋃ h ∈ s, h • ModularGroup.fdo) :=
        MeasurableSet.biUnion s.countable_toSet fun h _ => ModularGroup.isOpen_fdo.measurableSet.const_smul h
      have hunion_eq : g • ModularGroup.fdo ∪ (⋃ h ∈ s, h • ModularGroup.fdo) =
          g • ModularGroup.fdo ∪ ((⋃ h ∈ s, h • ModularGroup.fdo) \ (g • ModularGroup.fdo)) := by
        ext z; simp only [Set.mem_union, Set.mem_sdiff]; tauto
      have hstep : (∫ z in g • ModularGroup.fdo ∪ (⋃ h ∈ s, h • ModularGroup.fdo), F (ofUHP z) ∂volume) ≤
          (∫ z in g • ModularGroup.fdo, F (ofUHP z) ∂volume) +
          (∫ z in ⋃ h ∈ s, h • ModularGroup.fdo, F (ofUHP z) ∂volume) := by
        rw [hunion_eq, setIntegral_union disjoint_sdiff_self_right (hmeas_s.diff hmeas_g) h1' (h2'.mono_set Set.sdiff_subset)]
        have hsub_le := setIntegral_mono_set (s := (⋃ h ∈ s, h • ModularGroup.fdo) \ (g • ModularGroup.fdo))
          h2' (Filter.Eventually.of_forall fun _ => hF_nn _)
          (Filter.Eventually.of_forall (Set.sdiff_subset (t := g • ModularGroup.fdo)))
        linarith
      linarith [hstep, ih fun h hs => hT_int h (Finset.mem_insert_of_mem hs)]
  have h2S := h2 S hF_int
  have h3 := Finset.sum_le_sum fun g (_ : g ∈ S) => setIntegral_smul_fdo_le_congruence hF_nn hF_meas hF_inv g
  simp only [Finset.sum_const, nsmul_eq_mul] at h3; linarith [h1, h2S, h3]

lemma L2_rect_le_of_cover {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {a b c d : ℝ} (hc : 0 < c) (_hcd : c ≤ d) {S : Finset SL(2, ℤ)}
    (hcov : ∀ z : ℍ, z.re ∈ Ioc a b → z.im ∈ Ioc c d → ∃ h ∈ S, h⁻¹ • z ∈ ModularGroup.fd)
    (g : SL(2, ℤ)) {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    (∫ p in Ioc a b ×ˢ Ioc c d, ‖v (mobiusAct g p)‖ ^ 2) ≤
      d ^ 2 * ((S.card : ℝ) * (2 * ‖(embedTest N v hv) 0‖ ^ 2)) := by
  let F : ℝ × ℝ → ℝ := fun p => if p ∈ upperHalfPlaneSet then ‖v (mobiusAct g p)‖ ^ 2 else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p => by dsimp [F]; split_ifs <;> positivity
  have hv_comp : ContinuousOn (fun p => ‖v (mobiusAct g p)‖ ^ 2) upperHalfPlaneSet :=
    (hv.1.continuousOn.comp (mobiusAct_contDiff g).continuousOn fun _ hp => mobiusAct_mem_uhp g hp).norm.pow 2
  have hF_meas : Measurable F := measurable_uhp_ite hv_comp
  have hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p := by
    intro γ hγ p hp
    have hγp := mobiusAct_mem_uhp γ hp
    simp only [F, hp, hγp, ite_true]
    let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    have hact : mobiusAct g (mobiusAct γ p) = mobiusAct (g * γ * g⁻¹) (mobiusAct g p) := by
      rw [show p = ofUHP z from rfl, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP,
        ← mul_smul, ← mul_smul, inv_mul_cancel_right]
    rw [hact, hv.2.1 _ (gamma_conj_mem N g hγ) _ (mobiusAct_mem_uhp g hp)]
  obtain ⟨Mv, -, hMv⟩ := isTestFn_bounded_and_grad hv
  have hF_cont : ContinuousOn F upperHalfPlaneSet := hv_comp.congr fun p hp => by simp [F, hp]
  have hF_int : ∀ h ∈ S, IntegrableOn (fun z => F (ofUHP z)) (h • ModularGroup.fdo) volume := fun h _ => by
    have : IsFiniteMeasure (volume.restrict (h • ModularGroup.fdo)) :=
      ⟨by rw [Measure.restrict_apply_univ, measure_smul]; exact volume_fdo_lt_top_local⟩
    exact Integrable.of_bound
      (hF_cont.comp_continuous (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
        ofUHP_mem_uhp).aestronglyMeasurable
      (Mv ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hF_nn _)]
        simp only [F, ofUHP_mem_uhp, ite_true, mobiusAct_ofUHP]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMv (g • z)).1 2)
  have hbd := rect_subset_finset_tiles hc hcov hF_nn hF_meas hF_inv hF_int
  have hcong : congruenceIntegral N F = ‖(embedTest N v hv) 0‖ ^ 2 := by
    have hF_eq : congruenceIntegral N F = congruenceIntegral N (fun p => ‖v (mobiusAct g p)‖ ^ 2) := by
      unfold congruenceIntegral; congr 1
      refine Finset.sum_congr rfl fun q _ => setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => ?_
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun hnot => absurd (mobiusAct_mem_uhp _ hp.2.2.2) hnot]
    rw [hF_eq, congruenceIntegral_comp_sl2 (F := fun p => ‖v p‖ ^ 2) g
        (fun γ hγ p hp => by rw [hv.2.1 γ hγ p hp]),
      ← embedTest_L2_eq_congruenceIntegral h4 hv]
  rw [hcong] at hbd
  have hpt : ∀ p ∈ Ioc a b ×ˢ Ioc c d, ‖v (mobiusAct g p)‖ ^ 2 ≤ d ^ 2 * (F p / p.2 ^ 2) := fun p hp => by
    have hp_uhp : p ∈ upperHalfPlaneSet := lt_of_lt_of_le hc hp.2.1.le
    simp only [F, hp_uhp, ite_true]
    rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hp_uhp)]
    nlinarith [pow_le_pow_left₀ hp_uhp.le hp.2.2 2, sq_nonneg ‖v (mobiusAct g p)‖]
  have hint_Q : IntegrableOn (fun p => ‖v (mobiusAct g p)‖ ^ 2) (Ioc a b ×ˢ Ioc c d) := by
    by_cases hab : a < b
    · exact ((hv_comp.mono fun p (hp : p ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    · rw [Ioc_eq_empty hab, empty_prod]; exact integrableOn_empty
  have hint_R : IntegrableOn (fun p => F p / p.2 ^ 2) (Ioc a b ×ˢ Ioc c d) := by
    by_cases hab : a < b
    · have hc2 : ContinuousOn (fun p : ℝ × ℝ => F p / p.2 ^ 2) (Icc a b ×ˢ Icc c d) :=
        (hF_cont.mono fun p (hp : p ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1).div (continuousOn_snd.pow 2)
          fun p (hp : p ∈ Icc a b ×ˢ Icc c d) => pow_ne_zero 2 (lt_of_lt_of_le hc hp.2.1).ne'
      exact (hc2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    · rw [Ioc_eq_empty hab, empty_prod]; exact integrableOn_empty
  have hle := setIntegral_mono_on hint_Q (hint_R.const_mul (d ^ 2))
    (measurableSet_Ioc.prod measurableSet_Ioc) hpt
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hbd (sq_nonneg d))

lemma grad_rect_le_of_cover {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {a b c d : ℝ} (hc : 0 < c) {S : Finset SL(2, ℤ)}
    (hcov : ∀ z : ℍ, z.re ∈ Ioc a b → z.im ∈ Ioc c d → ∃ h ∈ S, h⁻¹ • z ∈ ModularGroup.fd)
    (g : SL(2, ℤ)) {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    (∫ p in Ioc a b ×ˢ Ioc c d, (‖partialX (fun r => v (mobiusAct g r)) p‖ ^ 2 +
      ‖partialY (fun r => v (mobiusAct g r)) p‖ ^ 2)) ≤
      (S.card : ℝ) * (2 * (‖(embedTest N v hv) 1‖ ^ 2 + ‖(embedTest N v hv) 2‖ ^ 2)) := by
  let F : ℝ × ℝ → ℝ := fun p => if p ∈ upperHalfPlaneSet then hypGradSqC v (mobiusAct g p) else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p => by
    dsimp [F]; split_ifs
    · unfold hypGradSqC; positivity
    · exact le_rfl
  have hv_comp_sm : ContDiffOn ℝ ∞ (fun r => v (mobiusAct g r)) upperHalfPlaneSet :=
    hv.1.comp (mobiusAct_contDiff g) fun _ hp => mobiusAct_mem_uhp g hp
  have hF_cont_uhp : ContinuousOn (fun p => hypGradSqC v (mobiusAct g p)) upperHalfPlaneSet :=
    (hypGradSqC_continuousOn hv_comp_sm).congr fun p hp => hypGradSqC_comp_mobius g hv.1 hp
  have hF_cont : ContinuousOn F upperHalfPlaneSet := hF_cont_uhp.congr fun p hp => by simp [F, hp]
  have hF_meas : Measurable F := measurable_uhp_ite hF_cont_uhp
  have hF_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p := by
    intro γ hγ p hp
    have hγp := mobiusAct_mem_uhp γ hp
    simp only [F, hp, hγp, ite_true]
    let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
    have hact : mobiusAct g (mobiusAct γ p) = mobiusAct (g * γ * g⁻¹) (mobiusAct g p) := by
      rw [show p = ofUHP z from rfl, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP, mobiusAct_ofUHP,
        ← mul_smul, ← mul_smul, inv_mul_cancel_right]
    rw [hact, hypGradSqC_inv hv _ (gamma_conj_mem N g hγ) _ (mobiusAct_mem_uhp g hp)]
  obtain ⟨Mv, -, hMv⟩ := isTestFn_grad_sq_le hv
  have hF_int : ∀ h ∈ S, IntegrableOn (fun z => F (ofUHP z)) (h • ModularGroup.fdo) volume := fun h _ => by
    have : IsFiniteMeasure (volume.restrict (h • ModularGroup.fdo)) :=
      ⟨by rw [Measure.restrict_apply_univ, measure_smul]; exact volume_fdo_lt_top_local⟩
    exact Integrable.of_bound
      (hF_cont.comp_continuous (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
        ofUHP_mem_uhp).aestronglyMeasurable
      (2 * Mv ^ 2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hF_nn _)]
        simp only [F, ofUHP_mem_uhp, ite_true, mobiusAct_ofUHP]
        exact (hMv (g • z)).2)
  have hbd := rect_subset_finset_tiles hc hcov hF_nn hF_meas hF_inv hF_int
  have hcong : congruenceIntegral N F = ‖(embedTest N v hv) 1‖ ^ 2 + ‖(embedTest N v hv) 2‖ ^ 2 := by
    have hF_eq : congruenceIntegral N F = congruenceIntegral N (fun p => hypGradSqC v (mobiusAct g p)) := by
      unfold congruenceIntegral; congr 1
      refine Finset.sum_congr rfl fun q _ => setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => ?_
      dsimp only [F]; rw [ite_eq_left_iff.mpr fun hnot => absurd (mobiusAct_mem_uhp _ hp.2.2.2) hnot]
    rw [hF_eq, congruenceIntegral_comp_sl2 g (hypGradSqC_inv hv),
      ← embedTest_grad_eq_congruenceIntegral h4 hv]
  rw [hcong] at hbd
  refine (setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_).trans_le hbd
  have hp_uhp : p ∈ upperHalfPlaneSet := lt_of_lt_of_le hc hp.2.1.le
  have hp2 : 0 < p.2 := hp_uhp
  simp only [F, hp_uhp, ite_true]
  rw [hypGradSqC_comp_mobius g hv.1 hp_uhp]; unfold hypGradSqC
  field_simp [hp2.ne']

lemma smul_S_re_im (z : ℍ) :
    (ModularGroup.S • z).re = -z.re / (z.re ^ 2 + z.im ^ 2) ∧
    (ModularGroup.S • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  have h : ((ModularGroup.S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [ModularGroup.coe_S, div_eq_mul_inv]
  have hns : (z : ℂ).normSq = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
  exact ⟨by simpa [Complex.inv_re, hns, neg_div] using congrArg Complex.re h,
    by simpa [Complex.inv_im, hns, neg_div] using congrArg Complex.im h⟩

lemma S_inv_smul_eq (z : ℍ) : ModularGroup.S⁻¹ • z = ModularGroup.S • z := by
  have hS2 : ModularGroup.S⁻¹ = negIdM * ModularGroup.S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [negIdM, pow_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS2, mul_smul]; apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [negIdM, pow_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two]

lemma cover_main_box (H : ℝ) (z : ℍ) (hx : z.re ∈ Ioc (-1 / 2 : ℝ) (1 / 2))
    (hy : z.im ∈ Ioc (3 / 4 : ℝ) H) :
    ∃ g ∈ ({1, ModularGroup.S, ModularGroup.S * ModularGroup.T⁻¹,
      ModularGroup.S * ModularGroup.T} : Finset SL(2, ℤ)),
      g⁻¹ • z ∈ ModularGroup.fd := by
  have hns : (z : ℂ).normSq = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [hy.1]
  by_cases h1 : 1 ≤ z.re ^ 2 + z.im ^ 2
  · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact ⟨by rw [hns]; exact h1, abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩⟩
  · push Not at h1
    obtain ⟨hSre, hSim⟩ := smul_S_re_im z
    have hSre_bd : |(ModularGroup.S • z).re| ≤ 8 / 9 := by
      rw [hSre, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
      have : |z.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      nlinarith [hy.1, sq_nonneg z.re]
    by_cases hreS : |(ModularGroup.S • z).re| ≤ 1 / 2
    · refine ⟨ModularGroup.S, by simp, ?_⟩
      rw [S_inv_smul_eq]; refine ⟨?_, hreS⟩
      simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hSre, hSim]
      have hcalc : (-z.re / (z.re ^ 2 + z.im ^ 2)) * (-z.re / (z.re ^ 2 + z.im ^ 2)) +
          z.im / (z.re ^ 2 + z.im ^ 2) * (z.im / (z.re ^ 2 + z.im ^ 2)) = (z.re ^ 2 + z.im ^ 2)⁻¹ := by
        field_simp [hpos.ne']
      rw [hcalc]; exact (one_le_inv₀ hpos).mpr h1.le
    · push Not at hreS
      rcases lt_or_gt_of_ne (show (ModularGroup.S • z).re ≠ 0 by intro h0; rw [h0, abs_zero] at hreS; norm_num at hreS) with hneg | hposS
      · refine ⟨ModularGroup.S * ModularGroup.T⁻¹, by simp, ?_⟩
        rw [mul_inv_rev, inv_inv, mul_smul, S_inv_smul_eq]
        have hre_T := ModularGroup.re_T_smul (ModularGroup.S • z)
        have him_T := ModularGroup.im_T_smul (ModularGroup.S • z)
        have hSre_lt : (ModularGroup.S • z).re < -1 / 2 := by rw [abs_of_neg hneg] at hreS; linarith
        refine ⟨?_, by rw [hre_T, abs_le]; constructor <;> linarith [(abs_le.mp hSre_bd).1]⟩
        simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre_T, him_T, hSre, hSim]
        have hcalc : (-z.re / (z.re ^ 2 + z.im ^ 2) + 1) * (-z.re / (z.re ^ 2 + z.im ^ 2) + 1) +
            z.im / (z.re ^ 2 + z.im ^ 2) * (z.im / (z.re ^ 2 + z.im ^ 2)) =
            1 + (1 - 2 * z.re) / (z.re ^ 2 + z.im ^ 2) := by field_simp [hpos.ne']; ring
        rw [hcalc]; linarith [div_nonneg (show 0 ≤ 1 - 2 * z.re by linarith [hx.2]) hpos.le]
      · refine ⟨ModularGroup.S * ModularGroup.T, by simp, ?_⟩
        rw [mul_inv_rev, mul_smul, S_inv_smul_eq]
        have hre_T := ModularGroup.re_T_inv_smul (ModularGroup.S • z)
        have him_T := ModularGroup.im_T_inv_smul (ModularGroup.S • z)
        have hSre_gt : 1 / 2 < (ModularGroup.S • z).re := by rw [abs_of_pos hposS] at hreS; linarith
        refine ⟨?_, by rw [hre_T, abs_le]; constructor <;> linarith [(abs_le.mp hSre_bd).2]⟩
        simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre_T, him_T, hSre, hSim]
        have hcalc : (-z.re / (z.re ^ 2 + z.im ^ 2) - 1) * (-z.re / (z.re ^ 2 + z.im ^ 2) - 1) +
            z.im / (z.re ^ 2 + z.im ^ 2) * (z.im / (z.re ^ 2 + z.im ^ 2)) =
            1 + (1 + 2 * z.re) / (z.re ^ 2 + z.im ^ 2) := by field_simp [hpos.ne']; ring
        rw [hcalc]; linarith [div_nonneg (show 0 ≤ 1 + 2 * z.re by linarith [hx.1]) hpos.le]

lemma cover_T_box (z : ℍ) (hx : z.re ∈ Ioc (-1 / 2 : ℝ) (3 / 2))
    (hy : z.im ∈ Ioc (1 : ℝ) 2) :
    ∃ g ∈ ({1, ModularGroup.T} : Finset SL(2, ℤ)), g⁻¹ • z ∈ ModularGroup.fd := by
  by_cases h : z.re ≤ 1 / 2
  · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact ⟨by simp [Complex.normSq_apply]; nlinarith [hy.1, sq_nonneg z.re], abs_le.mpr ⟨by linarith [hx.1], h⟩⟩⟩
  · push Not at h
    refine ⟨ModularGroup.T, by simp, ?_⟩
    have hre := ModularGroup.re_T_inv_smul z; have him := ModularGroup.im_T_inv_smul z
    refine ⟨?_, by rw [hre, abs_le]; constructor <;> linarith [hx.2]⟩
    simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him]
    nlinarith [hy.1, sq_nonneg (z.re - 1)]

lemma cover_S_box (z : ℍ) (hx : z.re ∈ Ioc (-1 / 4 : ℝ) (1 / 4))
    (hy : z.im ∈ Ioc (3 / 4 : ℝ) (5 / 4)) :
    ∃ g ∈ ({1, ModularGroup.S} : Finset SL(2, ℤ)), g⁻¹ • z ∈ ModularGroup.fd := by
  have hns : (z : ℂ).normSq = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith [hy.1]
  by_cases h1 : 1 ≤ z.re ^ 2 + z.im ^ 2
  · exact ⟨1, by simp, by rw [inv_one, one_smul]; exact ⟨by rw [hns]; exact h1, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  · push Not at h1
    obtain ⟨hSre, hSim⟩ := smul_S_re_im z
    refine ⟨ModularGroup.S, by simp, ?_⟩
    rw [S_inv_smul_eq]; refine ⟨?_, ?_⟩
    · simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hSre, hSim]
      have hcalc : (-z.re / (z.re ^ 2 + z.im ^ 2)) * (-z.re / (z.re ^ 2 + z.im ^ 2)) +
          z.im / (z.re ^ 2 + z.im ^ 2) * (z.im / (z.re ^ 2 + z.im ^ 2)) = (z.re ^ 2 + z.im ^ 2)⁻¹ := by
        field_simp [hpos.ne']
      rw [hcalc]; exact (one_le_inv₀ hpos).mpr h1.le
    · rw [hSre, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
      have : |z.re| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      nlinarith [hy.1, sq_nonneg z.re]

end

end Kontorovich.ApollonianLocalGlobal
