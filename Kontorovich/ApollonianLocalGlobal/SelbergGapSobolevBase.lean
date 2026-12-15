module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapBrooks
public import Kontorovich.ApollonianLocalGlobal.SelbergGapEigenvalue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.NumberTheory.Modular

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! Selberg’s 3/16 theorem for levels divisible by four. The variational reduction.

`SobH N` is the closure of the mean-zero test functions embedded with their two
first derivatives. The quadratic form of `gramM N` gives the squared L² norm of
the function component. If the gap fails, `exists_rayleigh_floor_of_not_spectral_gap`
gives an infimum λ in [0, 3/16) and normalized approximate minimizers.
`exists_real_rayleigh_minimizer` in SelbergGapRellich gives attainment and positivity. -/

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Pointwise Real Topology

noncomputable section

/-! ### 1. Fundamental Domain `fundDom N`, `congruenceIntegral`, and Unfolding -/

def negIdM : SL(2, ℤ) := ModularGroup.S ^ 2

private lemma negIdM_apply (i j : Fin 2) : negIdM i j = if i = j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [negIdM, pow_two, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
      Matrix.mul_apply, Fin.sum_univ_two]

private lemma negIdM_mul_self : negIdM * negIdM = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negIdM_apply]

private lemma negIdM_eq_neg_one : negIdM = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [negIdM_apply]

private lemma negIdM_smul (z : ℍ) : negIdM • z = z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [negIdM_apply]

private lemma sl2Red_ker_eq_gamma (N : ℕ) :
    (sl2CongruenceReduction N).ker = CongruenceSubgroup.Gamma N := by
  ext γ
  simp only [MonoidHom.mem_ker, sl2CongruenceReduction, CongruenceSubgroup.Gamma_mem,
    Matrix.SpecialLinearGroup.ext_iff, Fin.forall_fin_two,
    Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
  simp; tauto

private lemma negIdM_not_mem_gamma {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    negIdM ∉ CongruenceSubgroup.Gamma N := by
  intro hmem
  have h00 : ((-1 : ℤ) : ZMod N) = 1 := by
    simpa [negIdM_apply] using (CongruenceSubgroup.Gamma_mem.mp hmem).1
  have h2 : ((2 : ℤ) : ZMod N) = 0 := by
    have hsub : ((-1 : ℤ) : ZMod N) - 1 = 0 := sub_eq_zero.mpr h00
    have hneg : -(((-1 : ℤ) : ZMod N) - 1) = 0 := by rw [hsub, neg_zero]
    have hcast : ((2 : ℤ) : ZMod N) = -(((-1 : ℤ) : ZMod N) - 1) := by push_cast; ring
    rw [hcast, hneg]
  have hdvd : (N : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 N).mp h2
  have hN4 : 4 ≤ N := Nat.le_of_dvd (NeZero.pos N) h4
  have hN2 : N ≤ 2 := by
    have : (N : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    omega
  omega

def ofUHP (z : ℍ) : ℝ × ℝ := (z.re, z.im)

lemma ofUHP_mem_uhp (z : ℍ) : ofUHP z ∈ upperHalfPlaneSet := z.im_pos

lemma ofUHP_eq_equivRealProd (z : ℍ) :
    ofUHP z = Complex.equivRealProdCLM (z : ℂ) := rfl

lemma mobiusAct_ofUHP (g : SL(2, ℤ)) (z : ℍ) :
    mobiusAct g (ofUHP z) = ofUHP (g • z) := by
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  have hdet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by exact_mod_cast hdetZ
  have hden : Complex.normSq ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) = mobiusDenom g (ofUHP z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im, mobiusDenom, ofUHP]
    ring
  have hden_pos : 0 < mobiusDenom g (ofUHP z) := by
    rw [← hden, Complex.normSq_pos]
    intro h0
    have hne := UpperHalfPlane.denom_ne_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) z
    apply hne
    simpa [UpperHalfPlane.denom, mul_comm] using h0
  apply Complex.equivRealProdCLM.symm.injective
  have hL : Complex.equivRealProdCLM.symm (ofUHP (g • z)) = ((g • z : ℍ) : ℂ) := by
    apply Complex.ext <;> simp [ofUHP]
  rw [hL, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hgz : (((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * (z : ℂ) + (g 0 1 : ℂ)) /
      ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) =
      Complex.equivRealProdCLM.symm (mobiusAct g (ofUHP z)) := by
    rw [div_eq_mul_inv]; apply Complex.ext
    · simp only [Complex.mul_re, Complex.inv_re, Complex.inv_im, hden,
        Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, mobiusAct, ofUHP]; ring
    · simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, hden,
        Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, mobiusAct, ofUHP]
      have hden_ne : mobiusDenom g (z.re, z.im) ≠ 0 := hden_pos.ne'
      field_simp [hden_ne]; linear_combination z.im * hdet
  simpa [mul_comm, add_comm] using hgz.symm

private instance : Countable SL(2, ℤ) :=
  Function.Injective.countable
    (f := fun g : SL(2, ℤ) => ((g 0 0, g 0 1), (g 1 0, g 1 1)))
    (fun g₁ g₂ h => by
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [Prod.mk.injEq])

private instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private instance : SMulInvariantMeasure SL(2, ℤ) ℍ volume where
  measure_preimage_smul g _ hs := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact SMulInvariantMeasure.measure_preimage_smul gR hs

private instance (H : Subgroup SL(2, ℤ)) : SMulInvariantMeasure H ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (g : SL(2, ℤ)) hs

private instance : MeasurableConstSMul SL(2, ℤ) ℍ where
  measurable_const_smul g := (continuous_const_smul g).measurable

private instance (H : Subgroup SL(2, ℤ)) : MeasurableConstSMul H ℍ where
  measurable_const_smul g := (continuous_const_smul (g : SL(2, ℤ))).measurable

lemma integral_uhp_eq_realProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
      rw [hcomp]
      refine setIntegral_congr_fun hs fun z _ => ?_
      simp [z.im_pos, one_div]
    rw [hL]
    have hmp2 := Complex.volume_preserving_equiv_real_prod
    have heq : ofUHP '' s = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' s) := by
      ext p; simp [ofUHP, Set.mem_image]
    rw [heq, hmp2.setIntegral_image_emb Complex.measurableEquivRealProd.measurableEmbedding]
    refine setIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs)
      fun z hz => ?_
    rcases hz with ⟨w, -, rfl⟩
    have hw1 : 0 < (w : ℂ).im := w.im_pos
    have hw2 : 0 < (Complex.measurableEquivRealProd (w : ℂ)).2 := w.im_pos
    rw [dite_eq_left_of_eq_true (eq_true hw1), dite_eq_left_of_eq_true (eq_true hw2)]; congr 1
  · have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp
        ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
    convert hmeas using 1; ext z
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
  · exact Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top

private lemma ofUHP_image_fdo : ofUHP '' ModularGroup.fdo = modularD0 := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, ModularGroup.fdo, Set.mem_ofPred_eq, ofUHP, modularD0, Prod.mk.injEq]
  constructor
  · rintro ⟨z, ⟨hn, hr⟩, rfl, rfl⟩
    have hns : (z : ℂ).normSq = z.re ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hns] at hn; rw [abs_lt] at hr
    exact ⟨by linarith, by linarith, hn, z.im_pos⟩
  · rintro ⟨hx1, hx2, hn, hy⟩
    refine ⟨⟨⟨x, y⟩, hy⟩, ⟨?_, ?_⟩, rfl, rfl⟩
    · simpa [Complex.normSq_apply, sq] using hn
    · rw [abs_lt]; change -(1 / 2) < x ∧ x < 1 / 2; exact ⟨by linarith, by linarith⟩

private lemma hypIntegralD0_eq_setIntegral_fdo (F : ℝ × ℝ → ℝ) :
    hypIntegralD0 F = ∫ z in ModularGroup.fdo, F (ofUHP z) ∂volume := by
  rw [integral_uhp_eq_realProd ModularGroup.fdo ModularGroup.isOpen_fdo.measurableSet,
    ofUHP_image_fdo, hypIntegralD0]
  refine setIntegral_congr_fun (by
    unfold modularD0
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inter
          (measurableSet_lt measurable_const measurable_snd)))) fun p hp => ?_
  have hy : 0 < p.2 := hp.2.2.2
  simp [hy, ofUHP, div_eq_inv_mul]

private lemma measure_fd_sdiff_fdo :
    (volume : Measure ℍ) (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine setLIntegral_measure_zero _ _ ?_
  have hsub : UpperHalfPlane.coe '' (ModularGroup.fd \ ModularGroup.fdo) ⊆
      {z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)} ∪ {z : ℂ | ‖z‖ = 1} := by
    rintro _ ⟨z, ⟨⟨hn, hr⟩, hnot⟩, rfl⟩
    by_cases h1 : (z : ℂ).normSq = 1
    · right
      have hsq : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, h1]
      change ‖(z : ℂ)‖ = 1
      nlinarith [norm_nonneg (z : ℂ)]
    · have hgt : 1 < (z : ℂ).normSq := lt_of_le_of_ne hn (Ne.symm h1)
      have habs : |z.re| = 1 / 2 := le_antisymm hr (not_lt.mp fun hlt => hnot ⟨hgt, hlt⟩)
      left; rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with h | h
      · left; exact h
      · right; exact h
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · have : {z : ℂ | z.re = 1 / 2} = Complex.measurableEquivRealProd ⁻¹' ({1 / 2} ×ˢ univ) := by
      ext z; simp
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  · have : {z : ℂ | z.re = -(1 / 2)} = Complex.measurableEquivRealProd ⁻¹' ({-(1 / 2)} ×ˢ univ) := by
      ext z; simp
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  · simpa [Metric.sphere, dist_zero_right] using Measure.addHaar_sphere (volume : Measure ℂ) 0 1

private lemma volume_fdo_lt_top : (volume : Measure ℍ) ModularGroup.fdo < ⊤ := by
  have hsub : ModularGroup.fdo ⊆ {z : ℍ | -1 / 2 < z.re ∧ z.re < 1 / 2 ∧ 1 / 2 < z.im} := by
    intro z hz
    have h1 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
    have h2 := hz.2
    rw [abs_lt] at h2
    exact ⟨by linarith, by linarith, by nlinarith [z.im_pos]⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [UpperHalfPlane.volume_eq_lintegral]
  have him : UpperHalfPlane.coe '' {z : ℍ | -1 / 2 < z.re ∧ z.re < 1 / 2 ∧ 1 / 2 < z.im} =
      Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 2) (1 / 2) ×ˢ Ioi (1 / 2)) := by
    ext z; constructor
    · rintro ⟨w, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h1' : -1 / 2 < z.re := h1
      have h2' : z.re < 1 / 2 := h2
      have h3' : 1 / 2 < z.im := h3
      exact ⟨⟨z, by linarith⟩, ⟨h1', h2', h3'⟩, rfl⟩
  rw [him]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hl : (∫⁻ z in Complex.measurableEquivRealProd ⁻¹' (Ioo (-1 / 2) (1 / 2) ×ˢ Ioi (1 / 2)),
      (↑((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal)) =
      ∫⁻ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ), ENNReal.ofReal ((p.2 ^ 2)⁻¹) := by
    rw [← hmp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding]
    refine setLIntegral_congr_fun
      ((measurableSet_Ioo.prod measurableSet_Ioi).preimage Complex.measurableEquivRealProd.measurable)
      fun z hz => ?_
    have hy : 0 < z.im := by have : 1 / 2 < z.im := hz.2; linarith
    simp only [Complex.measurableEquivRealProd_apply]
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sq_nonneg _))]
    congr 1; apply NNReal.eq; simp [Real.nnNorm_of_nonneg hy.le, one_div]
  rw [hl, show (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi (1 / 2 : ℝ)) =
      (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioi (1 / 2 : ℝ))) from
    (Measure.prod_restrict _ _).symm, lintegral_prod]
  · have hint : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi (1 / 2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1 / 2) (by norm_num) (by norm_num)).congr_fun
        (fun y hy => by dsimp only; rw [Real.rpow_neg (by linarith [show (1 / 2 : ℝ) < y from hy]), Real.rpow_two])
        measurableSet_Ioi
    have hlt : (∫⁻ y in Ioi (1 / 2 : ℝ), ENNReal.ofReal ((y ^ 2)⁻¹)) < ⊤ := by
      simpa [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => inv_nonneg.mpr (sq_nonneg y))]
        using hint.2
    dsimp only; rw [lintegral_const]
    exact ENNReal.mul_lt_top hlt (by simp)
  · exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable

def negIdSetoid (N : ℕ) : Setoid (sl2CongruenceReduction N).range where
  r q₁ q₂ := q₁ = q₂ ∨ q₁ = (sl2CongruenceReduction N).rangeRestrict negIdM * q₂
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro q₁ q₂ (rfl | h)
        · exact Or.inl rfl
        · right; rw [h, ← mul_assoc, ← map_mul, negIdM_mul_self, map_one, one_mul]
      trans := by
        rintro q₁ q₂ q₃ (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · left; rw [h1, h2, ← mul_assoc, ← map_mul, negIdM_mul_self, map_one, one_mul] }

def tileLift (N : ℕ) (c : Quotient (negIdSetoid N)) : SL(2, ℤ) :=
  congruenceLift N c.out

def fundDom (N : ℕ) : Set ℍ :=
  ⋃ c : Quotient (negIdSetoid N), (tileLift N c) • ModularGroup.fdo

abbrev hypMeas (N : ℕ) : Measure ℍ := volume.restrict (fundDom N)

private lemma isOpen_fundDom (N : ℕ) : IsOpen (fundDom N) :=
  isOpen_iUnion fun c => (Homeomorph.smul (tileLift N c)).isOpenMap _ ModularGroup.isOpen_fdo

lemma measurableSet_fundDom (N : ℕ) : MeasurableSet (fundDom N) :=
  (isOpen_fundDom N).measurableSet

lemma volume_fundDom_lt_top (N : ℕ) [NeZero N] : (volume : Measure ℍ) (fundDom N) < ⊤ := by
  refine lt_of_le_of_lt (measure_iUnion_fintype_le _ _) ?_
  refine ENNReal.sum_lt_top.mpr fun c _ => ?_
  rw [measure_smul]
  exact volume_fdo_lt_top

private instance (N : ℕ) [NeZero N] : IsFiniteMeasure (hypMeas N) :=
  ⟨by simp [hypMeas, volume_fundDom_lt_top N]⟩

private lemma sl2_eq_gamma_mul_tile (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    ∃ (γ : CongruenceSubgroup.Gamma N) (c : Quotient (negIdSetoid N)),
      g = (γ : SL(2, ℤ)) * tileLift N c ∨ g = (γ : SL(2, ℤ)) * negIdM * tileLift N c := by
  let pr := (sl2CongruenceReduction N).rangeRestrict
  let c := Quotient.mk (negIdSetoid N) (pr g)
  have hrel : (negIdSetoid N).r (pr g) c.out := Quotient.exact (Quotient.out_eq c).symm
  have hlift : pr (tileLift N c) = c.out := Subtype.ext c.out.2.choose_spec
  rcases hrel with h1 | h2
  · have hker : g * (tileLift N c)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
      rw [← sl2Red_ker_eq_gamma, MonoidHom.mem_ker]
      have : pr (g * (tileLift N c)⁻¹) = 1 := by rw [map_mul, map_inv, hlift, h1, mul_inv_cancel]
      exact congrArg Subtype.val this
    exact ⟨⟨g * (tileLift N c)⁻¹, hker⟩, c, Or.inl (by simp [mul_assoc])⟩
  · have hker : g * (negIdM * tileLift N c)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
      rw [← sl2Red_ker_eq_gamma, MonoidHom.mem_ker]
      have : pr (g * (negIdM * tileLift N c)⁻¹) = 1 := by
        rw [map_mul, map_inv, map_mul, hlift, h2, mul_inv_cancel]
      exact congrArg Subtype.val this
    exact ⟨⟨g * (negIdM * tileLift N c)⁻¹, hker⟩, c, Or.inr (by simp [mul_assoc])⟩

private lemma tile_pairwise_disjoint {N : ℕ} [NeZero N] (h4 : 4 ∣ N) :
    Pairwise (Function.onFun Disjoint fun p : CongruenceSubgroup.Gamma N × Quotient (negIdSetoid N) =>
      ((p.1 : SL(2, ℤ)) * tileLift N p.2) • ModularGroup.fdo) := by
  rintro ⟨γ₁, c₁⟩ ⟨γ₂, c₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
  have hsmul : (((γ₂ : SL(2, ℤ)) * tileLift N c₂)⁻¹ * ((γ₁ : SL(2, ℤ)) * tileLift N c₁)) • z₁ = z₂ := by
    rw [mul_smul, inv_smul_eq_iff]; exact heq.symm
  have hcases := ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz₁ (hsmul ▸ hz₂)
  let pr := (sl2CongruenceReduction N).rangeRestrict
  have hγ1 : pr γ₁ = 1 := Subtype.ext (MonoidHom.mem_ker.mp (by rw [sl2Red_ker_eq_gamma]; exact γ₁.2))
  have hγ2 : pr γ₂ = 1 := Subtype.ext (MonoidHom.mem_ker.mp (by rw [sl2Red_ker_eq_gamma]; exact γ₂.2))
  have hl1 : pr (tileLift N c₁) = c₁.out := Subtype.ext c₁.out.2.choose_spec
  have hl2 : pr (tileLift N c₂) = c₂.out := Subtype.ext c₂.out.2.choose_spec
  have hc_eq : c₁ = c₂ := by
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]; apply Quotient.sound
    rcases hcases with h | h
    · left; have := congrArg pr (inv_mul_eq_one.mp h).symm
      simpa [map_mul, hγ1, hγ2, hl1, hl2] using this
    · right; rw [← negIdM_eq_neg_one] at h
      have hcomm : ∀ a : SL(2, ℤ), a * negIdM = negIdM * a := fun a => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negIdM_apply]
      have h' := congrArg pr ((eq_mul_of_inv_mul_eq h).trans (hcomm _))
      simpa [map_mul, hγ1, hγ2, hl1, hl2] using h'
  subst hc_eq
  rcases hcases with h | h
  · have : (γ₁ : SL(2, ℤ)) = γ₂ := mul_right_cancel (inv_mul_eq_one.mp h).symm
    exact hne (Prod.ext (Subtype.ext this) rfl)
  · rw [← negIdM_eq_neg_one] at h
    have hcomm : ∀ a : SL(2, ℤ), a * negIdM = negIdM * a := fun a => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, negIdM_apply]
    have hmul := eq_mul_of_inv_mul_eq h
    rw [hcomm, ← mul_assoc] at hmul
    have hγeq : (γ₁ : SL(2, ℤ)) = negIdM * γ₂ := mul_right_cancel hmul
    have hneg : negIdM ∈ CongruenceSubgroup.Gamma N := by
      have := (CongruenceSubgroup.Gamma N).mul_mem γ₁.2 ((CongruenceSubgroup.Gamma N).inv_mem γ₂.2)
      rwa [hγeq, mul_inv_cancel_right] at this
    exact negIdM_not_mem_gamma h4 hneg

lemma fundDom_disjoint {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {γ₁ γ₂ : CongruenceSubgroup.Gamma N} (hne : γ₁ ≠ γ₂) :
    Disjoint (γ₁ • fundDom N) (γ₂ • fundDom N) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  simp only [fundDom, Set.mem_smul_set, Set.mem_iUnion] at h1 h2
  rcases h1 with ⟨_, ⟨c₁, w₁, hw₁, rfl⟩, rfl⟩
  rcases h2 with ⟨_, ⟨c₂, w₂, hw₂, rfl⟩, heq⟩
  have hdisj := tile_pairwise_disjoint h4 (show (γ₁, c₁) ≠ (γ₂, c₂) by intro h; exact hne (congrArg Prod.fst h))
  have hx1 : (γ₁ : SL(2, ℤ)) • (tileLift N c₁ • w₁) ∈
      ((γ₁ : SL(2, ℤ)) * tileLift N c₁) • ModularGroup.fdo :=
    ⟨w₁, hw₁, mul_smul (γ₁ : SL(2, ℤ)) (tileLift N c₁) w₁⟩
  have hx2 : (γ₁ : SL(2, ℤ)) • (tileLift N c₁ • w₁) ∈
      ((γ₂ : SL(2, ℤ)) * tileLift N c₂) • ModularGroup.fdo :=
    ⟨w₂, hw₂, by dsimp only; rw [mul_smul]; exact heq⟩
  exact Set.disjoint_left.mp hdisj hx1 hx2

theorem isFundamentalDomain_fundDom (N : ℕ) [NeZero N] (h4 : 4 ∣ N) :
    IsFundamentalDomain (CongruenceSubgroup.Gamma N) (fundDom N) volume where
  nullMeasurableSet := (measurableSet_fundDom N).nullMeasurableSet
  ae_covers := by
    have hnull : (volume : Measure ℍ) (⋃ g : SL(2, ℤ), g • (ModularGroup.fd \ ModularGroup.fdo)) = 0 :=
      measure_iUnion_null fun g => by rw [measure_smul]; exact measure_fd_sdiff_fdo
    filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    have hzfdo : g • z ∈ ModularGroup.fdo := by
      by_contra hnot
      exact hz (Set.mem_iUnion.mpr ⟨g⁻¹, ⟨g • z, ⟨hg, hnot⟩, inv_smul_smul g z⟩⟩)
    obtain ⟨γ, c, h | h⟩ := sl2_eq_gamma_mul_tile N g⁻¹
    · refine ⟨γ⁻¹, Set.mem_iUnion.mpr ⟨c, g • z, hzfdo, ?_⟩⟩
      change tileLift N c • (g • z) = (γ : SL(2, ℤ))⁻¹ • z
      rw [eq_inv_smul_iff, ← mul_smul, ← h, inv_smul_smul]
    · refine ⟨γ⁻¹, Set.mem_iUnion.mpr ⟨c, g • z, hzfdo, ?_⟩⟩
      change tileLift N c • (g • z) = (γ : SL(2, ℤ))⁻¹ • z
      have hneg_smul : negIdM • (tileLift N c • (g • z)) = tileLift N c • (g • z) := negIdM_smul _
      rw [eq_inv_smul_iff, ← hneg_smul, ← mul_smul, ← mul_smul, ← h, inv_smul_smul]
  aedisjoint γ₁ γ₂ hne := by
    exact (fundDom_disjoint h4 hne).aedisjoint

private lemma integral_fundDom_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (f : ℍ → E)
    (hf : ∀ c : Quotient (negIdSetoid N), IntegrableOn f ((tileLift N c) • ModularGroup.fdo) volume) :
    (∫ z in fundDom N, f z ∂volume) =
      ∑ c : Quotient (negIdSetoid N), ∫ z in ModularGroup.fdo, f ((tileLift N c) • z) ∂volume := by
  have hdisj : Pairwise (Function.onFun Disjoint fun c : Quotient (negIdSetoid N) => (tileLift N c) • ModularGroup.fdo) := by
    intro c₁ c₂ hne
    have h := tile_pairwise_disjoint h4 (show ((1 : CongruenceSubgroup.Gamma N), c₁) ≠ (1, c₂) by
      intro h; exact hne (congrArg Prod.snd h))
    simpa [Function.onFun, one_mul] using h
  rw [fundDom, integral_iUnion_fintype (fun c => ModularGroup.isOpen_fdo.measurableSet.const_smul (tileLift N c)) hdisj hf]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Set.image_smul, (measurePreserving_smul (tileLift N c) volume).setIntegral_image_emb
    (measurableEmbedding_const_smul (tileLift N c))]

theorem congruenceIntegral_eq_integral_fundDom {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {F : ℝ × ℝ → ℝ}
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, F (mobiusAct γ p) = F p)
    (hint : ∀ c : Quotient (negIdSetoid N),
      IntegrableOn (fun z => F (ofUHP z)) ((tileLift N c) • ModularGroup.fdo) volume) :
    congruenceIntegral N F = ∫ z in fundDom N, F (ofUHP z) ∂volume := by
  rw [integral_fundDom_eq_sum h4 _ hint, congruenceIntegral]
  let pr := (sl2CongruenceReduction N).rangeRestrict
  have hval (q : (sl2CongruenceReduction N).range) :
      hypIntegralD0 (fun p => F (mobiusAct (congruenceLift N q) p)) =
        ∫ z in ModularGroup.fdo, F (ofUHP ((tileLift N (Quotient.mk (negIdSetoid N) q)) • z)) ∂volume := by
    rw [hypIntegralD0_eq_setIntegral_fdo]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ => ?_
    rw [mobiusAct_ofUHP]
    let c := Quotient.mk (negIdSetoid N) q
    have hrel : (negIdSetoid N).r q c.out := Quotient.exact (Quotient.out_eq c).symm
    have hq : pr (congruenceLift N q) = q := Subtype.ext q.2.choose_spec
    have hc : pr (tileLift N c) = c.out := Subtype.ext c.out.2.choose_spec
    rcases hrel with h1 | h2
    · have hγ : congruenceLift N q * (tileLift N c)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
        rw [← sl2Red_ker_eq_gamma, MonoidHom.mem_ker]
        have : pr (congruenceLift N q * (tileLift N c)⁻¹) = 1 := by
          rw [map_mul, map_inv, hq, hc, h1, mul_inv_cancel]
        exact congrArg Subtype.val this
      have hact : (congruenceLift N q) • z =
          (congruenceLift N q * (tileLift N c)⁻¹) • ((tileLift N c) • z) := by
        rw [← mul_smul, inv_mul_cancel_right]
      rw [hact, ← mobiusAct_ofUHP, hinv _ hγ _ (ofUHP_mem_uhp _)]
    · have hγ : congruenceLift N q * (negIdM * tileLift N c)⁻¹ ∈ CongruenceSubgroup.Gamma N := by
        rw [← sl2Red_ker_eq_gamma, MonoidHom.mem_ker]
        have : pr (congruenceLift N q * (negIdM * tileLift N c)⁻¹) = 1 := by
          rw [map_mul, map_inv, map_mul, hq, hc, h2, mul_inv_cancel]
        exact congrArg Subtype.val this
      have hneg : negIdM • ((tileLift N c) • z) = (tileLift N c) • z := negIdM_smul _
      have hact : (congruenceLift N q) • z =
          (congruenceLift N q * (negIdM * tileLift N c)⁻¹) • ((tileLift N c) • z) := by
        rw [← hneg, ← mul_smul, ← mul_smul, mul_assoc (congruenceLift N q * _), inv_mul_cancel_right]
      rw [hact, ← mobiusAct_ofUHP, hinv _ hγ _ (ofUHP_mem_uhp _)]
  simp_rw [hval]
  let f : Quotient (negIdSetoid N) → ℝ := fun c =>
    ∫ z in ModularGroup.fdo, F (ofUHP ((tileLift N c) • z)) ∂volume
  have hfib (c : Quotient (negIdSetoid N)) :
      (Finset.univ.filter fun q : (sl2CongruenceReduction N).range =>
        Quotient.mk (negIdSetoid N) q = c).card = 2 := by
    have hset : Finset.univ.filter (fun q : (sl2CongruenceReduction N).range =>
        Quotient.mk (negIdSetoid N) q = c) = {c.out, pr negIdM * c.out} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      conv_lhs => rw [← Quotient.out_eq c]
      rw [Quotient.eq]; rfl
    rw [hset, Finset.card_pair]
    intro heq
    have h1 : pr negIdM = 1 := mul_right_cancel (b := c.out) (by simpa using heq.symm)
    have hmem : negIdM ∈ CongruenceSubgroup.Gamma N := by
      rw [← sl2Red_ker_eq_gamma, MonoidHom.mem_ker]; exact congrArg Subtype.val h1
    exact negIdM_not_mem_gamma h4 hmem
  have hsum : (∑ q : (sl2CongruenceReduction N).range, f (Quotient.mk (negIdSetoid N) q)) =
      2 * ∑ c : Quotient (negIdSetoid N), f c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (negIdSetoid N))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hinner : ∀ c : Quotient (negIdSetoid N),
        (∑ q ∈ Finset.univ.filter (fun q => Quotient.mk (negIdSetoid N) q = c),
          f (Quotient.mk (negIdSetoid N) q)) = 2 * f c := fun c => by
      rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
        Finset.sum_const, hfib c, nsmul_eq_mul]; norm_num
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsum]; ring

def stripSet (N : ℕ) : Set ℍ := {z : ℍ | 0 < z.re ∧ z.re ≤ (N : ℝ)}

lemma measurableSet_stripSet (N : ℕ) : MeasurableSet (stripSet N) :=
  (measurableSet_lt measurable_const UpperHalfPlane.continuous_re.measurable).inter
    (measurableSet_le UpperHalfPlane.continuous_re.measurable measurable_const)

private lemma T_zpow_smul_re_im (k : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ k) • z).re = z.re + (k : ℝ) ∧ ((ModularGroup.T ^ k) • z).im = z.im := by
  have h : (((ModularGroup.T ^ k) • z : ℍ) : ℂ) = (z : ℂ) + (k : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul,
      zero_mul, zero_add, div_one, eq_intCast, Complex.ofReal_intCast]
  exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩

theorem isFundamentalDomain_stripSet (N : ℕ) [NeZero N] :
    IsFundamentalDomain (gammaInfPlus N) (stripSet N) volume where
  nullMeasurableSet := (measurableSet_stripSet N).nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun z => by
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    let k : ℤ := ⌈(0 - z.re) / (N : ℝ)⌉ + (if (0 - z.re) / (N : ℝ) = (⌈(0 - z.re) / (N : ℝ)⌉ : ℝ) then 1 else 0)
    have hk_gt : (0 - z.re) / (N : ℝ) < (k : ℝ) := by
      dsimp [k]; split_ifs with h
      · push_cast; linarith
      · rw [add_zero]; exact lt_of_le_of_ne (Int.le_ceil _) h
    have hk_le : (k : ℝ) ≤ (0 - z.re) / (N : ℝ) + 1 := by
      dsimp [k]; split_ifs with h
      · push_cast; linarith
      · rw [add_zero]; linarith [Int.ceil_lt_add_one ((0 - z.re) / (N : ℝ))]
    refine ⟨⟨(ModularGroup.T ^ (N : ℤ)) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, ?_⟩
    have hpow : (ModularGroup.T ^ (N : ℤ)) ^ k = ModularGroup.T ^ ((N : ℤ) * k) := (zpow_mul _ _ _).symm
    change ((ModularGroup.T ^ (N : ℤ)) ^ k • z) ∈ stripSet N
    rw [hpow, stripSet, Set.mem_ofPred_eq, (T_zpow_smul_re_im _ z).1]
    push_cast
    have h1 : 0 - z.re < (N : ℝ) * (k : ℝ) := by linarith [(div_lt_iff₀ hN).mp hk_gt]
    have h2 : (N : ℝ) * (k : ℝ) ≤ (0 - z.re) + (N : ℝ) := by
      have := (le_div_iff₀ hN).mp (show (k : ℝ) - 1 ≤ (0 - z.re) / (N : ℝ) by linarith)
      linarith
    exact ⟨by linarith, by linarith⟩
  aedisjoint g₁ g₂ hne := by
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    rcases Subgroup.mem_zpowers_iff.mp g₁.2 with ⟨k₁, hk₁⟩
    rcases Subgroup.mem_zpowers_iff.mp g₂.2 with ⟨k₂, hk₂⟩
    have hre := congrArg UpperHalfPlane.re heq
    have h1 : (g₁ : SL(2, ℤ)) = ModularGroup.T ^ ((N : ℤ) * k₁) := by rw [← hk₁, ← zpow_mul]
    have h2 : (g₂ : SL(2, ℤ)) = ModularGroup.T ^ ((N : ℤ) * k₂) := by rw [← hk₂, ← zpow_mul]
    change ((g₂ : SL(2, ℤ)) • z₂).re = ((g₁ : SL(2, ℤ)) • z₁).re at hre
    rw [h1, h2, (T_zpow_smul_re_im _ z₁).1, (T_zpow_smul_re_im _ z₂).1] at hre
    push_cast at hre
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
    have hkeq : k₁ = k₂ := by
      have h1' : (k₁ - k₂ : ℤ) < 1 := by exact_mod_cast (abs_lt.mp hdiff).2
      have h2' : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast (abs_lt.mp hdiff).1
      omega
    exact hne (Subtype.ext (by rw [h1, h2, hkeq]))

def cosetRep (N : ℕ) (q : Quotient (gammaInfSetoid N)) : CongruenceSubgroup.Gamma N :=
  q.out

private lemma gamma_bijection_coset (N : ℕ) :
    Function.Bijective (fun p : gammaInfPlus N × Quotient (gammaInfSetoid N) =>
      (⟨(p.1 : SL(2, ℤ)) * (cosetRep N p.2 : SL(2, ℤ)),
        (CongruenceSubgroup.Gamma N).mul_mem (gammaInfPlus_le_gamma N p.1.2) (cosetRep N p.2).2⟩ :
        CongruenceSubgroup.Gamma N)) := by
  constructor
  · rintro ⟨τ₁, q₁⟩ ⟨τ₂, q₂⟩ heq
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    rcases Subgroup.mem_zpowers_iff.mp τ₁.2 with ⟨k₁, hk₁⟩
    rcases Subgroup.mem_zpowers_iff.mp τ₂.2 with ⟨k₂, hk₂⟩
    have hq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; apply Quotient.sound
      refine ⟨k₂ - k₁, ?_⟩
      have h1 : (τ₁ : SL(2, ℤ)) = ModularGroup.T ^ ((N : ℤ) * k₁) := by rw [← hk₁, ← zpow_mul]
      have h2 : (τ₂ : SL(2, ℤ)) = ModularGroup.T ^ ((N : ℤ) * k₂) := by rw [← hk₂, ← zpow_mul]
      rw [h1, h2] at hval
      calc (cosetRep N q₁ : SL(2, ℤ))
          = ModularGroup.T ^ (-((N : ℤ) * k₁)) * (ModularGroup.T ^ ((N : ℤ) * k₁) * (cosetRep N q₁ : SL(2, ℤ))) := by
              rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
        _ = ModularGroup.T ^ (-((N : ℤ) * k₁)) * (ModularGroup.T ^ ((N : ℤ) * k₂) * (cosetRep N q₂ : SL(2, ℤ))) := by
              rw [hval]
        _ = ModularGroup.T ^ ((N : ℤ) * (k₂ - k₁)) * (cosetRep N q₂ : SL(2, ℤ)) := by
              rw [← mul_assoc, ← zpow_add]; congr 2; ring
    subst hq
    exact Prod.ext (Subtype.ext (mul_right_cancel hval)) rfl
  · intro γ
    let q := Quotient.mk (gammaInfSetoid N) γ
    have hrel : (gammaInfSetoid N).r γ (cosetRep N q) := Quotient.exact (Quotient.out_eq q).symm
    rcases hrel with ⟨k, hk⟩
    refine ⟨⟨⟨(ModularGroup.T ^ (N : ℤ)) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, q⟩, Subtype.ext ?_⟩
    dsimp only; rw [← zpow_mul, ← hk]

theorem lintegral_fundDom_tsum_eq_strip {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (ψ : ℍ → ENNReal) (hψ_meas : Measurable ψ)
    (hψ_inv : ∀ τ : gammaInfPlus N, ∀ z : ℍ, ψ ((τ : SL(2, ℤ)) • z) = ψ z) :
    (∫⁻ z in fundDom N, ∑' q : Quotient (gammaInfSetoid N), ψ ((cosetRep N q : SL(2, ℤ)) • z) ∂volume) =
      ∫⁻ z in stripSet N, ψ z ∂volume := by
  have hF := isFundamentalDomain_fundDom N h4
  have hS := isFundamentalDomain_stripSet N
  have heq1 : (∫⁻ z in stripSet N, ψ z ∂volume) =
      ∑' γ : CongruenceSubgroup.Gamma N, ∫⁻ z in stripSet N ∩ γ • fundDom N, ψ z ∂volume :=
    hF.setLIntegral_eq_tsum ψ (stripSet N)
  rw [heq1]
  let e := Equiv.ofBijective _ (gamma_bijection_coset N)
  rw [← e.tsum_eq, tsum_prod', tsum_comm]
  rw [lintegral_tsum (f := fun q z => ψ ((cosetRep N q : SL(2, ℤ)) • z))
    (fun q => (hψ_meas.comp (measurable_const_smul (cosetRep N q : SL(2, ℤ)))).aemeasurable)]
  refine tsum_congr fun q => ?_
  have hinner (τ : gammaInfPlus N) :
      (∫⁻ z in stripSet N ∩ e (τ, q) • fundDom N, ψ z ∂volume) =
        ∫⁻ z in τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume := by
    have hset : stripSet N ∩ e (τ, q) • fundDom N =
        (τ : SL(2, ℤ)) • (τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N) := by
      rw [Set.smul_set_inter]; congr 1
      · change stripSet N = (τ : SL(2, ℤ)) • ((τ : SL(2, ℤ))⁻¹ • stripSet N)
        rw [smul_inv_smul]
      · change ((τ : SL(2, ℤ)) * (cosetRep N q : SL(2, ℤ))) • fundDom N =
          (τ : SL(2, ℤ)) • ((cosetRep N q : SL(2, ℤ)) • fundDom N)
        rw [mul_smul]
    rw [hset, ← Set.image_smul,
      ← (measurePreserving_smul (τ : SL(2, ℤ)) volume).setLIntegral_comp_emb
        (measurableEmbedding_const_smul (τ : SL(2, ℤ)))]
    refine setLIntegral_congr_fun ((measurableSet_stripSet N).const_smul _ |>.inter
      ((measurableSet_fundDom N).const_smul _)) fun z _ => hψ_inv τ z
  simp_rw [hinner]
  have hinv_tsum : (∑' τ : gammaInfPlus N,
      ∫⁻ z in τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume) =
      ∑' τ : gammaInfPlus N,
      ∫⁻ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume :=
    (Equiv.inv (gammaInfPlus N)).tsum_eq
      (fun τ => ∫⁻ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume)
  rw [hinv_tsum]
  have hsum : (∑' τ : gammaInfPlus N,
      ∫⁻ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume) =
      ∫⁻ z in (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume := by
    simpa [Set.inter_comm] using (hS.setLIntegral_eq_tsum ψ ((cosetRep N q : SL(2, ℤ)) • fundDom N)).symm
  rw [hsum, ← Set.image_smul,
    ← (measurePreserving_smul (cosetRep N q : SL(2, ℤ)) volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul (cosetRep N q : SL(2, ℤ)))]

theorem integral_fundDom_tsum_eq_strip {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {ψ : ℍ → ℂ} (hψ_meas : Measurable ψ)
    (hψ_inv : ∀ τ : gammaInfPlus N, ∀ z : ℍ, ψ ((τ : SL(2, ℤ)) • z) = ψ z)
    (hψ_int : IntegrableOn ψ (stripSet N) volume) :
    (∫ z in fundDom N, ∑' q : Quotient (gammaInfSetoid N), ψ ((cosetRep N q : SL(2, ℤ)) • z) ∂volume) =
      ∫ z in stripSet N, ψ z ∂volume := by
  have hF := isFundamentalDomain_fundDom N h4
  have hS := isFundamentalDomain_stripSet N
  have hnorm_fin : (∑' q : Quotient (gammaInfSetoid N),
      ∫⁻ z in fundDom N, ‖ψ ((cosetRep N q : SL(2, ℤ)) • z)‖ₑ ∂volume) < ⊤ := by
    have hts : (∑' q : Quotient (gammaInfSetoid N),
        ∫⁻ z in fundDom N, ‖ψ ((cosetRep N q : SL(2, ℤ)) • z)‖ₑ ∂volume) =
        ∫⁻ z in fundDom N, ∑' q : Quotient (gammaInfSetoid N), ‖ψ ((cosetRep N q : SL(2, ℤ)) • z)‖ₑ ∂volume :=
      (lintegral_tsum (fun q => (hψ_meas.eNorm.comp (measurable_const_smul (cosetRep N q : SL(2, ℤ)))).aemeasurable)).symm
    rw [hts, lintegral_fundDom_tsum_eq_strip h4 (fun z => ‖ψ z‖ₑ) hψ_meas.eNorm
      (fun τ z => by rw [hψ_inv τ z])]
    exact hψ_int.2
  rw [integral_tsum (f := fun q z => ψ ((cosetRep N q : SL(2, ℤ)) • z))
    (fun q => (hψ_meas.comp (measurable_const_smul _)).aestronglyMeasurable) hnorm_fin.ne]
  have heq1 : (∫ z in stripSet N, ψ z ∂volume) =
      ∑' γ : CongruenceSubgroup.Gamma N, ∫ z in stripSet N ∩ γ • fundDom N, ψ z ∂volume :=
    hF.setIntegral_eq_tsum hψ_int
  rw [heq1]
  let e := Equiv.ofBijective _ (gamma_bijection_coset N)
  have hsum_e : Summable (fun p : gammaInfPlus N × Quotient (gammaInfSetoid N) =>
      ∫ z in stripSet N ∩ e p • fundDom N, ψ z ∂volume) := by
    refine Summable.of_norm_bounded (g := fun p =>
        ∫ z in stripSet N ∩ e p • fundDom N, ‖ψ z‖ ∂volume) ?_
      (fun p => norm_integral_le_integral_norm _)
    have hsu : Summable (fun γ : CongruenceSubgroup.Gamma N =>
        ∫ z in stripSet N ∩ γ • fundDom N, ‖ψ z‖ ∂volume) := by
      refine summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (c := ∫ z in stripSet N, ‖ψ z‖ ∂volume) fun s => ?_
      have hdisj : Set.Pairwise (s : Set (CongruenceSubgroup.Gamma N))
          (Function.onFun Disjoint fun γ => stripSet N ∩ γ • fundDom N) := fun γ₁ _ γ₂ _ hne =>
        Disjoint.mono Set.inter_subset_right Set.inter_subset_right (fundDom_disjoint h4 hne)
      rw [← integral_biUnion_finset s
        (fun γ _ => (measurableSet_stripSet N).inter ((measurableSet_fundDom N).const_smul _))
        hdisj (fun γ _ => IntegrableOn.mono_set hψ_int.norm Set.inter_subset_left)]
      exact setIntegral_mono_set hψ_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun z hz => by
          rcases Set.mem_iUnion₂.mp hz with ⟨_, _, h1, _⟩; exact h1)
    exact hsu.comp_injective e.injective
  have hsum_swap : Summable (fun p : Quotient (gammaInfSetoid N) × gammaInfPlus N =>
      ∫ z in stripSet N ∩ e (p.2, p.1) • fundDom N, ψ z ∂volume) :=
    hsum_e.comp_injective (Equiv.prodComm _ _).injective
  rw [← e.tsum_eq, ← (Equiv.prodComm _ _).tsum_eq]
  simp only [Equiv.prodComm_apply, Prod.swap]
  rw [hsum_swap.tsum_prod' (fun b => hsum_swap.comp_injective (Prod.mk_right_injective b))]
  refine tsum_congr fun q => ?_
  have hinner (τ : gammaInfPlus N) :
      (∫ z in stripSet N ∩ e (τ, q) • fundDom N, ψ z ∂volume) =
        ∫ z in τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume := by
    have hset : stripSet N ∩ e (τ, q) • fundDom N =
        (τ : SL(2, ℤ)) • (τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N) := by
      rw [Set.smul_set_inter]; congr 1
      · change stripSet N = (τ : SL(2, ℤ)) • ((τ : SL(2, ℤ))⁻¹ • stripSet N); rw [smul_inv_smul]
      · change ((τ : SL(2, ℤ)) * (cosetRep N q : SL(2, ℤ))) • fundDom N = _; rw [mul_smul]
    rw [hset, ← Set.image_smul,
      (measurePreserving_smul (τ : SL(2, ℤ)) volume).setIntegral_image_emb
        (measurableEmbedding_const_smul (τ : SL(2, ℤ)))]
    refine setIntegral_congr_fun ((measurableSet_stripSet N).const_smul _ |>.inter
      ((measurableSet_fundDom N).const_smul _)) fun z _ => hψ_inv τ z
  simp_rw [hinner]
  have hinv_tsum : (∑' τ : gammaInfPlus N,
      ∫ z in τ⁻¹ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume) =
      ∑' τ : gammaInfPlus N,
      ∫ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume :=
    (Equiv.inv (gammaInfPlus N)).tsum_eq
      (fun τ => ∫ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume)
  rw [hinv_tsum]
  have hint_q : IntegrableOn ψ ((cosetRep N q : SL(2, ℤ)) • fundDom N) volume := by
    refine ⟨hψ_meas.aestronglyMeasurable, ?_⟩
    have hle : (∫⁻ z in (cosetRep N q : SL(2, ℤ)) • fundDom N, ‖ψ z‖ₑ ∂volume) ≤
        ∑' q' : Quotient (gammaInfSetoid N), ∫⁻ z in fundDom N, ‖ψ ((cosetRep N q' : SL(2, ℤ)) • z)‖ₑ ∂volume := by
      rw [← Set.image_smul, ← (measurePreserving_smul (cosetRep N q : SL(2, ℤ)) volume).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _)]
      exact le_tsum (fun q' => ∫⁻ z in fundDom N, ‖ψ ((cosetRep N q' : SL(2, ℤ)) • z)‖ₑ ∂volume) q
    exact lt_of_le_of_lt hle hnorm_fin
  have hsum : (∑' τ : gammaInfPlus N,
      ∫ z in τ • stripSet N ∩ (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume) =
      ∫ z in (cosetRep N q : SL(2, ℤ)) • fundDom N, ψ z ∂volume := by
    simpa [Set.inter_comm] using (hS.setIntegral_eq_tsum hint_q).symm
  rw [hsum, ← Set.image_smul,
    (measurePreserving_smul (cosetRep N q : SL(2, ℤ)) volume).setIntegral_image_emb
      (measurableEmbedding_const_smul (cosetRep N q : SL(2, ℤ)))]

theorem integral_stripSet_eq_iterated {N : ℕ} (F : ℍ → ℂ)
    (hF : IntegrableOn F (stripSet N) volume) :
    (∫ z in stripSet N, F z ∂volume) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) N,
        (if hy : 0 < y then F ⟨⟨x, y⟩, hy⟩ / (y : ℂ) ^ 2 else 0) := by
  rw [integral_uhp_eq_realProd (stripSet N) (measurableSet_stripSet N)]
  have him : ofUHP '' stripSet N = Ioc (0 : ℝ) N ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x, y⟩; constructor
    · rintro ⟨z, ⟨h1, h2⟩, h⟩; cases h; exact ⟨⟨h1, h2⟩, z.im_pos⟩
    · rintro ⟨⟨h1, h2⟩, hy⟩; exact ⟨⟨⟨x, y⟩, hy⟩, ⟨h1, h2⟩, rfl⟩
  rw [him]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      (p.2 ^ 2)⁻¹ • (if hp : 0 < p.2 then F ⟨⟨p.1, p.2⟩, hp⟩ else 0))
      ((volume.restrict (Ioc (0 : ℝ) N)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← him]
    have h1 : (volume : Measure ℍ).restrict (stripSet N) =
        ((volume.comap UpperHalfPlane.coe).restrict (stripSet N)).withDensity
          fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
      rw [UpperHalfPlane.volume_def, restrict_withDensity (measurableSet_stripSet N)]
    have hF' : Integrable F (((volume.comap UpperHalfPlane.coe).restrict (stripSet N)).withDensity
        fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2)) := by
      rwa [← h1]
    have hdens_meas : Measurable (fun z : ℍ => (↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) : ENNReal)) := by
      have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
        (ENNReal.continuous_ofReal.comp
          ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
      convert hmeas using 1; ext z
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
    have h2 := (integrable_withDensity_iff_integrable_smul₀' hdens_meas.aemeasurable
      (Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top)).mp hF'
    have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    have h3 : IntegrableOn (fun z : ℂ => if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • F ⟨z, hz⟩ else 0)
        (UpperHalfPlane.coe '' stripSet N) volume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
        ← (hmp.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe (stripSet N)).integrable_comp_emb
          UpperHalfPlane.measurableEmbedding_coe]
      exact h2.congr (Filter.Eventually.of_forall fun z => by simp [z.im_pos, one_div])
    have heq : ofUHP '' stripSet N = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' stripSet N) := by
      ext p; simp [ofUHP, Set.mem_image]
    change Integrable _ (volume.restrict (ofUHP '' stripSet N))
    rw [heq, ← (Complex.volume_preserving_equiv_real_prod.restrict_image_emb
      Complex.measurableEquivRealProd.measurableEmbedding _).integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    exact h3.congr (Filter.Eventually.of_forall fun z => by simp)
  rw [show (volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) N ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict (Ioc (0 : ℝ) N)).prod (volume.restrict (Ioi (0 : ℝ))) from
    (Measure.prod_restrict _ _).symm, integral_prod_symm _ hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  have hy' : 0 < y := hy
  simp only [hy', dite_true, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl

/-! ### 2. Sobolev Hilbert Space `SobH N`, Rellich Compactness, Cusp Hardy, and Minimizer -/

def partialX (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ v p (1, 0)
def partialY (v : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ v p (0, 1)

def hypGradInner (v w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((p.2 ^ 2 : ℝ) : ℂ) * (star (partialX v p) * partialX w p + star (partialY v p) * partialY w p)

theorem hypGradInner_comp_mobius (g : SL(2, ℤ)) (v w : ℝ × ℝ → ℂ) {p : ℝ × ℝ}
    (hp : p ∈ upperHalfPlaneSet)
    (hv : DifferentiableAt ℝ v (mobiusAct g p)) (hw : DifferentiableAt ℝ w (mobiusAct g p)) :
    hypGradInner v w (mobiusAct g p) =
      hypGradInner (fun q => v (mobiusAct g q)) (fun q => w (mobiusAct g q)) p := by
  let z : ℂ := Complex.equivRealProdCLM.symm p
  let α : ℂ := 1 / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2
  have hden : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = mobiusDenom g p := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.add_im, Complex.mul_im, Complex.equivRealProdCLM_symm_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mobiusDenom, z]; ring
  have hcz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := fun h0 => by
    have hpos : 0 < mobiusDenom g p := by
      unfold mobiusDenom
      by_cases hc : g 1 0 = 0
      · have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
        have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
        simp [hc, hd]
      · have : (g 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
        have : 0 < p.2 := hp; positivity
    rw [← hden, h0, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hmob : HasFDerivAt (mobiusAct g)
      (Complex.equivRealProdCLM.toContinuousLinearMap.comp
        ((ContinuousLinearMap.mulLeftRight ℝ ℂ α 1).comp
          Complex.equivRealProdCLM.symm.toContinuousLinearMap)) p := by
    have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.property
    have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by exact_mod_cast hdetZ
    let M : ℂ → ℂ := fun u => ((g 0 0 : ℂ) * u + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * u + (g 1 1 : ℂ))
    have hM : HasDerivAt M α z := by
      have h1 : HasDerivAt (fun u : ℂ => (g 0 0 : ℂ) * u + (g 0 1 : ℂ)) (g 0 0 : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (g 0 0 : ℂ)).add_const (g 0 1 : ℂ)
      have h2 : HasDerivAt (fun u : ℂ => (g 1 0 : ℂ) * u + (g 1 1 : ℂ)) (g 1 0 : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (g 1 0 : ℂ)).add_const (g 1 1 : ℂ)
      convert h1.div h2 hcz using 1; dsimp [α]; congr 1; linear_combination -hdet
    have hMf : HasFDerivAt M (ContinuousLinearMap.mulLeftRight ℝ ℂ α 1) z := by
      convert (hM.hasFDerivAt).restrictScalars ℝ using 1
      ext u; simp [ContinuousLinearMap.mulLeftRight_apply, mul_comm]
    refine (Complex.equivRealProdCLM.hasFDerivAt.comp p
      (hMf.comp p Complex.equivRealProdCLM.symm.hasFDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq
    have hq_uhp : q = ofUHP ⟨⟨q.1, q.2⟩, hq⟩ := rfl
    have := mobiusAct_ofUHP g ⟨⟨q.1, q.2⟩, hq⟩
    dsimp [Function.comp, M]
    rw [hq_uhp, this, ofUHP_eq_equivRealProd]
    have hq2 : Complex.equivRealProdCLM.symm (ofUHP ⟨⟨q.1, q.2⟩, hq⟩) = ((⟨⟨q.1, q.2⟩, hq⟩ : ℍ) : ℂ) := by
      apply Complex.ext <;> simp [ofUHP]
    rw [hq2, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [mul_comm]
  have hchain (f : ℝ × ℝ → ℂ) (hf : DifferentiableAt ℝ f (mobiusAct g p)) :
      partialX (fun q => f (mobiusAct g q)) p =
        (α.re : ℂ) * partialX f (mobiusAct g p) + (α.im : ℂ) * partialY f (mobiusAct g p) ∧
      partialY (fun q => f (mobiusAct g q)) p =
        ((-α.im : ℝ) : ℂ) * partialX f (mobiusAct g p) + (α.re : ℂ) * partialY f (mobiusAct g p) := by
    have hfd : fderiv ℝ (fun q => f (mobiusAct g q)) p =
        (fderiv ℝ f (mobiusAct g p)).comp
          (Complex.equivRealProdCLM.toContinuousLinearMap.comp
            ((ContinuousLinearMap.mulLeftRight ℝ ℂ α 1).comp
              Complex.equivRealProdCLM.symm.toContinuousLinearMap)) := by
      simpa [Function.comp_def] using (hf.hasFDerivAt.comp p hmob).fderiv
    constructor
    · unfold partialX partialY; rw [hfd]
      have hs : Complex.equivRealProdCLM.symm ((1, 0) : ℝ × ℝ) = 1 := Complex.ext rfl rfl
      have hv1 : Complex.equivRealProdCLM α = α.re • ((1, 0) : ℝ × ℝ) + α.im • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.mulLeftRight_apply, hs, mul_one, hv1, map_add, map_smul, Complex.real_smul]
    · unfold partialX partialY; rw [hfd]
      have hs : Complex.equivRealProdCLM.symm ((0, 1) : ℝ × ℝ) = Complex.I := Complex.ext rfl rfl
      have hv2 : Complex.equivRealProdCLM (α * Complex.I) =
          (-α.im) • ((1, 0) : ℝ × ℝ) + α.re • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.mulLeftRight_apply, hs, mul_one, hv2, map_add, map_smul, Complex.real_smul]
  have hnorm : α.re ^ 2 + α.im ^ 2 = 1 / (mobiusDenom g p) ^ 2 := by
    have : Complex.normSq α = α.re ^ 2 + α.im ^ 2 := by simp [Complex.normSq_apply, sq]
    rw [← this]; simp [α, hden]
  obtain ⟨hv1, hv2⟩ := hchain v hv
  obtain ⟨hw1, hw2⟩ := hchain w hw
  unfold hypGradInner
  rw [hv1, hv2, hw1, hw2]
  have hnormC : ((α.re : ℂ) ^ 2 + (α.im : ℂ) ^ 2) = 1 / ((mobiusDenom g p : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  have hmob2 : (mobiusAct g p).2 = p.2 / mobiusDenom g p := rfl
  rw [hmob2]
  simp only [star_add, star_mul', RCLike.star_def, map_neg, Complex.conj_ofReal, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_pow]
  have halg : ∀ a b vx vy wx wy : ℂ,
      (a * vx + b * vy) * (a * wx + b * wy) + (-b * vx + a * vy) * (-b * wx + a * wy) =
        (a ^ 2 + b ^ 2) * (vx * wx + vy * wy) := fun _ _ _ _ _ _ => by ring
  rw [halg, hnormC]
  have hden0 : ((mobiusDenom g p : ℝ) : ℂ) ≠ 0 := by
    have : Complex.normSq ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ≠ 0 := (Complex.normSq_pos.mpr hcz).ne'
    rw [hden] at this; exact Complex.ofReal_ne_zero.mpr this
  field_simp [hden0]

def IsTestFn (N : ℕ) (v : ℝ × ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ v upperHalfPlaneSet ∧
  (∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, v (mobiusAct γ p) = v p) ∧
  (∃ R : ℝ, 0 < R ∧ ∀ g : SL(2, ℤ), ∀ p : ℝ × ℝ, R ≤ p.2 → v (mobiusAct g p) = 0) ∧
  (∫ z in fundDom N, v (ofUHP z) ∂volume) = 0

theorem isTestFn_bounded_and_grad {N : ℕ} [NeZero N] {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ,
      ‖v (ofUHP z)‖ ≤ M ∧
      ‖(z.im : ℂ) * partialX v (ofUHP z)‖ ≤ M ∧
      ‖(z.im : ℂ) * partialY v (ofUHP z)‖ ≤ M := by
  obtain ⟨hsm, hinv, ⟨R, hR, hvan⟩, _⟩ := hv
  let K : Set (ℝ × ℝ) := Icc (-1 / 2) (1 / 2) ×ˢ Icc (1 / 2) (max R 1)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ upperHalfPlaneSet := fun p hp => by show 0 < p.2; linarith [hp.2.1]
  have hcont_g (c : Quotient (negIdSetoid N)) :
      ContinuousOn (fun p : ℝ × ℝ =>
        max ‖v (mobiusAct (tileLift N c) p)‖
          (Real.sqrt (hypGradInner v v (mobiusAct (tileLift N c) p)).re)) K := by
    have hm : ContDiffOn ℝ ∞ (fun p => v (mobiusAct (tileLift N c) p)) upperHalfPlaneSet := by
      refine hsm.comp ?_ (fun p hp => by
        rw [show p = ofUHP ⟨⟨p.1, p.2⟩, hp⟩ from rfl, mobiusAct_ofUHP]; exact ofUHP_mem_uhp _)
      have hden : ContDiff ℝ ∞ (mobiusDenom (tileLift N c)) := by unfold mobiusDenom; fun_prop
      have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
          (((tileLift N c) 0 0 : ℝ) * p.1 + ((tileLift N c) 0 1 : ℝ)) *
            (((tileLift N c) 1 0 : ℝ) * p.1 + ((tileLift N c) 1 1 : ℝ)) +
            ((tileLift N c) 0 0 : ℝ) * ((tileLift N c) 1 0 : ℝ) * p.2 ^ 2) := by fun_prop
      have hpos : ∀ p ∈ upperHalfPlaneSet, mobiusDenom (tileLift N c) p ≠ 0 := fun p hp => by
        have h1 : mobiusAct (tileLift N c) p = ofUHP ((tileLift N c) • ⟨⟨p.1, p.2⟩, hp⟩) :=
          mobiusAct_ofUHP _ ⟨⟨p.1, p.2⟩, hp⟩
        have h2 := congrArg Prod.snd h1
        change p.2 / mobiusDenom (tileLift N c) p = ((tileLift N c) • (⟨⟨p.1, p.2⟩, hp⟩ : ℍ)).im at h2
        intro h0; rw [h0, div_zero] at h2; linarith [((tileLift N c) • (⟨⟨p.1, p.2⟩, hp⟩ : ℍ)).im_pos]
      exact (hnum.contDiffOn.div hden.contDiffOn hpos).prodMk
        (contDiff_snd.contDiffOn.div hden.contDiffOn hpos)
    have hfd : ContinuousOn (fderiv ℝ (fun p => v (mobiusAct (tileLift N c) p))) upperHalfPlaneSet :=
      (hm.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (by simp))
    have hgrad_eq : ∀ p ∈ K, (hypGradInner v v (mobiusAct (tileLift N c) p)).re =
        p.2 ^ 2 * (‖partialX (fun q => v (mobiusAct (tileLift N c) q)) p‖ ^ 2 +
          ‖partialY (fun q => v (mobiusAct (tileLift N c) q)) p‖ ^ 2) := fun p hp => by
      have hp' := hK_sub hp
      have hdiff : DifferentiableAt ℝ v (mobiusAct (tileLift N c) p) :=
        (hsm.differentiableOn (by simp)).differentiableAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds (by
            rw [show p = ofUHP ⟨⟨p.1, p.2⟩, hp'⟩ from rfl, mobiusAct_ofUHP]; exact ofUHP_mem_uhp _))
      rw [hypGradInner_comp_mobius (tileLift N c) v v hp' hdiff hdiff]
      unfold hypGradInner
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add]
    refine ContinuousOn.sup ((hm.continuousOn.mono hK_sub).norm)
      ((ContinuousOn.congr ?_ hgrad_eq).sqrt)
    have hcx : ContinuousOn (partialX (fun q => v (mobiusAct (tileLift N c) q))) K :=
      (hfd.mono hK_sub).clm_apply continuousOn_const
    have hcy : ContinuousOn (partialY (fun q => v (mobiusAct (tileLift N c) q))) K :=
      (hfd.mono hK_sub).clm_apply continuousOn_const
    exact (continuousOn_snd.pow 2).mul ((hcx.norm.pow 2).add (hcy.norm.pow 2))
  have hbd_c (c : Quotient (negIdSetoid N)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
      max ‖v (mobiusAct (tileLift N c) p)‖
        (Real.sqrt (hypGradInner v v (mobiusAct (tileLift N c) p)).re) ≤ M := by
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hcont_g c)
    exact ⟨max M 0, le_max_right _ _, fun p hp =>
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM p hp).trans (le_max_left _ _))⟩
  choose Mc hMc0 hMc using hbd_c
  let M : ℝ := ∑ c : Quotient (negIdSetoid N), Mc c
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun c _ => hMc0 c
  refine ⟨M, hM0, fun z => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨γ, c, hcases⟩ := sl2_eq_gamma_mul_tile N g⁻¹
  have hz_eq : z = (γ : SL(2, ℤ)) • ((tileLift N c) • (g • z)) := by
    rcases hcases with h | h
    · rw [← mul_smul, ← h, inv_smul_smul]
    · have hneg_smul : negIdM • (tileLift N c • (g • z)) = tileLift N c • (g • z) := negIdM_smul _
      rw [← hneg_smul, ← mul_smul, ← mul_smul, ← h, inv_smul_smul]
  set w : ℍ := g • z
  have hinv_grad : (hypGradInner v v (ofUHP z)).re =
      (hypGradInner v v (mobiusAct (tileLift N c) (ofUHP w))).re := by
    have hdiff1 : DifferentiableAt ℝ v (ofUHP z) :=
      (hsm.differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
    have hz_mob : ofUHP z = mobiusAct (γ : SL(2, ℤ)) (mobiusAct (tileLift N c) (ofUHP w)) := by
      rw [mobiusAct_ofUHP, mobiusAct_ofUHP, ← hz_eq]
    have hfd_eq : fderiv ℝ (fun q => v (mobiusAct (γ : SL(2, ℤ)) q)) (mobiusAct (tileLift N c) (ofUHP w)) =
        fderiv ℝ v (mobiusAct (tileLift N c) (ofUHP w)) :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (by rw [mobiusAct_ofUHP]; exact ofUHP_mem_uhp _))
        fun q hq => hinv _ γ.2 q hq)
    rw [hz_mob, hypGradInner_comp_mobius (γ : SL(2, ℤ)) v v (by rw [mobiusAct_ofUHP]; exact ofUHP_mem_uhp _)
      (hz_mob ▸ hdiff1) (hz_mob ▸ hdiff1)]
    unfold hypGradInner partialX partialY; rw [hfd_eq]
  have hv_eq : v (ofUHP z) = v (mobiusAct (tileLift N c) (ofUHP w)) := by
    rw [hz_eq, ← mobiusAct_ofUHP, hinv _ γ.2 _ (ofUHP_mem_uhp _), mobiusAct_ofUHP]
  have hre_sq : (hypGradInner v v (ofUHP z)).re =
      ‖(z.im : ℂ) * partialX v (ofUHP z)‖ ^ 2 + ‖(z.im : ℂ) * partialY v (ofUHP z)‖ ^ 2 := by
    unfold hypGradInner
    simp only [Complex.mul_re,
      Complex.add_re, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg z.im_pos.le, mul_pow]
    dsimp [ofUHP]; norm_cast; ring
  by_cases hwR : R < w.im
  · have h0 : v (mobiusAct (tileLift N c) (ofUHP w)) = 0 := hvan (tileLift N c) (ofUHP w) hwR.le
    have hgrad0 : (hypGradInner v v (mobiusAct (tileLift N c) (ofUHP w))).re = 0 := by
      have hdiff : DifferentiableAt ℝ v (mobiusAct (tileLift N c) (ofUHP w)) :=
        (hsm.differentiableOn (by simp)).differentiableAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds (by rw [mobiusAct_ofUHP]; exact ofUHP_mem_uhp _))
      rw [hypGradInner_comp_mobius (tileLift N c) v v (ofUHP_mem_uhp w) hdiff hdiff]
      have hev : (fun q => v (mobiusAct (tileLift N c) q)) =ᶠ[𝓝 (ofUHP w)] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hwR] with q hq
        exact hvan (tileLift N c) q (le_of_lt hq)
      have hfd0 : fderiv ℝ (fun q => v (mobiusAct (tileLift N c) q)) (ofUHP w) = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
      simp [hypGradInner, partialX, partialY, hfd0]
    rw [hinv_grad, hgrad0] at hre_sq
    have hx0 : ‖(z.im : ℂ) * partialX v (ofUHP z)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖(z.im : ℂ) * partialY v (ofUHP z)‖]) (sq_nonneg _))
    have hy0 : ‖(z.im : ℂ) * partialY v (ofUHP z)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ‖(z.im : ℂ) * partialX v (ofUHP z)‖]) (sq_nonneg _))
    exact ⟨by rw [hv_eq, h0, norm_zero]; exact hM0, hx0 ▸ hM0, hy0 ▸ hM0⟩
  · push Not at hwR
    have hmemK : ofUHP w ∈ K := by
      have hre := abs_le.mp hg.2
      have him : 1 / 2 ≤ w.im := by
        have hns : 1 ≤ w.re ^ 2 + w.im ^ 2 := by simpa [Complex.normSq_apply, sq] using hg.1
        nlinarith [w.im_pos]
      exact ⟨⟨by dsimp [ofUHP]; linarith [hre.1], by dsimp [ofUHP]; linarith [hre.2]⟩,
        ⟨him, hwR.trans (le_max_left R 1)⟩⟩
    have hleM := (hMc c (ofUHP w) hmemK).trans (Finset.single_le_sum (fun d _ => hMc0 d) (Finset.mem_univ c))
    refine ⟨hv_eq ▸ (le_max_left _ _).trans hleM, ?_, ?_⟩
    · have hsq : ‖(z.im : ℂ) * partialX v (ofUHP z)‖ ^ 2 ≤ (hypGradInner v v (ofUHP z)).re := by
        rw [hre_sq]; linarith [sq_nonneg ‖(z.im : ℂ) * partialY v (ofUHP z)‖]
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), hinv_grad] at this
      exact this.trans ((le_max_right _ _).trans hleM)
    · have hsq : ‖(z.im : ℂ) * partialY v (ofUHP z)‖ ^ 2 ≤ (hypGradInner v v (ofUHP z)).re := by
        rw [hre_sq]; linarith [sq_nonneg ‖(z.im : ℂ) * partialX v (ofUHP z)‖]
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), hinv_grad] at this
      exact this.trans ((le_max_right _ _).trans hleM)

abbrev AmbH (N : ℕ) := PiLp 2 (fun _ : Fin 3 => Lp ℂ 2 (hypMeas N))

theorem isTestFn_memLp {N : ℕ} [NeZero N] {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    MemLp (fun z : ℍ => v (ofUHP z)) 2 (hypMeas N) ∧
    MemLp (fun z : ℍ => (z.im : ℂ) * partialX v (ofUHP z)) 2 (hypMeas N) ∧
    MemLp (fun z : ℍ => (z.im : ℂ) * partialY v (ofUHP z)) 2 (hypMeas N) := by
  obtain ⟨M, _, hM⟩ := isTestFn_bounded_and_grad hv
  have hcont_ofUHP : Continuous ofUHP := UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  have hcont0 : Continuous (fun z : ℍ => v (ofUHP z)) :=
    hv.1.continuousOn.comp_continuous hcont_ofUHP ofUHP_mem_uhp
  have hfd : ContinuousOn (fderiv ℝ v) upperHalfPlaneSet :=
    hv.1.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (by simp)
  have hcont1 : Continuous (fun z : ℍ => (z.im : ℂ) * partialX v (ofUHP z)) :=
    (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
      ((hfd.clm_apply continuousOn_const).comp_continuous hcont_ofUHP ofUHP_mem_uhp)
  have hcont2 : Continuous (fun z : ℍ => (z.im : ℂ) * partialY v (ofUHP z)) :=
    (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul
      ((hfd.clm_apply continuousOn_const).comp_continuous hcont_ofUHP ofUHP_mem_uhp)
  exact ⟨MemLp.of_bound hcont0.aestronglyMeasurable M (Filter.Eventually.of_forall fun z => (hM z).1),
    MemLp.of_bound hcont1.aestronglyMeasurable M (Filter.Eventually.of_forall fun z => (hM z).2.1),
    MemLp.of_bound hcont2.aestronglyMeasurable M (Filter.Eventually.of_forall fun z => (hM z).2.2)⟩

def embedTest (N : ℕ) [NeZero N] (v : ℝ × ℝ → ℂ) (hv : IsTestFn N v) : AmbH N :=
  WithLp.toLp 2 ![(isTestFn_memLp hv).1.toLp _, (isTestFn_memLp hv).2.1.toLp _,
    (isTestFn_memLp hv).2.2.toLp _]

lemma isTestFn_zero (N : ℕ) : IsTestFn N 0 :=
  ⟨contDiffOn_const, fun _ _ _ _ => rfl, ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, by simp⟩

lemma isTestFn_add {N : ℕ} [NeZero N] {v w : ℝ × ℝ → ℂ} (hv : IsTestFn N v) (hw : IsTestFn N w) :
    IsTestFn N (v + w) := by
  obtain ⟨Rv, hRv, hvv⟩ := hv.2.2.1
  obtain ⟨Rw, hRw, hvw⟩ := hw.2.2.1
  refine ⟨hv.1.add hw.1, fun γ hγ p hp => by simp [hv.2.1 γ hγ p hp, hw.2.1 γ hγ p hp],
    ⟨max Rv Rw, lt_of_lt_of_le hRv (le_max_left _ _), fun g p hp => by
      simp [hvv g p ((le_max_left _ _).trans hp), hvw g p ((le_max_right _ _).trans hp)]⟩, ?_⟩
  have h1 : IntegrableOn (fun z => v (ofUHP z)) (fundDom N) volume :=
    (isTestFn_memLp hv).1.integrable one_le_two
  have h2 : IntegrableOn (fun z => w (ofUHP z)) (fundDom N) volume :=
    (isTestFn_memLp hw).1.integrable one_le_two
  simp [Pi.add_apply, integral_add h1 h2, hv.2.2.2, hw.2.2.2]

lemma isTestFn_smul {N : ℕ} (c : ℂ) {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    IsTestFn N (c • v) := by
  obtain ⟨R, hR, hvv⟩ := hv.2.2.1
  refine ⟨contDiffOn_const.smul hv.1, fun γ hγ p hp => by simp [hv.2.1 γ hγ p hp],
    ⟨R, hR, fun g p hp => by simp [hvv g p hp]⟩, by
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hv.2.2.2, mul_zero]⟩

lemma isTestFn_star {N : ℕ} {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    IsTestFn N (fun p => star (v p)) := by
  obtain ⟨R, hR, hvv⟩ := hv.2.2.1
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn hv.1,
    fun γ hγ p hp => by simp [hv.2.1 γ hγ p hp],
    ⟨R, hR, fun g p hp => by simp [hvv g p hp]⟩, ?_⟩
  simpa [RCLike.star_def, integral_conj] using congrArg (starRingEnd ℂ) hv.2.2.2

def testSubmodule (N : ℕ) [NeZero N] : Submodule ℂ (AmbH N) where
  carrier := {x | ∃ (v : ℝ × ℝ → ℂ) (hv : IsTestFn N v), x = embedTest N v hv}
  zero_mem' := ⟨0, isTestFn_zero N, by
    ext i : 1; fin_cases i
    · apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_zero N)).1,
        Lp.coeFn_zero ℂ 2 (hypMeas N)] with z hz1 hz2
      change (0 : Lp ℂ 2 (hypMeas N)) z = ((isTestFn_memLp (isTestFn_zero N)).1.toLp _) z
      rw [hz1, hz2]; rfl
    · apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_zero N)).2.1,
        Lp.coeFn_zero ℂ 2 (hypMeas N)] with z hz1 hz2
      change (0 : Lp ℂ 2 (hypMeas N)) z = ((isTestFn_memLp (isTestFn_zero N)).2.1.toLp _) z
      rw [hz1, hz2]; simp [partialX]
    · apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_zero N)).2.2,
        Lp.coeFn_zero ℂ 2 (hypMeas N)] with z hz1 hz2
      change (0 : Lp ℂ 2 (hypMeas N)) z = ((isTestFn_memLp (isTestFn_zero N)).2.2.toLp _) z
      rw [hz1, hz2]; simp [partialY]⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
    refine ⟨v + w, isTestFn_add hv hw, ?_⟩
    have hdv (z : ℍ) : DifferentiableAt ℝ v (ofUHP z) :=
      (hv.1.differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
    have hdw (z : ℍ) : DifferentiableAt ℝ w (ofUHP z) :=
      (hw.1.differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
    ext i : 1; fin_cases i
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add ((isTestFn_memLp hv).1.toLp _) ((isTestFn_memLp hw).1.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).1, MemLp.coeFn_toLp (isTestFn_memLp hw).1,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_add hv hw)).1] with z hadd h1 h2 h3
      change ((isTestFn_memLp hv).1.toLp _ + (isTestFn_memLp hw).1.toLp _) z =
        ((isTestFn_memLp (isTestFn_add hv hw)).1.toLp _) z
      rw [hadd, Pi.add_apply, h1, h2, h3]; rfl
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add ((isTestFn_memLp hv).2.1.toLp _) ((isTestFn_memLp hw).2.1.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).2.1, MemLp.coeFn_toLp (isTestFn_memLp hw).2.1,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_add hv hw)).2.1] with z hadd h1 h2 h3
      change ((isTestFn_memLp hv).2.1.toLp _ + (isTestFn_memLp hw).2.1.toLp _) z =
        ((isTestFn_memLp (isTestFn_add hv hw)).2.1.toLp _) z
      rw [hadd, Pi.add_apply, h1, h2, h3]
      simp only [partialX, fderiv_add (hdv z) (hdw z), add_apply, mul_add]
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add ((isTestFn_memLp hv).2.2.toLp _) ((isTestFn_memLp hw).2.2.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).2.2, MemLp.coeFn_toLp (isTestFn_memLp hw).2.2,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_add hv hw)).2.2] with z hadd h1 h2 h3
      change ((isTestFn_memLp hv).2.2.toLp _ + (isTestFn_memLp hw).2.2.toLp _) z =
        ((isTestFn_memLp (isTestFn_add hv hw)).2.2.toLp _) z
      rw [hadd, Pi.add_apply, h1, h2, h3]
      simp only [partialY, fderiv_add (hdv z) (hdw z), add_apply, mul_add]
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    refine ⟨c • v, isTestFn_smul c hv, ?_⟩
    have hdv (z : ℍ) : DifferentiableAt ℝ v (ofUHP z) :=
      (hv.1.differentiableOn (by simp)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
    ext i : 1; fin_cases i
    · apply Lp.ext
      filter_upwards [Lp.coeFn_smul c ((isTestFn_memLp hv).1.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).1,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).1] with z hs h1 h2
      change (c • (isTestFn_memLp hv).1.toLp _) z = ((isTestFn_memLp (isTestFn_smul c hv)).1.toLp _) z
      rw [hs, Pi.smul_apply, h1, h2]; rfl
    · apply Lp.ext
      filter_upwards [Lp.coeFn_smul c ((isTestFn_memLp hv).2.1.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).2.1,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).2.1] with z hs h1 h2
      change (c • (isTestFn_memLp hv).2.1.toLp _) z = ((isTestFn_memLp (isTestFn_smul c hv)).2.1.toLp _) z
      have hfd : fderiv ℝ (c • v) (ofUHP z) = c • fderiv ℝ v (ofUHP z) :=
        ((hdv z).hasFDerivAt.const_smul c).fderiv
      rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2]
      simp only [partialX, hfd, smul_apply, smul_eq_mul]; ring
    · apply Lp.ext
      filter_upwards [Lp.coeFn_smul c ((isTestFn_memLp hv).2.2.toLp _),
        MemLp.coeFn_toLp (isTestFn_memLp hv).2.2,
        MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).2.2] with z hs h1 h2
      change (c • (isTestFn_memLp hv).2.2.toLp _) z = ((isTestFn_memLp (isTestFn_smul c hv)).2.2.toLp _) z
      have hfd : fderiv ℝ (c • v) (ofUHP z) = c • fderiv ℝ v (ofUHP z) :=
        ((hdv z).hasFDerivAt.const_smul c).fderiv
      rw [hs, Pi.smul_apply, smul_eq_mul, h1, h2]
      simp only [partialY, hfd, smul_apply, smul_eq_mul]; ring

def SobH (N : ℕ) [NeZero N] : Submodule ℂ (AmbH N) :=
  (testSubmodule N).topologicalClosure

instance (N : ℕ) [NeZero N] : CompleteSpace (SobH N) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def proj0L (N : ℕ) [NeZero N] : AmbH N →L[ℂ] AmbH N :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 ![x 0, 0, 0]
      map_add' := fun x y => by ext i : 1; fin_cases i <;> simp
      map_smul' := fun c x => by ext i : 1; fin_cases i <;> simp }
    1 fun x => by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp
      linarith [sq_nonneg ‖x.ofLp 1‖, sq_nonneg ‖x.ofLp 2‖]

def gramM (N : ℕ) [NeZero N] : SobH N →L[ℂ] SobH N :=
  (SobH N).orthogonalProjectionOnto.comp ((proj0L N).comp (SobH N).subtypeL)

theorem inner_gramM {N : ℕ} [NeZero N] (x y : SobH N) :
    ⟪x, gramM N y⟫_ℂ = ⟪x.1 0, y.1 0⟫_ℂ := by
  change ⟪x, (SobH N).orthogonalProjectionOnto (proj0L N y.1)⟫_ℂ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, PiLp.inner_apply, Fin.sum_univ_three]
  simp [proj0L]

theorem gramM_herm {N : ℕ} [NeZero N] (x y : SobH N) :
    ⟪x, gramM N y⟫_ℂ = ⟪gramM N x, y⟫_ℂ := by
  rw [inner_gramM, ← inner_conj_symm (gramM N x) y, inner_gramM, inner_conj_symm]

theorem gramM_re_eq_norm_sq {N : ℕ} [NeZero N] (x : SobH N) :
    (⟪x, gramM N x⟫_ℂ).re = ‖x.1 0‖ ^ 2 := by
  rw [inner_gramM, inner_self_eq_norm_sq_to_K]; simp [pow_two]

theorem gramM_nn {N : ℕ} [NeZero N] (x : SobH N) :
    0 ≤ (⟪x, gramM N x⟫_ℂ).re := by
  rw [gramM_re_eq_norm_sq]; exact sq_nonneg _

theorem norm_sq_SobH {N : ℕ} [NeZero N] (x : SobH N) :
    ‖x‖ ^ 2 = ‖x.1 0‖ ^ 2 + ‖x.1 1‖ ^ 2 + ‖x.1 2‖ ^ 2 := by
  change ‖x.1‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]

/-- Canonical `Γ(N)`-invariant extension of an `L²(fundDom N)` function to `ℍ`. -/
def extendGamma (N : ℕ) [NeZero N] (f : Lp ℂ 2 (hypMeas N)) (z : ℍ) : ℂ :=
  if h : ∃ γ : CongruenceSubgroup.Gamma N, (γ : SL(2, ℤ)) • z ∈ fundDom N then
    f ((h.choose : SL(2, ℤ)) • z)
  else 0

/-- Componentwise complex conjugation on `AmbH N`. -/
def starAmb (N : ℕ) [NeZero N] (x : AmbH N) : AmbH N :=
  WithLp.toLp 2 ![Complex.conjCLE.toContinuousLinearMap.compLp (x 0),
    Complex.conjCLE.toContinuousLinearMap.compLp (x 1),
    Complex.conjCLE.toContinuousLinearMap.compLp (x 2)]

/-- Rayleigh spectral floor `0 ≤ lam < 3 / 16` from negation of `HasCongruenceSpectralGap N (3/16)`. -/
theorem exists_rayleigh_floor_of_not_spectral_gap (N : ℕ) [NeZero N] (h4 : 4 ∣ N)
    (hnot : ¬ HasCongruenceSpectralGap N (3 / 16)) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 3 / 16 ∧
      (∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ x : SobH N, (⟪x, gramM N x⟫_ℂ).re = 1 ∧ ‖x‖ ^ 2 < 1 + lam + ε) := by
  unfold HasCongruenceSpectralGap at hnot; push Not at hnot
  obtain ⟨v, hsm, hinv, ⟨R, hR, hvan⟩, hmean, hlt⟩ := hnot
  have hinv_gamma : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet, v (mobiusAct γ p) = v p :=
    fun γ hγ p hp => hinv γ (sl2Red_ker_eq_gamma N ▸ hγ) p hp
  have hv_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, |v (ofUHP z)| ≤ M ∧ hypGradSq v (ofUHP z) ≤ M := by
    let K : Set (ℝ × ℝ) := Icc (-1 / 2) (1 / 2) ×ˢ Icc (1 / 2) (max R 1)
    have hK_sub : K ⊆ upperHalfPlaneSet := fun p hp => by show 0 < p.2; linarith [hp.2.1]
    have hfd_v : ContinuousOn (fderiv ℝ v) upperHalfPlaneSet :=
      hsm.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (by simp)
    have hcont_c (c : Quotient (negIdSetoid N)) : ContinuousOn (fun p =>
        max |v (mobiusAct (tileLift N c) p)| (hypGradSq v (mobiusAct (tileLift N c) p))) K := by
      have hmob_cont : ContinuousOn (mobiusAct (tileLift N c)) upperHalfPlaneSet := by
        have hden : Continuous (mobiusDenom (tileLift N c)) := by unfold mobiusDenom; fun_prop
        have hnum : Continuous (fun p : ℝ × ℝ =>
            (((tileLift N c) 0 0 : ℝ) * p.1 + ((tileLift N c) 0 1 : ℝ)) *
              (((tileLift N c) 1 0 : ℝ) * p.1 + ((tileLift N c) 1 1 : ℝ)) +
              ((tileLift N c) 0 0 : ℝ) * ((tileLift N c) 1 0 : ℝ) * p.2 ^ 2) := by fun_prop
        have hpos : ∀ p ∈ upperHalfPlaneSet, mobiusDenom (tileLift N c) p ≠ 0 := fun p hp => by
          have h1 := congrArg Prod.snd (mobiusAct_ofUHP (tileLift N c) ⟨⟨p.1, p.2⟩, hp⟩)
          change p.2 / mobiusDenom (tileLift N c) p = ((tileLift N c) • (⟨⟨p.1, p.2⟩, hp⟩ : ℍ)).im at h1
          intro h0; rw [h0, div_zero] at h1; linarith [((tileLift N c) • (⟨⟨p.1, p.2⟩, hp⟩ : ℍ)).im_pos]
        exact (hnum.continuousOn.div hden.continuousOn hpos).prodMk (continuous_snd.continuousOn.div hden.continuousOn hpos)
      have hmaps : MapsTo (mobiusAct (tileLift N c)) K upperHalfPlaneSet := fun p hp => by
        rw [show p = ofUHP ⟨⟨p.1, p.2⟩, hK_sub hp⟩ from rfl, mobiusAct_ofUHP]; exact ofUHP_mem_uhp _
      have hv_c : ContinuousOn (fun p => |v (mobiusAct (tileLift N c) p)|) K :=
        (hsm.continuousOn.comp (hmob_cont.mono hK_sub) hmaps).abs
      have hg_c : ContinuousOn (fun p => hypGradSq v (mobiusAct (tileLift N c) p)) K := by
        unfold hypGradSq
        have hfd_c := hfd_v.comp (hmob_cont.mono hK_sub) hmaps
        exact ((continuousOn_snd.comp (hmob_cont.mono hK_sub) (mapsTo_univ _ _)).pow 2).mul
          (((hfd_c.clm_apply continuousOn_const).pow 2).add ((hfd_c.clm_apply continuousOn_const).pow 2))
      exact ContinuousOn.sup hv_c hg_c
    have hbd_c (c : Quotient (negIdSetoid N)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
        max |v (mobiusAct (tileLift N c) p)| (hypGradSq v (mobiusAct (tileLift N c) p)) ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hcont_c c)
      exact ⟨max M 0, le_max_right _ _, fun p hp =>
        (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM p hp).trans (le_max_left _ _))⟩
    choose Mc hMc0 hMc using hbd_c
    refine ⟨∑ c, Mc c, Finset.sum_nonneg fun c _ => hMc0 c, fun z => ?_⟩
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
    obtain ⟨γ, c, hcases⟩ := sl2_eq_gamma_mul_tile N g⁻¹
    have hz_eq : z = (γ : SL(2, ℤ)) • ((tileLift N c) • (g • z)) := by
      rcases hcases with h | h
      · rw [← mul_smul, ← h, inv_smul_smul]
      · have hneg_smul : negIdM • (tileLift N c • (g • z)) = tileLift N c • (g • z) := negIdM_smul _
        rw [← hneg_smul, ← mul_smul, ← mul_smul, ← h, inv_smul_smul]
    set w : ℍ := g • z
    have hv_eq : v (ofUHP z) = v (mobiusAct (tileLift N c) (ofUHP w)) := by
      rw [hz_eq, ← mobiusAct_ofUHP, hinv_gamma _ γ.2 _ (ofUHP_mem_uhp _), mobiusAct_ofUHP]
    have hvc_grad : ∀ p ∈ upperHalfPlaneSet,
        hypGradSq v p = (hypGradInner (fun q => (v q : ℂ)) (fun q => (v q : ℂ)) p).re := fun p hp => by
      have hdv : DifferentiableAt ℝ v p :=
        (hsm.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
      have hfd : fderiv ℝ (fun q => (v q : ℂ)) p = Complex.ofRealCLM.comp (fderiv ℝ v p) := by
        simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp p hdv.hasFDerivAt).fderiv
      unfold hypGradSq hypGradInner partialX partialY; rw [hfd]
      simp [Complex.ofRealCLM_apply, RCLike.star_def, sq]
    have hg_eq : hypGradSq v (ofUHP z) = hypGradSq v (mobiusAct (tileLift N c) (ofUHP w)) := by
      have hgw_uhp : mobiusAct (tileLift N c) (ofUHP w) ∈ upperHalfPlaneSet := by
        rw [mobiusAct_ofUHP]; exact ofUHP_mem_uhp _
      have hz_mob : ofUHP z = mobiusAct (γ : SL(2, ℤ)) (mobiusAct (tileLift N c) (ofUHP w)) := by
        rw [mobiusAct_ofUHP, mobiusAct_ofUHP, ← hz_eq]
      have hdv1 : DifferentiableAt ℝ (fun p => (v p : ℂ)) (ofUHP z) :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hsm).differentiableOn (by simp)).differentiableAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
      have hfd_inv : fderiv ℝ (fun q => (v (mobiusAct (γ : SL(2, ℤ)) q) : ℂ)) (mobiusAct (tileLift N c) (ofUHP w)) =
          fderiv ℝ (fun p => (v p : ℂ)) (mobiusAct (tileLift N c) (ofUHP w)) :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hgw_uhp)
          fun q hq => congrArg Complex.ofReal (hinv_gamma _ γ.2 q hq))
      rw [hvc_grad _ (ofUHP_mem_uhp z), hvc_grad _ hgw_uhp, hz_mob,
        hypGradInner_comp_mobius (γ : SL(2, ℤ)) _ _ hgw_uhp (hz_mob ▸ hdv1) (hz_mob ▸ hdv1)]
      unfold hypGradInner partialX partialY; rw [hfd_inv]
    by_cases hwR : R < w.im
    · have h0 : v (mobiusAct (tileLift N c) (ofUHP w)) = 0 := hvan (tileLift N c) (ofUHP w) hwR.le
      have hgw_uhp : mobiusAct (tileLift N c) (ofUHP w) ∈ upperHalfPlaneSet := by
        rw [mobiusAct_ofUHP]; exact ofUHP_mem_uhp _
      have hfd0 : fderiv ℝ (fun q => (v (mobiusAct (tileLift N c) q) : ℂ)) (ofUHP w) = 0 := by
        have hev : (fun q => (v (mobiusAct (tileLift N c) q) : ℂ)) =ᶠ[𝓝 (ofUHP w)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hwR] with q hq
          simp [hvan (tileLift N c) q (le_of_lt hq)]
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
      have hdv2 : DifferentiableAt ℝ (fun p => (v p : ℂ)) (mobiusAct (tileLift N c) (ofUHP w)) :=
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn hsm).differentiableOn (by simp)).differentiableAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hgw_uhp)
      have hgr0 : hypGradSq v (mobiusAct (tileLift N c) (ofUHP w)) = 0 := by
        rw [hvc_grad _ hgw_uhp, hypGradInner_comp_mobius (tileLift N c) _ _ (ofUHP_mem_uhp w) hdv2 hdv2]
        simp [hypGradInner, partialX, partialY, hfd0]
      exact ⟨by rw [hv_eq, h0, abs_zero]; exact Finset.sum_nonneg fun d _ => hMc0 d,
        by rw [hg_eq, hgr0]; exact Finset.sum_nonneg fun d _ => hMc0 d⟩
    · push Not at hwR
      have hre := abs_le.mp hg.2
      have him : 1 / 2 ≤ w.im := by
        have hns : 1 ≤ w.re ^ 2 + w.im ^ 2 := by simpa [Complex.normSq_apply, sq] using hg.1
        nlinarith [w.im_pos]
      have hmemK : ofUHP w ∈ K := ⟨⟨by dsimp [ofUHP]; linarith [hre.1], by dsimp [ofUHP]; linarith [hre.2]⟩,
        ⟨him, hwR.trans (le_max_left R 1)⟩⟩
      have hleM := (hMc c (ofUHP w) hmemK).trans (Finset.single_le_sum (fun d _ => hMc0 d) (Finset.mem_univ c))
      exact ⟨hv_eq ▸ (le_max_left _ _).trans hleM, hg_eq ▸ (le_max_right _ _).trans hleM⟩
  obtain ⟨Mv, hMv0, hMv⟩ := hv_bd
  have hcont_ofUHP : Continuous ofUHP := UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im
  have hint_tile (F : ℝ × ℝ → ℝ) (hFc : ContinuousOn F upperHalfPlaneSet) (B : ℝ)
      (hFb : ∀ z : ℍ, ‖F (ofUHP z)‖ ≤ B) (c : Quotient (negIdSetoid N)) :
      IntegrableOn (fun z => F (ofUHP z)) ((tileLift N c) • ModularGroup.fdo) volume := by
    have hfin : volume ((tileLift N c) • ModularGroup.fdo) < ⊤ := by rw [measure_smul]; exact volume_fdo_lt_top
    have : IsFiniteMeasure (volume.restrict ((tileLift N c) • ModularGroup.fdo)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact Integrable.of_bound (hFc.comp_continuous hcont_ofUHP ofUHP_mem_uhp).aestronglyMeasurable B
      (Filter.Eventually.of_forall hFb)
  have hmean_fd : (∫ z in fundDom N, v (ofUHP z) ∂volume) = 0 := by
    rw [← congruenceIntegral_eq_integral_fundDom h4 hinv_gamma
      (hint_tile v hsm.continuousOn Mv fun z => (hMv z).1)]; exact hmean
  let vc : ℝ × ℝ → ℂ := fun p => (v p : ℂ)
  have hvc : IsTestFn N vc :=
    ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hsm,
      fun γ hγ p hp => congrArg Complex.ofReal (hinv_gamma γ hγ p hp),
      ⟨R, hR, fun g p hp => by simp [vc, hvan g p hp]⟩,
      by
        have hcast : (∫ z in fundDom N, (v (ofUHP z) : ℂ) ∂volume) =
            ((∫ z in fundDom N, v (ofUHP z) ∂volume : ℝ) : ℂ) := integral_ofReal
        dsimp [vc]; rw [hcast, hmean_fd, Complex.ofReal_zero]⟩
  let x₀ : SobH N := ⟨embedTest N vc hvc, Submodule.le_topologicalClosure (testSubmodule N) ⟨vc, hvc, rfl⟩⟩
  have hfd_vc (z : ℍ) : fderiv ℝ vc (ofUHP z) = Complex.ofRealCLM.comp (fderiv ℝ v (ofUHP z)) := by
    have hdv : DifferentiableAt ℝ v (ofUHP z) :=
      (hsm.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds (ofUHP_mem_uhp z))
    simpa [vc, Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp (ofUHP z) hdv.hasFDerivAt).fderiv
  have hL2_norm_sq (f : Lp ℂ 2 (hypMeas N)) : ‖f‖ ^ 2 = ∫ z in fundDom N, ‖f z‖ ^ 2 ∂volume := by
    have h1 := congrArg Complex.re (L2.inner_def f f)
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : (∫ a : ℍ, ⟪f a, f a⟫_ℂ ∂hypMeas N).re = ∫ a : ℍ, (⟪f a, f a⟫_ℂ).re ∂hypMeas N :=
      (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
    have h1' : ‖f‖ ^ 2 = ∫ a : ℍ, (⟪f a, f a⟫_ℂ).re ∂hypMeas N := by
      rw [h2] at h1; simpa [pow_two] using h1
    rw [h1']; refine setIntegral_congr_fun (measurableSet_fundDom N) fun z _ => ?_
    simp [pow_two]
  have hL2_eq : (⟪x₀, gramM N x₀⟫_ℂ).re = congruenceIntegral N (fun p => v p ^ 2) := by
    rw [gramM_re_eq_norm_sq, congruenceIntegral_eq_integral_fundDom h4
      (fun γ hγ p hp => by simp [hinv_gamma γ hγ p hp])
      (hint_tile (fun p => v p ^ 2) (hsm.continuousOn.pow 2) (Mv ^ 2) fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [(hMv z).1, sq_abs (v (ofUHP z)), abs_nonneg (v (ofUHP z))])]
    rw [hL2_norm_sq (x₀.1 0)]; refine setIntegral_congr_ae (measurableSet_fundDom N) ?_
    rw [← ae_restrict_iff' (measurableSet_fundDom N)]
    filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hvc).1] with z hz
    change ‖((isTestFn_memLp hvc).1.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 = v (ofUHP z) ^ 2
    rw [hz]; simp [vc]
  have hgrad_inv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ p ∈ upperHalfPlaneSet,
      hypGradSq v (mobiusAct γ p) = hypGradSq v p := fun γ hγ p hp => by
    have hgp : mobiusAct γ p ∈ upperHalfPlaneSet := by
      rw [show p = ofUHP ⟨⟨p.1, p.2⟩, hp⟩ from rfl, mobiusAct_ofUHP]; exact ofUHP_mem_uhp _
    have hdv1 : DifferentiableAt ℝ vc (mobiusAct γ p) :=
      (hvc.1.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hgp)
    have hdvp : DifferentiableAt ℝ v p :=
      (hsm.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hp)
    have hdvgp : DifferentiableAt ℝ v (mobiusAct γ p) :=
      (hsm.differentiableOn (by simp)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hgp)
    have hfd_gp : fderiv ℝ vc (mobiusAct γ p) = Complex.ofRealCLM.comp (fderiv ℝ v (mobiusAct γ p)) := by
      simpa [vc, Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp (mobiusAct γ p) hdvgp.hasFDerivAt).fderiv
    have hfd_p : fderiv ℝ vc p = Complex.ofRealCLM.comp (fderiv ℝ v p) := by
      simpa [vc, Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp p hdvp.hasFDerivAt).fderiv
    have hfd_eq : fderiv ℝ (fun q => vc (mobiusAct γ q)) p = fderiv ℝ vc p :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hp) fun q hq => hvc.2.1 γ hγ q hq)
    have h1 : hypGradSq v (mobiusAct γ p) = (hypGradInner vc vc (mobiusAct γ p)).re := by
      unfold hypGradSq hypGradInner partialX partialY; rw [hfd_gp]; simp [Complex.ofRealCLM_apply, RCLike.star_def, sq]
    have h2 : hypGradSq v p = (hypGradInner vc vc p).re := by
      unfold hypGradSq hypGradInner partialX partialY; rw [hfd_p]; simp [Complex.ofRealCLM_apply, RCLike.star_def, sq]
    rw [h1, h2, hypGradInner_comp_mobius γ vc vc hp hdv1 hdv1]; unfold hypGradInner partialX partialY; rw [hfd_eq]
  have hgrad_cont : ContinuousOn (hypGradSq v) upperHalfPlaneSet := by
    have hfd_v := hsm.continuousOn_fderiv_of_isOpen (isOpen_lt continuous_const continuous_snd) (by simp)
    unfold hypGradSq
    exact (continuousOn_snd.pow 2).mul
      (((hfd_v.clm_apply continuousOn_const).pow 2).add ((hfd_v.clm_apply continuousOn_const).pow 2))
  have hgrad_eq : ‖x₀.1 1‖ ^ 2 + ‖x₀.1 2‖ ^ 2 = congruenceIntegral N (hypGradSq v) := by
    rw [congruenceIntegral_eq_integral_fundDom h4 hgrad_inv
      (hint_tile (hypGradSq v) hgrad_cont Mv fun z => by
        rw [Real.norm_of_nonneg (by unfold hypGradSq; positivity)]; exact (hMv z).2)]
    rw [hL2_norm_sq (x₀.1 1), hL2_norm_sq (x₀.1 2),
      ← integral_add ((Lp.memLp (x₀.1 1)).norm.integrable_sq) ((Lp.memLp (x₀.1 2)).norm.integrable_sq)]
    refine setIntegral_congr_ae (measurableSet_fundDom N) ?_
    rw [← ae_restrict_iff' (measurableSet_fundDom N)]
    filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hvc).2.1, MemLp.coeFn_toLp (isTestFn_memLp hvc).2.2] with z h1 h2
    change ‖((isTestFn_memLp hvc).2.1.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 +
        ‖((isTestFn_memLp hvc).2.2.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2 = hypGradSq v (ofUHP z)
    rw [h1, h2]; unfold hypGradSq partialX partialY; rw [hfd_vc z]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos z.im_pos, mul_pow, sq_abs]
    dsimp [ofUHP]; ring
  have hgrad_nn : 0 ≤ congruenceIntegral N (hypGradSq v) := by rw [← hgrad_eq]; positivity
  have hL2_pos : 0 < (⟪x₀, gramM N x₀⟫_ℂ).re := by rw [hL2_eq]; linarith
  let S : Set ℝ := {r : ℝ | ∃ x : SobH N, 0 < (⟪x, gramM N x⟫_ℂ).re ∧ r = ‖x‖ ^ 2 / (⟪x, gramM N x⟫_ℂ).re - 1}
  have hS_ne : S.Nonempty := ⟨‖x₀‖ ^ 2 / (⟪x₀, gramM N x₀⟫_ℂ).re - 1, x₀, hL2_pos, rfl⟩
  have hS_lb : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r ⟨x, hx, rfl⟩
    have hle : (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2 := by
      rw [gramM_re_eq_norm_sq, norm_sq_SobH]; linarith [sq_nonneg ‖x.1 1‖, sq_nonneg ‖x.1 2‖]
    have : 1 ≤ ‖x‖ ^ 2 / (⟪x, gramM N x⟫_ℂ).re := (one_le_div hx).mpr hle
    linarith
  have hS_bdd : BddBelow S := ⟨0, hS_lb⟩
  let lam : ℝ := sInf S
  have hlam0 : 0 ≤ lam := le_csInf hS_ne hS_lb
  have hlam1 : lam < 3 / 16 := by
    have hmem : ‖x₀‖ ^ 2 / (⟪x₀, gramM N x₀⟫_ℂ).re - 1 ∈ S := ⟨x₀, hL2_pos, rfl⟩
    have hle : lam ≤ ‖x₀‖ ^ 2 / (⟪x₀, gramM N x₀⟫_ℂ).re - 1 := csInf_le hS_bdd hmem
    have hval : ‖x₀‖ ^ 2 / (⟪x₀, gramM N x₀⟫_ℂ).re - 1 < 3 / 16 := by
      rw [norm_sq_SobH, ← gramM_re_eq_norm_sq, add_assoc, hgrad_eq, hL2_eq]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (hL2_eq ▸ hL2_pos)]; linarith
    exact lt_of_le_of_lt hle hval
  refine ⟨lam, hlam0, hlam1, fun x => ?_, fun ε hε => ?_⟩
  · by_cases hx : (⟪x, gramM N x⟫_ℂ).re = 0
    · rw [hx, mul_zero]; exact sq_nonneg _
    · have hxpos : 0 < (⟪x, gramM N x⟫_ℂ).re := lt_of_le_of_ne (gramM_nn x) (Ne.symm hx)
      have hle : lam ≤ ‖x‖ ^ 2 / (⟪x, gramM N x⟫_ℂ).re - 1 := csInf_le hS_bdd ⟨x, hxpos, rfl⟩
      exact (le_div_iff₀ hxpos).mp (by linarith)
  · obtain ⟨r, ⟨x, hxpos, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : lam < lam + ε)
    let c : ℝ := (Real.sqrt (⟪x, gramM N x⟫_ℂ).re)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hxpos)
    refine ⟨(c : ℂ) • x, ?_, ?_⟩
    · rw [gramM_re_eq_norm_sq]
      change ‖((c : ℂ) • x.1 0)‖ ^ 2 = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow, ← gramM_re_eq_norm_sq,
        inv_pow, Real.sq_sqrt hxpos.le, inv_mul_cancel₀ hxpos.ne']
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_pow, inv_pow,
        Real.sq_sqrt hxpos.le, inv_mul_eq_div]
      linarith


end

end Kontorovich.ApollonianLocalGlobal
