module

public import Kontorovich.ApollonianLocalGlobal.RellichHardy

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

private lemma ims_congruence_identities {N : ℕ} [NeZero N] (_h4 : 4 ∣ N)
    {Y L Cη : ℝ} (hY : 2 ≤ Y) (hL : 0 < L) (hCη : ∀ t, |deriv Real.smoothTransition t| ≤ Cη)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) +
      congruenceIntegral N (fun p => ‖((imsBeta Y L p : ℝ) : ℂ) * v p‖ ^ 2) =
      congruenceIntegral N (fun p => ‖v p‖ ^ 2) ∧
    (1 / 4 : ℝ) * congruenceIntegral N (fun p => ‖((imsBeta Y L p : ℝ) : ℂ) * v p‖ ^ 2) ≤
      congruenceIntegral N (hypGradSqC (fun p => ((imsBeta Y L p : ℝ) : ℂ) * v p)) ∧
    congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * v p)) +
      congruenceIntegral N (hypGradSqC (fun p => ((imsBeta Y L p : ℝ) : ℂ) * v p)) ≤
      congruenceIntegral N (hypGradSqC v) +
        ((Real.pi / 2) * Cη / L) ^ 2 * congruenceIntegral N (fun p => ‖v p‖ ^ 2) := by
  have hα_sm := (contDiffOn_ims hY hL).1
  have hβ_sm := (contDiffOn_ims hY hL).2
  obtain ⟨Mv, -, hMv⟩ := isTestFn_grad_sq_le hv
  obtain ⟨Rv, -, hRv⟩ := hv.2.2.1
  have hconf_mul : ∀ (g : SL(2, ℤ)) (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ upperHalfPlaneSet →
      (∀ p ∈ upperHalfPlaneSet, φ (mobiusAct g p) = φ p) → ∀ p ∈ modularD0,
      hypGradSqC (fun r => ((φ r : ℝ) : ℂ) * v r) (mobiusAct g p) =
        hypGradSqC (fun r => ((φ r : ℝ) : ℂ) * v (mobiusAct g r)) p := fun g φ hφ hφ_inv p hp => by
    have hsm : ContDiffOn ℝ ∞ (fun r => ((φ r : ℝ) : ℂ) * v r) upperHalfPlaneSet :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hφ).mul hv.1
    rw [hypGradSqC_comp_mobius g hsm hp.2.2.2]
    have hfeq : fderiv ℝ (fun q => ((φ (mobiusAct g q) : ℝ) : ℂ) * v (mobiusAct g q)) p =
        fderiv ℝ (fun r => ((φ r : ℝ) : ℂ) * v (mobiusAct g r)) p :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds hp.2.2.2)
        fun r hr => by dsimp only; rw [hφ_inv r hr])
    unfold hypGradSqC partialX partialY; rw [hfeq]
  have hwq_sm : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (fun p => v (mobiusAct g p)) upperHalfPlaneSet := fun g =>
    hv.1.comp (mobiusAct_contDiff g) fun _ hp => mobiusAct_mem_uhp g hp
  have hbd_wq : ∀ (g : SL(2, ℤ)), ∀ p ∈ modularD0, ‖v (mobiusAct g p)‖ ^ 2 ≤ Mv ^ 2 := fun g p hp => by
    have := (hMv (g • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hbd_gwq : ∀ (g : SL(2, ℤ)), ∀ p ∈ modularD0, hypGradSqC (fun r => v (mobiusAct g r)) p ≤ 2 * Mv ^ 2 := fun g p hp => by
    rw [← hypGradSqC_comp_mobius g hv.1 hp.2.2.2,
      show mobiusAct g p = ofUHP (g • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩) from
        mobiusAct_ofUHP g ⟨⟨p.1, p.2⟩, hp.2.2.2⟩]
    exact (hMv _).2
  refine ⟨?_, ?_, ?_⟩
  · unfold congruenceIntegral
    have hsum : (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => ‖((imsAlpha Y L (mobiusAct (congruenceLift N q) p) : ℝ) : ℂ) *
          v (mobiusAct (congruenceLift N q) p)‖ ^ 2)) +
        (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => ‖((imsBeta Y L (mobiusAct (congruenceLift N q) p) : ℝ) : ℂ) *
          v (mobiusAct (congruenceLift N q) p)‖ ^ 2)) =
        ∑ q : (sl2CongruenceReduction N).range,
          hypIntegralD0 (fun p => ‖v (mobiusAct (congruenceLift N q) p)‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      let gq := congruenceLift N q
      have hintA : IntegrableOn (fun p => ‖((imsAlpha Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) modularD0 :=
        integrableOn_modularD0_of_bdd
          ((((Complex.continuous_ofReal.comp_continuousOn (hα_sm.continuousOn.comp (mobiusAct_contDiff gq).continuousOn
            fun _ hp => mobiusAct_mem_uhp gq hp)).mul (hwq_sm gq).continuousOn).norm.pow 2).mono fun _ hp => hp.2.2.2)
          (B := Mv ^ 2) fun p hp => by
            rw [abs_of_nonneg (sq_nonneg _), imsAlpha_mobius Y L gq hp.2.2.2, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
            have h1 : |imsAlpha Y L p| ^ 2 ≤ 1 := by
              rw [imsAlpha_apply Y L hp.2.2.2]
              nlinarith [Real.abs_cos_le_one (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)),
                abs_nonneg (Real.cos (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)))]
            nlinarith [hbd_wq gq p hp, sq_nonneg ‖v (mobiusAct gq p)‖]
      have hintB : IntegrableOn (fun p => ‖((imsBeta Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) modularD0 :=
        integrableOn_modularD0_of_bdd
          ((((Complex.continuous_ofReal.comp_continuousOn (hβ_sm.continuousOn.comp (mobiusAct_contDiff gq).continuousOn
            fun _ hp => mobiusAct_mem_uhp gq hp)).mul (hwq_sm gq).continuousOn).norm.pow 2).mono fun _ hp => hp.2.2.2)
          (B := Mv ^ 2) fun p hp => by
            rw [abs_of_nonneg (sq_nonneg _), imsBeta_mobius Y L gq hp.2.2.2, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow]
            have h1 : |imsBeta Y L p| ^ 2 ≤ 1 := by
              rw [imsBeta_apply Y L hp.2.2.2]
              nlinarith [Real.abs_sin_le_one (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)),
                abs_nonneg (Real.sin (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)))]
            nlinarith [hbd_wq gq p hp, sq_nonneg ‖v (mobiusAct gq p)‖]
      unfold hypIntegralD0; rw [← integral_add hintA hintB]
      refine setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => ?_
      rw [← add_div]; congr 1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← add_mul,
        ims_sq_add_sq Y L (mobiusAct_mem_uhp gq hp.2.2.2), one_mul]
    linarith
  · unfold congruenceIntegral
    have hsum : (1 / 4 : ℝ) * ∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => ‖((imsBeta Y L (mobiusAct (congruenceLift N q) p) : ℝ) : ℂ) *
          v (mobiusAct (congruenceLift N q) p)‖ ^ 2) ≤
        ∑ q : (sl2CongruenceReduction N).range,
          hypIntegralD0 (fun p => hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v r)
            (mobiusAct (congruenceLift N q) p)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
      let gq := congruenceLift N q
      have hh := hardy_modularD0_beta hY hL (le_max_left Y Rv) (hwq_sm gq)
        fun p hp => hRv gq p ((le_max_right Y Rv).trans hp)
      unfold hypIntegralD0 at hh ⊢
      have hL_eq : (∫ p in modularD0, ‖((imsBeta Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) =
          ∫ p in modularD0, ‖((imsBeta Y L p : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2 :=
        setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => by
          rw [imsBeta_mobius Y L gq hp.2.2.2]
      have hR_eq : (∫ p in modularD0, hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v r) (mobiusAct gq p) / p.2 ^ 2) =
          ∫ p in modularD0, hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p / p.2 ^ 2 :=
        setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => by
          rw [hconf_mul gq _ hβ_sm (fun _ hr => imsBeta_mobius Y L gq hr) p hp]
      dsimp only [gq] at hL_eq hR_eq hh
      rw [hL_eq, hR_eq]; exact hh
    linarith
  · unfold congruenceIntegral
    have hsum : (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (mobiusAct (congruenceLift N q) p))) +
        (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v r) (mobiusAct (congruenceLift N q) p))) ≤
        (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => hypGradSqC v (mobiusAct (congruenceLift N q) p))) +
        ((Real.pi / 2) * Cη / L) ^ 2 * (∑ q : (sl2CongruenceReduction N).range,
        hypIntegralD0 (fun p => ‖v (mobiusAct (congruenceLift N q) p)‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      let gq := congruenceLift N q
      have hAw_sm : ContDiffOn ℝ ∞ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) upperHalfPlaneSet :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hα_sm).mul (hwq_sm gq)
      have hBw_sm : ContDiffOn ℝ ∞ (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) upperHalfPlaneSet :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hβ_sm).mul (hwq_sm gq)
      have hbd_AB : ∀ p ∈ modularD0,
          hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p +
          hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p ≤
          2 * Mv ^ 2 + ((Real.pi / 2) * Cη / L) ^ 2 * Mv ^ 2 := fun p hp => by
        nlinarith [ims_grad_pointwise_modularD0 hY hL hCη (hwq_sm gq) hp, hbd_wq gq p hp, hbd_gwq gq p hp,
          sq_nonneg ((Real.pi / 2) * Cη / L)]
      have hintA := integrableOn_modularD0_of_bdd ((hypGradSqC_continuousOn hAw_sm).mono fun _ hp => hp.2.2.2)
        (B := 2 * Mv ^ 2 + ((Real.pi / 2) * Cη / L) ^ 2 * Mv ^ 2) fun p hp => by
          rw [abs_of_nonneg (by unfold hypGradSqC; positivity)]
          linarith [hbd_AB p hp, show 0 ≤ hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p by
            unfold hypGradSqC; positivity]
      have hintB := integrableOn_modularD0_of_bdd ((hypGradSqC_continuousOn hBw_sm).mono fun _ hp => hp.2.2.2)
        (B := 2 * Mv ^ 2 + ((Real.pi / 2) * Cη / L) ^ 2 * Mv ^ 2) fun p hp => by
          rw [abs_of_nonneg (by unfold hypGradSqC; positivity)]
          linarith [hbd_AB p hp, show 0 ≤ hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p by
            unfold hypGradSqC; positivity]
      have hintG : IntegrableOn (fun p => hypGradSqC (fun r => v (mobiusAct gq r)) p / p.2 ^ 2) modularD0 :=
        integrableOn_modularD0_of_bdd ((hypGradSqC_continuousOn (hwq_sm gq)).mono fun _ hp => hp.2.2.2)
          (B := 2 * Mv ^ 2) fun p hp => by rw [abs_of_nonneg (by unfold hypGradSqC; positivity)]; exact hbd_gwq gq p hp
      have hintW : IntegrableOn (fun p => ‖v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) modularD0 :=
        integrableOn_modularD0_of_bdd (((hwq_sm gq).continuousOn.norm.pow 2).mono fun _ hp => hp.2.2.2)
          (B := Mv ^ 2) fun p hp => by rw [abs_of_nonneg (sq_nonneg _)]; exact hbd_wq gq p hp
      unfold hypIntegralD0
      have hA_eq : (∫ p in modularD0, hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (mobiusAct gq p) / p.2 ^ 2) =
          ∫ p in modularD0, hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p / p.2 ^ 2 :=
        setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => by
          rw [hconf_mul gq _ hα_sm (fun _ hr => imsAlpha_mobius Y L gq hr) p hp]
      have hB_eq : (∫ p in modularD0, hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v r) (mobiusAct gq p) / p.2 ^ 2) =
          ∫ p in modularD0, hypGradSqC (fun r => ((imsBeta Y L r : ℝ) : ℂ) * v (mobiusAct gq r)) p / p.2 ^ 2 :=
        setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => by
          rw [hconf_mul gq _ hβ_sm (fun _ hr => imsBeta_mobius Y L gq hr) p hp]
      have hG_eq : (∫ p in modularD0, hypGradSqC v (mobiusAct gq p) / p.2 ^ 2) =
          ∫ p in modularD0, hypGradSqC (fun r => v (mobiusAct gq r)) p / p.2 ^ 2 :=
        setIntegral_congr_fun isOpen_modularD0_local.measurableSet fun p hp => by
          rw [hypGradSqC_comp_mobius gq hv.1 hp.2.2.2]
      dsimp only [gq] at hA_eq hB_eq hG_eq hintA hintB hintG hintW
      rw [hA_eq, hB_eq, hG_eq,
        ← integral_add hintA hintB, ← integral_const_mul, ← integral_add hintG (hintW.const_mul _)]
      refine setIntegral_mono_on (hintA.add hintB) (hintG.add (hintW.const_mul _))
        isOpen_modularD0_local.measurableSet fun p hp => ?_
      simpa [add_div, mul_div_assoc] using
        div_le_div_of_nonneg_right (ims_grad_pointwise_modularD0 hY hL hCη (hwq_sm gq) hp) (sq_nonneg p.2)
    linarith

private lemma ims_one_sub_alpha_le {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {Y L : ℝ} (hY : 2 ≤ Y) (hL : 0 < L) :
    (∫ z in fundDom N, (1 - imsAlpha Y L (ofUHP z)) ∂volume) ≤
      (Fintype.card (sl2CongruenceReduction N).range : ℝ) / (2 * Y) := by
  have hY_pos : 0 < Y := by linarith
  have hα_sm := (contDiffOn_ims hY hL).1
  rw [← congruenceIntegral_eq_integral_fundDom (F := fun p => 1 - imsAlpha Y L p) h4
      (fun γ _ p hp => by rw [imsAlpha_mobius Y L γ hp])
      (integrableOn_tile_of_bounded (continuousOn_const.sub hα_sm.continuousOn) (B := 2) fun z => by
        dsimp only [Pi.sub_apply]; rw [imsAlpha_ofUHP, Real.norm_eq_abs]
        have := abs_le.mp (Real.abs_cos_le_one (psiCut Y L (maxIm z))); rw [abs_le]; constructor <;> linarith)]
  rw [congruenceIntegral]
  have hterm : ∀ q : (sl2CongruenceReduction N).range,
      hypIntegralD0 (fun p => 1 - imsAlpha Y L (mobiusAct (congruenceLift N q) p)) ≤ 1 / Y := fun q => by
    unfold hypIntegralD0
    have heq : EqOn (fun p => (1 - imsAlpha Y L (mobiusAct (congruenceLift N q) p)) / p.2 ^ 2)
        (fun p => (1 - imsAlpha Y L p) / p.2 ^ 2) modularD0 := by
      intro p hp
      dsimp only
      rw [imsAlpha_mobius Y L _ hp.2.2.2]
    rw [setIntegral_congr_fun isOpen_modularD0_local.measurableSet heq]
    have hsub : modularD0 ∩ {p : ℝ × ℝ | Y < p.2} = Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi Y := by
      ext ⟨x, y⟩; constructor
      · rintro ⟨⟨h1, h2, _, _⟩, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; change Y < y at h3; refine ⟨⟨h1, h2, ?_, ?_⟩, h3⟩ <;> dsimp <;> nlinarith [sq_nonneg x]
    have hint_y : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioi Y) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (c := Y) (by norm_num) hY_pos).congr_fun
        (fun y hy => by dsimp only; rw [Real.rpow_neg (hY_pos.trans hy).le, Real.rpow_two, one_div])
        measurableSet_Ioi
    have hdom_int : IntegrableOn (fun p : ℝ × ℝ => if Y < p.2 then 1 / p.2 ^ 2 else 0) modularD0 := by
      have hprod : Integrable (fun p : ℝ × ℝ => 1 / p.2 ^ 2)
          ((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioi Y))) := hint_y.comp_snd _
      rw [Measure.prod_restrict, ← hsub] at hprod
      have hm : MeasurableSet {p : ℝ × ℝ | Y < p.2} := measurableSet_lt measurable_const measurable_snd
      rw [Set.inter_comm, ← Measure.volume_eq_prod] at hprod
      ((convert (by simpa only [Set.indicator, Set.mem_ofPred_eq] using
        (integrableOn_indicator_iff hm.nullMeasurableSet).mpr (show IntegrableOn (fun p : ℝ × ℝ => 1 / p.2 ^ 2)
          ({p | Y < p.2} ∩ modularD0) volume from hprod)) using 1; ac_rfl))
    have hpt : ∀ p ∈ modularD0, (1 - imsAlpha Y L p) / p.2 ^ 2 ≤ if Y < p.2 then 1 / p.2 ^ 2 else 0 := fun p hp => by
      rw [imsAlpha_eq_on_modularD0 hY hL hp]
      split_ifs with hyY
      · have hcos_nn : 0 ≤ Real.cos (psiCut Y L p.2) := by
          apply Real.cos_nonneg_of_mem_Icc; unfold psiCut
          exact ⟨by nlinarith [Real.smoothTransition.nonneg ((Real.log p.2 - Real.log Y) / L), Real.pi_pos],
            by nlinarith [Real.smoothTransition.le_one ((Real.log p.2 - Real.log Y) / L), Real.pi_pos]⟩
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      · push Not at hyY; unfold psiCut
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.log_le_log hp.2.2.2 hyY)) hL.le), mul_zero, Real.cos_zero, sub_self, zero_div]
    have hint_l := integrableOn_modularD0_of_bdd (F := fun p => 1 - imsAlpha Y L p)
      ((continuousOn_const.sub hα_sm.continuousOn).mono fun _ hp => hp.2.2.2) (B := 2) fun p hp => by
        rw [imsAlpha_eq_on_modularD0 hY hL hp, abs_le]
        have := abs_le.mp (Real.abs_cos_le_one (psiCut Y L p.2)); constructor <;> linarith
    refine (setIntegral_mono_on hint_l hdom_int isOpen_modularD0_local.measurableSet hpt).trans ?_
    rw [show (∫ p in modularD0, if Y < p.2 then 1 / p.2 ^ 2 else 0) =
        ∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioi Y, 1 / p.2 ^ 2 by
      rw [← hsub, ← setIntegral_indicator (show MeasurableSet {p : ℝ × ℝ | Y < p.2} from measurableSet_lt measurable_const measurable_snd)]; simp [Set.indicator],
      Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ (hint_y.comp_snd _)]
    have hIoi : (∫ y in Ioi Y, (1 : ℝ) / y ^ 2) = 1 / Y := by
      have h := integral_Ioi_rpow_of_lt (a := -2) (c := Y) (by norm_num) hY_pos
      have heq : EqOn (fun y : ℝ => 1 / y ^ 2) (fun y => y ^ (-2 : ℝ)) (Ioi Y) := by
        intro y hy
        dsimp
        rw [Real.rpow_neg (hY_pos.trans hy).le, Real.rpow_two, one_div]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, h,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
    simp only [one_div] at hIoi
    simp [Measure.real,Real.volume_Ioo,hIoi]
    norm_num
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hterm q
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hdiv : (Fintype.card (sl2CongruenceReduction N).range : ℝ) * (1 / Y) / 2 =
      (Fintype.card (sl2CongruenceReduction N).range : ℝ) / (2 * Y) := by ring
  linarith

private lemma ims_cusp_mean_shift {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {Y L : ℝ} (hY2 : 2 ≤ Y) (hL : 0 < L)
    (hY_vol : (Fintype.card (sl2CongruenceReduction N).range : ℝ) / (2 * Y) ≤
      (volume : Measure ℍ).real (fundDom N) / 2)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) (hv1 : ‖(embedTest N v hv) 0‖ ^ 2 = 1) :
    let μ0 : ℝ := (volume : Measure ℍ).real (fundDom N)
    let Qcard : ℝ := (Fintype.card (sl2CongruenceReduction N).range : ℝ)
    ∃ (c : ℂ), ‖c‖ ≤ (2 / μ0) * Real.sqrt (Qcard / 2) / Real.sqrt Y ∧
      IsTestFn N (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * (v p - c)) := by
  intro μ0 Qcard
  have hY_pos : 0 < Y := by linarith
  have hμ0_pos : 0 < μ0 := ENNReal.toReal_pos (volume_fundDom_pos N).ne' (volume_fundDom_lt_top N).ne
  have : IsFiniteMeasure (hypMeas N) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
  have hα_sm := (contDiffOn_ims hY2 hL).1
  have h1mα_fd := ims_one_sub_alpha_le h4 hY2 hL
  have hint_α : IntegrableOn (fun z => imsAlpha Y L (ofUHP z)) (fundDom N) volume :=
    Integrable.of_bound (hα_sm.continuousOn.comp_continuous
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) ofUHP_mem_uhp).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by rw [imsAlpha_ofUHP, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  let Iα : ℝ := ∫ z in fundDom N, imsAlpha Y L (ofUHP z) ∂volume
  have hIα_ge : μ0 / 2 ≤ Iα := by
    have hsub := integral_sub (integrableOn_const (volume_fundDom_lt_top N).ne (C := (1 : ℝ))) hint_α
    rw [setIntegral_const, smul_eq_mul, mul_one] at hsub; dsimp [Iα, μ0] at *; linarith [h1mα_fd, hY_vol]
  have hIα_pos : 0 < Iα := by linarith
  let c : ℂ := ((Iα⁻¹ : ℝ) : ℂ) * ∫ z in fundDom N, ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) ∂volume
  have hv_int : IntegrableOn (fun z => v (ofUHP z)) (fundDom N) volume := (isTestFn_memLp hv).1.integrable one_le_two
  have hαv_int : IntegrableOn (fun z => ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)) (fundDom N) volume :=
    hv_int.bdd_mul ((Complex.continuous_ofReal.comp_continuousOn hα_sm.continuousOn).comp_continuous
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) ofUHP_mem_uhp).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [imsAlpha_ofUHP, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hc_bd : ‖c‖ ≤ (2 / μ0) * Real.sqrt (Qcard / 2) / Real.sqrt Y := by
    have hmean_eq : (∫ z in fundDom N, ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) ∂volume) =
        -∫ z in fundDom N, (((1 - imsAlpha Y L (ofUHP z) : ℝ) : ℂ)) * v (ofUHP z) ∂volume := by
      have hsub := integral_sub hv_int hαv_int; rw [hv.2.2.2, zero_sub] at hsub
      rw [← neg_eq_iff_eq_neg.mpr hsub]; congr 1
      exact setIntegral_congr_fun (measurableSet_fundDom_local N) fun _ _ => by push_cast; ring
    have h1mα_nn : ∀ z : ℍ, 0 ≤ 1 - imsAlpha Y L (ofUHP z) := fun z => by
      rw [imsAlpha_ofUHP]; linarith [Real.cos_le_one (psiCut Y L (maxIm z))]
    have h1mα_le1 : ∀ z : ℍ, 1 - imsAlpha Y L (ofUHP z) ≤ 1 := fun z => by
      rw [imsAlpha_ofUHP]
      have : 0 ≤ Real.cos (psiCut Y L (maxIm z)) := Real.cos_nonneg_of_mem_Icc ⟨by
        unfold psiCut; nlinarith [Real.smoothTransition.nonneg ((Real.log (maxIm z) - Real.log Y) / L), Real.pi_pos],
        by unfold psiCut; nlinarith [Real.smoothTransition.le_one ((Real.log (maxIm z) - Real.log Y) / L), Real.pi_pos]⟩
      linarith
    have hsq_v : (∫ z in fundDom N, ‖v (ofUHP z)‖ ^ 2 ∂volume) = 1 := by
      rw [← hv1, L2_norm_sq_eq_integral]
      refine setIntegral_congr_ae (measurableSet_fundDom_local N) ?_
      rw [← ae_restrict_iff' (measurableSet_fundDom_local N)]
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z hz
      change ‖v (ofUHP z)‖ ^ 2 = ‖((isTestFn_memLp hv).1.toLp _ : Lp ℂ 2 (hypMeas N)) z‖ ^ 2; rw [hz]
    have hprod_int : IntegrableOn (fun z => (1 - imsAlpha Y L (ofUHP z)) * ‖v (ofUHP z)‖) (fundDom N) volume :=
      hv_int.norm.bdd_mul ((continuousOn_const.sub hα_sm.continuousOn).comp_continuous
        (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) ofUHP_mem_uhp).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h1mα_nn z)]; exact h1mα_le1 z)
    have h1mα_int : IntegrableOn (fun z => 1 - imsAlpha Y L (ofUHP z)) (fundDom N) volume :=
      (integrableOn_const (volume_fundDom_lt_top N).ne (C := (1 : ℝ))).sub hint_α
    have hcs : ‖∫ z in fundDom N, (((1 - imsAlpha Y L (ofUHP z) : ℝ) : ℂ)) * v (ofUHP z) ∂volume‖ ≤
        Real.sqrt (Qcard / (2 * Y)) := by
      refine ((norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun (measurableSet_fundDom_local N)
        fun z _ => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h1mα_nn z)])).trans ?_
      let a_int := ∫ z in fundDom N, (1 - imsAlpha Y L (ofUHP z)) ∂volume
      have ha_nn : 0 ≤ a_int := integral_nonneg fun z => h1mα_nn z
      by_cases ha0 : a_int = 0
      · obtain ⟨Mv, -, hMv⟩ := isTestFn_bounded_and_grad hv
        have h1 := setIntegral_mono_on hprod_int (h1mα_int.mul_const Mv)
          (measurableSet_fundDom_local N) fun z _ => mul_le_mul_of_nonneg_left (hMv z).1 (h1mα_nn z)
        rw [integral_mul_const] at h1
        have ha0' : (∫ z in fundDom N, (1 - imsAlpha Y L (ofUHP z)) ∂volume) = 0 := ha0
        rw [ha0', zero_mul] at h1; exact h1.trans (Real.sqrt_nonneg _)
      · have ha_pos : 0 < a_int := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        let t := Real.sqrt a_int
        have ht_pos : 0 < t := Real.sqrt_pos.mpr ha_pos
        have hv2_int : IntegrableOn (fun z => ‖v (ofUHP z)‖ ^ 2) (fundDom N) volume :=
          (isTestFn_memLp hv).1.norm.integrable_sq
        have hle := setIntegral_mono_on hprod_int ((h1mα_int.const_mul (1 / (2 * t))).add (hv2_int.const_mul (t / 2)))
          (measurableSet_fundDom_local N) fun z _ => by
            have hsq : (1 - imsAlpha Y L (ofUHP z)) ^ 2 ≤ 1 - imsAlpha Y L (ofUHP z) := by
              nlinarith [h1mα_nn z, h1mα_le1 z]
            have h1 : 2 * t * ((1 - imsAlpha Y L (ofUHP z)) * ‖v (ofUHP z)‖) ≤
                (1 - imsAlpha Y L (ofUHP z)) + t ^ 2 * ‖v (ofUHP z)‖ ^ 2 := by
              nlinarith [sq_nonneg (1 - imsAlpha Y L (ofUHP z) - t * ‖v (ofUHP z)‖)]
            have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * t by positivity)
            have hL : 2 * t * ((1 - imsAlpha Y L (ofUHP z)) * ‖v (ofUHP z)‖) / (2 * t) =
                (1 - imsAlpha Y L (ofUHP z)) * ‖v (ofUHP z)‖ := by field_simp [ht_pos.ne']
            have hR : ((1 - imsAlpha Y L (ofUHP z)) + t ^ 2 * ‖v (ofUHP z)‖ ^ 2) / (2 * t) =
                1 / (2 * t) * (1 - imsAlpha Y L (ofUHP z)) + t / 2 * ‖v (ofUHP z)‖ ^ 2 := by
              field_simp [ht_pos.ne']
            rw [hL, hR] at hdiv; exact hdiv
        dsimp only [Pi.add_apply] at hle
        rw [integral_add (h1mα_int.const_mul _) (hv2_int.const_mul _), integral_const_mul,
          integral_const_mul, hsq_v, mul_one] at hle
        exact (hle.trans_eq (by
          change 1 / (2 * t) * a_int + t / 2 = t
          have : t ^ 2 = a_int := Real.sq_sqrt ha_nn; field_simp [ht_pos.ne']; linarith)).trans
          (Real.sqrt_le_sqrt h1mα_fd)
    dsimp [c]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hIα_pos.le),
      hmean_eq, norm_neg]
    have hIα_inv : Iα⁻¹ ≤ 2 / μ0 := by
      rw [inv_le_iff_one_le_mul₀' hIα_pos]
      have := mul_le_mul_of_nonneg_left hIα_ge (show 0 ≤ 2 / μ0 by positivity)
      linarith [show 2 / μ0 * (μ0 / 2) = 1 by field_simp [hμ0_pos.ne']]
    exact (mul_le_mul hIα_inv hcs (norm_nonneg _) (by positivity)).trans_eq (by
      rw [show Qcard / (2 * Y) = (Qcard / 2) / Y by ring, Real.sqrt_div (by positivity)]; ring)
  refine ⟨c, hc_bd, ⟨(Complex.ofRealCLM.contDiff.comp_contDiffOn hα_sm).mul (hv.1.sub contDiffOn_const),
    fun γ hγ p hp => by dsimp only; rw [imsAlpha_mobius Y L γ hp, hv.2.1 γ hγ p hp],
    ⟨Y * Real.exp L, by positivity, fun g p hp => by
      have hp2 : 0 < p.2 := lt_of_lt_of_le (by positivity) hp
      have hp_uhp : p ∈ upperHalfPlaneSet := hp2
      dsimp only; rw [imsAlpha_mobius Y L g hp_uhp, imsAlpha_apply Y L hp2]
      have hge1 : 1 ≤ (Real.log (maxIm ⟨⟨p.1, p.2⟩, hp2⟩) - Real.log Y) / L := by
        rw [le_div_iff₀ hL, one_mul, le_sub_iff_add_le, ← Real.log_exp L, add_comm,
          ← Real.log_mul hY_pos.ne' (Real.exp_pos L).ne']
        exact Real.log_le_log (by positivity) (hp.trans (by simpa using le_maxIm 1 ⟨⟨p.1, p.2⟩, hp2⟩))
      unfold psiCut; rw [Real.smoothTransition.one_of_one_le hge1, mul_one, Real.cos_pi_div_two,
        Complex.ofReal_zero, zero_mul]⟩, ?_⟩⟩
  have hαc_int : IntegrableOn (fun z => ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c) (fundDom N) volume :=
    (Complex.ofRealCLM.integrable_comp hint_α).mul_const c
  rw [show (fun z => ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * (v (ofUHP z) - c)) =
      fun z => ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) - ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c by
        ext z; ring,
    integral_sub hαv_int hαc_int, integral_mul_const,
    show (∫ z in fundDom N, ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) ∂volume) = ((Iα : ℝ) : ℂ) from integral_ofReal]
  dsimp [c]; rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hIα_pos.ne', Complex.ofReal_one, one_mul, sub_self]

private lemma ims_cusp_shift_energies {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {Y L Cη : ℝ} (hY2 : 2 ≤ Y) (hL : 0 < L) (hCη : ∀ t, |deriv Real.smoothTransition t| ≤ Cη)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) (c : ℂ)
    (hw : IsTestFn N (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * (v p - c)))
    (hIαv2_le1 : congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) ≤ 1)
    (hGαv_le1 : congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * v p)) ≤ 1) :
    let μ0 : ℝ := (volume : Measure ℍ).real (fundDom N)
    let DL : ℝ := (Real.pi / 2) * Cη / L
    congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) - 2 * ‖c‖ * Real.sqrt μ0 ≤
      congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * (v p - c)‖ ^ 2) ∧
    congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * (v p - c))) ≤
      congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * v p)) +
        2 * ‖c‖ * DL * Real.sqrt μ0 + (‖c‖ * DL) ^ 2 * μ0 := by
  intro μ0 DL
  have hμ0_pos : 0 < μ0 := ENNReal.toReal_pos (volume_fundDom_pos N).ne' (volume_fundDom_lt_top N).ne
  have hsqμ0_pos : 0 < Real.sqrt μ0 := Real.sqrt_pos.mpr hμ0_pos
  have hDL_nn : 0 ≤ DL := by
    have hCη_nn : 0 ≤ Cη := le_trans (abs_nonneg _) (hCη 0)
    dsimp [DL]; positivity
  have : IsFiniteMeasure (hypMeas N) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
  have hα_sm := (contDiffOn_ims hY2 hL).1
  let w : ℝ × ℝ → ℂ := fun p => ((imsAlpha Y L p : ℝ) : ℂ) * (v p - c)
  obtain ⟨Mv, -, hMv⟩ := isTestFn_grad_sq_le hv
  obtain ⟨Mw, -, hMw⟩ := isTestFn_grad_sq_le hw
  constructor
  · have h1 : congruenceIntegral N (fun p => ‖w p‖ ^ 2) = ∫ z in fundDom N, ‖w (ofUHP z)‖ ^ 2 ∂volume :=
      congruenceIntegral_eq_integral_fundDom (F := fun p => ‖w p‖ ^ 2) h4
        (fun γ hγ p hp => by dsimp only [w]; rw [imsAlpha_mobius Y L γ hp, hv.2.1 γ hγ p hp])
        (integrableOn_tile_of_bounded (hw.1.continuousOn.norm.pow 2) (B := Mw ^ 2) fun z => by
          dsimp only [Pi.pow_apply, w]
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hMw z).1 2)
    have h2 : congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) =
        ∫ z in fundDom N, ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ^ 2 ∂volume :=
      congruenceIntegral_eq_integral_fundDom (F := fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) h4
        (fun γ hγ p hp => by rw [imsAlpha_mobius Y L γ hp, hv.2.1 γ hγ p hp])
        (integrableOn_tile_of_bounded (((Complex.continuous_ofReal.comp_continuousOn hα_sm.continuousOn).mul
          hv.1.continuousOn).norm.pow 2) (B := Mv ^ 2) fun z => by
          dsimp only [Pi.pow_apply, Function.comp_apply, Pi.mul_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, imsAlpha_ofUHP]
          have hcos : |Real.cos (psiCut Y L (maxIm z))| ^ 2 ≤ 1 := by
            nlinarith [Real.abs_cos_le_one (psiCut Y L (maxIm z)), abs_nonneg (Real.cos (psiCut Y L (maxIm z)))]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hMv z).1 2, sq_nonneg ‖v (ofUHP z)‖])
    change congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2) - 2 * ‖c‖ * Real.sqrt μ0 ≤
      congruenceIntegral N (fun p => ‖w p‖ ^ 2)
    rw [h1, h2]
    have hαv2_int : IntegrableOn (fun z => ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ^ 2) (fundDom N) volume :=
      Integrable.of_bound ((((Complex.continuous_ofReal.comp_continuousOn hα_sm.continuousOn).mul
        hv.1.continuousOn).norm.pow 2).comp_continuous (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im)
        ofUHP_mem_uhp).aestronglyMeasurable (Mv ^ 2) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, imsAlpha_ofUHP]
          have hcos : |Real.cos (psiCut Y L (maxIm z))| ^ 2 ≤ 1 := by
            nlinarith [Real.abs_cos_le_one (psiCut Y L (maxIm z)), abs_nonneg (Real.cos (psiCut Y L (maxIm z)))]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hMv z).1 2, sq_nonneg ‖v (ofUHP z)‖])
    have hle := setIntegral_mono_on ((hαv2_int.const_mul (1 - ‖c‖ * Real.sqrt μ0)).sub
      (integrableOn_const (volume_fundDom_lt_top N).ne (C := ‖c‖ / Real.sqrt μ0)))
      (isTestFn_memLp hw).1.norm.integrable_sq (measurableSet_fundDom_local N) fun z _ => by
        have hweq : w (ofUHP z) = ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) -
            ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c := by dsimp [w]; ring
        change _ ≤ ‖w (ofUHP z)‖ ^ 2; rw [hweq]
        have hα1 : ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c‖ ≤ ‖c‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, imsAlpha_ofUHP]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
        have htri : ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ - ‖c‖ ≤
            ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) - ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c‖ := by
          linarith [norm_sub_norm_le (((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)) (((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c)]
        have hsq : ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ^ 2 -
            2 * ‖c‖ * ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ≤
            ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) - ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c‖ ^ 2 := by
          rcases le_or_gt 0 (‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ - ‖c‖) with hnn | hneg
          · nlinarith [pow_le_pow_left₀ hnn htri 2, sq_nonneg ‖c‖]
          · nlinarith [sq_nonneg ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z) - ((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * c‖,
              norm_nonneg (((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z))]
        have hamgm : 2 * ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ≤
            Real.sqrt μ0 * ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ ^ 2 + 1 / Real.sqrt μ0 := by
          field_simp [hsqμ0_pos]
          nlinarith only [sq_nonneg (Real.sqrt μ0 * ‖((imsAlpha Y L (ofUHP z) : ℝ) : ℂ) * v (ofUHP z)‖ - 1)]
        dsimp only [Pi.sub_apply]
        rw [div_eq_mul_one_div ‖c‖]
        linarith only [hsq,mul_le_mul_of_nonneg_left hamgm (norm_nonneg c)]
    dsimp only [Pi.sub_apply] at hle
    rw [integral_sub (hαv2_int.const_mul _) (integrableOn_const (volume_fundDom_lt_top N).ne),
      integral_const_mul, setIntegral_const, smul_eq_mul,
      show (volume : Measure ℍ).real (fundDom N) = μ0 from rfl,
      show μ0 * (‖c‖ / Real.sqrt μ0) = ‖c‖ * Real.sqrt μ0 by
        field_simp [hsqμ0_pos.ne']; ring_nf; simp [Real.sq_sqrt hμ0_pos.le]; ring,
      ← h2] at hle
    rw [← h2]
    dsimp only [w] at hle ⊢
    linarith only [hle, mul_le_mul_of_nonneg_left hIαv2_le1 (show 0 ≤ ‖c‖ * Real.sqrt μ0 by positivity)]
  · have hαv_sm : ContDiffOn ℝ ∞ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) upperHalfPlaneSet :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hα_sm).mul hv.1
    have hαc_sm : ContDiffOn ℝ ∞ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) upperHalfPlaneSet :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hα_sm).mul contDiffOn_const
    have hαv_bd : ∀ z : ℍ, hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) ≤
        4 * Mw ^ 2 + 2 * (‖c‖ * DL) ^ 2 := fun z => by
      have hadd : (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) = w + (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) := by
        ext r; dsimp [w]; ring
      have hd1 : DifferentiableAt ℝ w (ofUHP z) :=
        (hw.1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      have hd2 := (hαc_sm.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      have hpx : partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) =
          partialX w (ofUHP z) + partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z) := by
        unfold partialX; rw [hadd, fderiv_add hd1 hd2]; rfl
      have hpy : partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) =
          partialY w (ofUHP z) + partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z) := by
        unfold partialY; rw [hadd, fderiv_add hd1 hd2]; rfl
      have hmwz : hypGradSqC w (ofUHP z) ≤ 2 * Mw ^ 2 := (hMw z).2
      have hac := ims_alpha_grad_bd hY2 hL hCη c (ofUHP_mem_uhp z)
      have h2 : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]
      unfold hypGradSqC at hmwz hac ⊢; rw [hpx, hpy]
      nlinarith [h2 (partialX w (ofUHP z)) (partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)),
        h2 (partialY w (ofUHP z)) (partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)),
        sq_nonneg (ofUHP z).2]
    have h1 := congruenceIntegral_eq_integral_fundDom h4 (hypGradSqC_inv hw)
      (integrableOn_tile_of_bounded (hypGradSqC_continuousOn hw.1) (B := 2 * Mw ^ 2) fun z => by
        rw [Real.norm_of_nonneg (by unfold hypGradSqC; positivity)]; exact (hMw z).2)
    have h2 : congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * v p)) =
        ∫ z in fundDom N, hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) ∂volume :=
      congruenceIntegral_eq_integral_fundDom h4 (fun γ hγ p hp => by
        rw [hypGradSqC_comp_mobius γ hαv_sm hp]
        have hfeq : fderiv ℝ (fun r => ((imsAlpha Y L (mobiusAct γ r) : ℝ) : ℂ) * v (mobiusAct γ r)) p =
            fderiv ℝ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) p :=
          Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds hp)
            fun r hr => by dsimp only; rw [imsAlpha_mobius Y L γ hr, hv.2.1 γ hγ r hr])
        unfold hypGradSqC partialX partialY; rw [hfeq])
        (integrableOn_tile_of_bounded (hypGradSqC_continuousOn hαv_sm) (B := 4 * Mw ^ 2 + 2 * (‖c‖ * DL) ^ 2) fun z => by
          rw [Real.norm_of_nonneg (by unfold hypGradSqC; positivity)]; exact hαv_bd z)
    rw [h1, h2]
    have hgw_int : IntegrableOn (fun z => hypGradSqC w (ofUHP z)) (fundDom N) volume :=
      Integrable.of_bound ((hypGradSqC_continuousOn hw.1).comp_continuous
        (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) ofUHP_mem_uhp).aestronglyMeasurable
        (2 * Mw ^ 2) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (by unfold hypGradSqC; positivity)]; exact (hMw z).2)
    have hgαv_int : IntegrableOn (fun z => hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z))
        (fundDom N) volume :=
      Integrable.of_bound ((hypGradSqC_continuousOn hαv_sm).comp_continuous
        (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im) ofUHP_mem_uhp).aestronglyMeasurable
        (4 * Mw ^ 2 + 2 * (‖c‖ * DL) ^ 2) (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (by unfold hypGradSqC; positivity)]; exact hαv_bd z)
    have hle := setIntegral_mono_on hgw_int
      ((hgαv_int.const_mul (1 + ‖c‖ * DL * Real.sqrt μ0)).add
        (integrableOn_const (volume_fundDom_lt_top N).ne (C := ‖c‖ * DL / Real.sqrt μ0 + (‖c‖ * DL) ^ 2)))
      (measurableSet_fundDom_local N) fun z _ => by
        have hsub : w = (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) - (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) := by
          ext r; dsimp [w]; ring
        have hd1 := (hαv_sm.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
        have hd2 := (hαc_sm.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
        have hpx : partialX w (ofUHP z) = partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) -
            partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z) := by
          unfold partialX; rw [hsub, fderiv_sub hd1 hd2]; rfl
        have hpy : partialY w (ofUHP z) = partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) -
            partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z) := by
          unfold partialY; rw [hsub, fderiv_sub hd1 hd2]; rfl
        set A1 := Real.sqrt (hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z))
        set A2 := Real.sqrt (hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z))
        have hA1_sq : A1 ^ 2 = hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z) :=
          Real.sq_sqrt (by unfold hypGradSqC; positivity)
        have hA2_sq : A2 ^ 2 = hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z) :=
          Real.sq_sqrt (by unfold hypGradSqC; positivity)
        have hA2_le : A2 ≤ ‖c‖ * DL := by
          rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg c) hDL_nn)]
          exact Real.sqrt_le_sqrt (ims_alpha_grad_bd hY2 hL hCη c (ofUHP_mem_uhp z))
        have hcross : z.im ^ 2 * (‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
            ‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖ +
            ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
            ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖) ≤ A1 * A2 := by
          have hsq_le : (z.im ^ 2 * (‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
              ‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖ +
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖)) ^ 2 ≤ (A1 * A2) ^ 2 := by
            rw [mul_pow, mul_pow, hA1_sq, hA2_sq]; unfold hypGradSqC; dsimp only [ofUHP]
            nlinarith [sq_nonneg (‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (z.re, z.im)‖ *
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (z.re, z.im)‖ -
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (z.re, z.im)‖ *
              ‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (z.re, z.im)‖), sq_nonneg (z.im ^ 2)]
          have hA12_nn : 0 ≤ A1 * A2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hL_nn : 0 ≤ z.im ^ 2 * (‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
              ‖partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖ +
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z)‖ *
              ‖partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z)‖) := by positivity
          nlinarith [hsq_le]
        have hcs_2d : hypGradSqC w (ofUHP z) ≤ (A1 + A2) ^ 2 := by
          have hsq_exp : (A1 + A2) ^ 2 = A1 ^ 2 + 2 * (A1 * A2) + A2 ^ 2 := by ring
          rw [hsq_exp, hA1_sq, hA2_sq]
          unfold hypGradSqC at *; rw [hpx, hpy]
          have hx := norm_sub_le (partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z))
            (partialX (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z))
          have hy := norm_sub_le (partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * v r) (ofUHP z))
            (partialY (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP z))
          dsimp only [ofUHP] at hx hy hcross ⊢
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2, pow_le_pow_left₀ (norm_nonneg _) hy 2,
            sq_nonneg z.im, hcross]
        have hamgm : 2 * A1 ≤ Real.sqrt μ0 * A1 ^ 2 + 1 / Real.sqrt μ0 := by
          field_simp [hsqμ0_pos]
          nlinarith only [sq_nonneg (Real.sqrt μ0 * A1 - 1)]
        have hmul : 2 * A1 * A2 ≤ (‖c‖ * DL) * (Real.sqrt μ0 * A1 ^ 2 + 1 / Real.sqrt μ0) := by
          calc 2 * A1 * A2 ≤ 2 * A1 * (‖c‖ * DL) := mul_le_mul_of_nonneg_left hA2_le (by positivity)
            _ = (‖c‖ * DL) * (2 * A1) := by ring
            _ ≤ (‖c‖ * DL) * (Real.sqrt μ0 * A1 ^ 2 + 1 / Real.sqrt μ0) :=
                mul_le_mul_of_nonneg_left hamgm (mul_nonneg (norm_nonneg c) hDL_nn)
        dsimp only [Pi.add_apply]; rw [← hA1_sq]
        rw [div_eq_mul_one_div (‖c‖ * DL)]
        linarith only [hcs_2d, hmul, pow_le_pow_left₀ (show 0 ≤ A2 by positivity) hA2_le 2]
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (hgαv_int.const_mul _) (integrableOn_const (volume_fundDom_lt_top N).ne),
      integral_const_mul, setIntegral_const, smul_eq_mul,
      show (volume : Measure ℍ).real (fundDom N) = μ0 from rfl,
      show μ0 * (‖c‖ * DL / Real.sqrt μ0 + (‖c‖ * DL) ^ 2) = ‖c‖ * DL * Real.sqrt μ0 + (‖c‖ * DL) ^ 2 * μ0 by
        field_simp [hsqμ0_pos.ne']; ring_nf; simp [Real.sq_sqrt hμ0_pos.le]; ring,
      ← h2] at hle
    rw [← h2]
    linarith only [hle, mul_le_mul_of_nonneg_left hGαv_le1 (show 0 ≤ ‖c‖ * DL * Real.sqrt μ0 by positivity)]

lemma ims_cusp_tail_bound {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 3 / 16)
    (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : ℕ) (_ : 2 ≤ H) (η : ℝ) (_ : 0 < η),
      ∀ {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v),
        ‖(embedTest N v hv) 0‖ ^ 2 = 1 →
        ‖embedTest N v hv‖ ^ 2 < 1 + lam + η →
        (∑ q : (sl2CongruenceReduction N).range,
          ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2},
            ‖v (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 < ε := by
  obtain ⟨Cη, hCη0, hCη⟩ := exists_smoothTransition_deriv_bound
  have hδ : 0 < 1 / 4 - lam := by linarith
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let μ0 : ℝ := (volume : Measure ℍ).real (fundDom N)
  have hμ0_pos : 0 < μ0 := ENNReal.toReal_pos (volume_fundDom_pos N).ne' (volume_fundDom_lt_top N).ne
  let Qcard : ℝ := (Fintype.card (sl2CongruenceReduction N).range : ℝ)
  let L : ℝ := max 1 (4 * ((Real.pi / 2) * Cη) / Real.sqrt ((1 / 4 - lam) * ε'))
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  let DL : ℝ := (Real.pi / 2) * Cη / L
  have hDL_nn : 0 ≤ DL := by dsimp [DL]; positivity
  have hL_bd : DL ^ 2 ≤ (1 / 4 - lam) * ε' / 16 := by
    have hsq_pos : 0 < Real.sqrt ((1 / 4 - lam) * ε') := Real.sqrt_pos.mpr (mul_pos hδ hε'_pos)
    have h1 : DL ≤ Real.sqrt ((1 / 4 - lam) * ε') / 4 := by
      dsimp [DL]; rw [div_le_div_iff₀ hL (by norm_num : (0 : ℝ) < 4)]
      nlinarith [(div_le_iff₀ hsq_pos).mp (le_max_right 1 (4 * ((Real.pi / 2) * Cη) / Real.sqrt ((1 / 4 - lam) * ε')))]
    have h2 := pow_le_pow_left₀ hDL_nn h1 2
    rw [div_pow (Real.sqrt _) 4, Real.sq_sqrt (mul_pos hδ hε'_pos).le] at h2; norm_num at h2; exact h2
  let K_c : ℝ := (2 / μ0) * Real.sqrt (Qcard / 2)
  let B_err : ℝ := 2 * lam * K_c * Real.sqrt μ0 + 2 * K_c * DL * Real.sqrt μ0 + (K_c * DL * Real.sqrt μ0) ^ 2 + 1
  let Y : ℝ := max (max 2 (2 * Qcard / μ0)) ((4 * B_err / ((1 / 4 - lam) * ε')) ^ 2 + 1)
  have hY2 : 2 ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hY_pos : 0 < Y := by linarith
  have hY_vol : Qcard / (2 * Y) ≤ μ0 / 2 := by
    have : 2 * Qcard / μ0 ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hμ0_pos] at this; nlinarith
  have hY_err : B_err / Real.sqrt Y < (1 / 4 - lam) * ε' / 4 := by
    have hB_pos : 0 < B_err := by dsimp [B_err, K_c]; positivity
    have h2 : 4 * B_err / ((1 / 4 - lam) * ε') < Real.sqrt Y := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * B_err / ((1 / 4 - lam) * ε'))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hY_pos)]
    linarith [(div_lt_iff₀ (mul_pos hδ hε'_pos)).mp h2]
  let H : ℕ := max 2 (⌈Y * Real.exp L⌉₊ + 1)
  have hH_ge : Y * Real.exp L ≤ (H : ℝ) := by
    have h1 : (⌈Y * Real.exp L⌉₊ : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast le_max_right 2 (⌈Y * Real.exp L⌉₊ + 1)
    linarith [Nat.le_ceil (Y * Real.exp L)]
  let η : ℝ := (1 / 4 - lam) * ε' / 4
  refine ⟨H, le_max_left _ _, η, by dsimp [η]; positivity, fun {v} hv hv1 hv_norm => ?_⟩
  obtain ⟨c, hc_bd, hw⟩ := ims_cusp_mean_shift h4 hY2 hL hY_vol hv hv1
  let w : ℝ × ℝ → ℂ := fun p => ((imsAlpha Y L p : ℝ) : ℂ) * (v p - c)
  obtain ⟨hL2_split, hhardy_all, hims_grad⟩ := ims_congruence_identities h4 hY2 hL hCη hv
  rw [← embedTest_L2_eq_congruenceIntegral h4 hv, hv1] at hL2_split hims_grad
  let Iαv2 := congruenceIntegral N (fun p => ‖((imsAlpha Y L p : ℝ) : ℂ) * v p‖ ^ 2)
  let Iβv2 := congruenceIntegral N (fun p => ‖((imsBeta Y L p : ℝ) : ℂ) * v p‖ ^ 2)
  let Gαv := congruenceIntegral N (hypGradSqC (fun p => ((imsAlpha Y L p : ℝ) : ℂ) * v p))
  let Gβv := congruenceIntegral N (hypGradSqC (fun p => ((imsBeta Y L p : ℝ) : ℂ) * v p))
  have hGv : congruenceIntegral N (hypGradSqC v) < lam + η := by
    rw [← embedTest_grad_eq_congruenceIntegral h4 hv]
    have hnorm : ‖embedTest N v hv‖ ^ 2 =
        ‖(embedTest N v hv) 0‖ ^ 2 + ‖(embedTest N v hv) 1‖ ^ 2 + ‖(embedTest N v hv) 2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    linarith
  have hIαv2_le1 : Iαv2 ≤ 1 := by
    have : 0 ≤ Iβv2 := div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity) two_pos.le
    linarith
  have hGαv_le1 : Gαv ≤ 1 := by
    have : 0 ≤ Gβv := div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by unfold hypGradSqC; positivity) two_pos.le
    have hDL_le : DL ^ 2 ≤ 1 / 64 := by nlinarith
    have hη_le : η ≤ 1 / 16 := by dsimp [η]; nlinarith
    have : Gαv + Gβv ≤ congruenceIntegral N (hypGradSqC v) + DL ^ 2 * 1 := hims_grad
    linarith
  have hray_w : lam * congruenceIntegral N (fun p => ‖w p‖ ^ 2) ≤ congruenceIntegral N (hypGradSqC w) := by
    let xw : SobH N := ⟨embedTest N w hw, Submodule.le_topologicalClosure (testSubmodule N) ⟨w, hw, rfl⟩⟩
    have hr := hray xw; rw [gramM_re_eq_norm_sq, norm_sq_SobH] at hr
    have h1 := embedTest_L2_eq_congruenceIntegral h4 hw
    have h2 := embedTest_grad_eq_congruenceIntegral h4 hw
    have hr' : (1 + lam) * ‖(embedTest N w hw) 0‖ ^ 2 ≤
        ‖(embedTest N w hw) 0‖ ^ 2 + (‖(embedTest N w hw) 1‖ ^ 2 + ‖(embedTest N w hw) 2‖ ^ 2) := by
      change (1 + lam) * ‖(embedTest N w hw) 0‖ ^ 2 ≤
        ‖(embedTest N w hw) 0‖ ^ 2 + ‖(embedTest N w hw) 1‖ ^ 2 + ‖(embedTest N w hw) 2‖ ^ 2 at hr
      linarith
    rw [h1, h2] at hr'; linarith
  obtain ⟨hIw_ge, hGw_le⟩ := ims_cusp_shift_energies h4 hY2 hL hCη hv c hw hIαv2_le1 hGαv_le1
  have herr_sum : 2 * lam * ‖c‖ * Real.sqrt μ0 + 2 * ‖c‖ * DL * Real.sqrt μ0 + (‖c‖ * DL) ^ 2 * μ0 ≤
      B_err / Real.sqrt Y := by
    have hY_ge1 : 1 ≤ Real.sqrt Y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hsq_c : ‖c‖ ^ 2 ≤ K_c ^ 2 / Real.sqrt Y := by
      have h1 : ‖c‖ ^ 2 ≤ K_c ^ 2 / Y := by
        have := pow_le_pow_left₀ (norm_nonneg c) hc_bd 2; rwa [div_pow, Real.sq_sqrt hY_pos.le] at this
      exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hY_pos)
        (by nlinarith [Real.sq_sqrt hY_pos.le]))
    have ht1 : 2 * lam * ‖c‖ * Real.sqrt μ0 ≤ 2 * lam * K_c * Real.sqrt μ0 / Real.sqrt Y := by
      have := mul_le_mul_of_nonneg_left hc_bd (show 0 ≤ 2 * lam * Real.sqrt μ0 by positivity); linarith [show
        2 * lam * Real.sqrt μ0 * (K_c / Real.sqrt Y) = 2 * lam * K_c * Real.sqrt μ0 / Real.sqrt Y by ring]
    have ht2 : 2 * ‖c‖ * DL * Real.sqrt μ0 ≤ 2 * K_c * DL * Real.sqrt μ0 / Real.sqrt Y := by
      have := mul_le_mul_of_nonneg_left hc_bd (show 0 ≤ 2 * DL * Real.sqrt μ0 by positivity); linarith [show
        2 * DL * Real.sqrt μ0 * (K_c / Real.sqrt Y) = 2 * K_c * DL * Real.sqrt μ0 / Real.sqrt Y by ring]
    have ht3 : (‖c‖ * DL) ^ 2 * μ0 ≤ (K_c * DL * Real.sqrt μ0) ^ 2 / Real.sqrt Y := by
      have hμsq : (K_c * DL * Real.sqrt μ0) ^ 2 = K_c ^ 2 * (DL ^ 2 * μ0) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hμ0_pos.le]; ring
      rw [hμsq, mul_pow]
      linarith [mul_le_mul_of_nonneg_right hsq_c (show 0 ≤ DL ^ 2 * μ0 by positivity),
        show K_c ^ 2 / Real.sqrt Y * (DL ^ 2 * μ0) = K_c ^ 2 * (DL ^ 2 * μ0) / Real.sqrt Y by ring]
    dsimp [B_err]; have : 0 ≤ 1 / Real.sqrt Y := by positivity
    linarith [show (2 * lam * K_c * Real.sqrt μ0 + 2 * K_c * DL * Real.sqrt μ0 + (K_c * DL * Real.sqrt μ0) ^ 2 + 1) / Real.sqrt Y =
      2 * lam * K_c * Real.sqrt μ0 / Real.sqrt Y + 2 * K_c * DL * Real.sqrt μ0 / Real.sqrt Y +
      (K_c * DL * Real.sqrt μ0) ^ 2 / Real.sqrt Y + 1 / Real.sqrt Y by ring]
  have hIβ_lt : Iβv2 < ε' := by
    refine lt_of_mul_lt_mul_left (a := 1 / 4 - lam) ?_ hδ.le
    have hlam_w := mul_le_mul_of_nonneg_left hIw_ge hlam0
    have hmain : lam * (Iαv2 + Iβv2) + (1 / 4 - lam) * Iβv2 ≤
        Gαv + Gβv + (2 * lam * ‖c‖ * Real.sqrt μ0 + 2 * ‖c‖ * DL * Real.sqrt μ0 + (‖c‖ * DL) ^ 2 * μ0) := by
      linarith [hlam_w, hray_w, hGw_le, hhardy_all]
    rw [hL2_split, mul_one] at hmain
    have hDL_eq : DL ^ 2 = ((Real.pi / 2) * Cη / L) ^ 2 := rfl
    have : Gαv + Gβv ≤ congruenceIntegral N (hypGradSqC v) + DL ^ 2 * 1 := hims_grad
    dsimp [η] at hGv
    linarith [hGv, herr_sum, hL_bd, hY_err, hDL_eq, mul_pos hδ hε'_pos]
  have htail_le : (∑ q : (sl2CongruenceReduction N).range,
      ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2},
        ‖v (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 ≤ Iβv2 := by
    have hβ_sm := (contDiffOn_ims hY2 hL).2
    obtain ⟨Mv, -, hMv⟩ := isTestFn_bounded_and_grad hv
    dsimp [Iβv2]; rw [congruenceIntegral]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => ?_) two_pos.le
    let gq := congruenceLift N q
    have hβ_one : ∀ p ∈ modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2},
        ‖((imsBeta Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 = ‖v (mobiusAct gq p)‖ ^ 2 :=
      fun p ⟨hp, hpH⟩ => by
        rw [imsBeta_mobius Y L gq hp.2.2.2, imsBeta_eq_on_modularD0 hY2 hL hp]
        have hge1 : 1 ≤ (Real.log p.2 - Real.log Y) / L := by
          rw [le_div_iff₀ hL, one_mul, le_sub_iff_add_le, ← Real.log_exp L, add_comm,
            ← Real.log_mul hY_pos.ne' (Real.exp_pos L).ne']
          exact Real.log_le_log (by positivity) (hH_ge.trans hpH.le)
        unfold psiCut; rw [Real.smoothTransition.one_of_one_le hge1, mul_one, Real.sin_pi_div_two,
          Complex.ofReal_one, one_mul]
    have hcongr : (∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2},
          ‖((imsBeta Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) =
        ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2},
          ‖v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2 :=
      setIntegral_congr_fun
        (isOpen_modularD0_local.measurableSet.inter (measurableSet_lt measurable_const continuous_snd.measurable))
        fun p hp => by rw [hβ_one p hp]
    have hint_βv : IntegrableOn (fun p => ‖((imsBeta Y L (mobiusAct gq p) : ℝ) : ℂ) * v (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) modularD0 :=
      integrableOn_modularD0_of_bdd
        ((((Complex.continuous_ofReal.comp_continuousOn (hβ_sm.continuousOn.comp (mobiusAct_contDiff gq).continuousOn
          fun _ hp => mobiusAct_mem_uhp gq hp)).mul
          (hv.1.continuousOn.comp (mobiusAct_contDiff gq).continuousOn fun _ hp => mobiusAct_mem_uhp gq hp)).norm.pow 2).mono
          fun _ hp => hp.2.2.2) (B := Mv ^ 2) fun p hp => by
        rw [abs_of_nonneg (sq_nonneg _), imsBeta_mobius Y L gq hp.2.2.2, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, imsBeta_apply Y L hp.2.2.2]
        have h1 : |Real.sin (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩))| ^ 2 ≤ 1 := by
          exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
        have h2' := (hMv (gq • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at h2'
        change ‖v (mobiusAct gq p)‖ ≤ Mv at h2'
        exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans (pow_le_pow_left₀ (norm_nonneg _) h2' 2)
    unfold hypIntegralD0; dsimp only [gq] at hcongr hint_βv; rw [← hcongr]
    exact setIntegral_mono_set hint_βv (Filter.Eventually.of_forall fun _ => by positivity)
      (Filter.Eventually.of_forall fun _ h => h.1)
  linarith

end

end Kontorovich.ApollonianLocalGlobal
