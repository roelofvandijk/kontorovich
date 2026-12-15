module

public import Kontorovich.ApollonianLocalGlobal.RellichTiles

import Kontorovich.ApollonianLocalGlobal.SelbergGapLubotzky
import Kontorovich.ApollonianLocalGlobal.SelbergGapPoincare
import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Pointwise Real Topology

noncomputable section

/-! ### 4. `SL(2, ℤ)`-Invariant IMS Localization & Cusp Hardy Tail Bound -/

def maxIm (z : ℍ) : ℝ := ((ModularGroup.exists_max_im z).choose • z).im

lemma le_maxIm (g : SL(2, ℤ)) (z : ℍ) : (g • z).im ≤ maxIm z :=
  (ModularGroup.exists_max_im z).choose_spec g

private lemma maxIm_smul (h : SL(2, ℤ)) (z : ℍ) : maxIm (h • z) = maxIm z :=
  le_antisymm
    (by simpa [maxIm, mul_smul] using le_maxIm ((ModularGroup.exists_max_im (h • z)).choose * h) z)
    (by simpa [maxIm, mul_smul, inv_smul_smul] using le_maxIm ((ModularGroup.exists_max_im z).choose * h⁻¹) (h • z))

private lemma maxIm_eq_im_of_one_lt {z : ℍ} (hz : 1 < z.im) : maxIm z = z.im := by
  refine le_antisymm ?_ (by simpa using le_maxIm 1 z)
  let g : SL(2, ℤ) := (ModularGroup.exists_max_im z).choose
  change (g • z).im ≤ z.im
  have him_eq : (g • z).im = z.im / mobiusDenom g (ofUHP z) :=
    congrArg Prod.snd (mobiusAct_ofUHP g z).symm
  rw [him_eq]; unfold mobiusDenom
  by_cases hc : g 1 0 = 0
  · have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp [h1]
    simp [hc, hd]
  · have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      nlinarith [sq_abs (g 1 0 : ℝ)]
    have hden : 1 < ((g 1 0 : ℝ) * (ofUHP z).1 + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * (ofUHP z).2) ^ 2 := by
      dsimp only [ofUHP]
      nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)), mul_pow (g 1 0 : ℝ) z.im 2]
    exact div_le_self z.im_pos.le hden.le

private lemma maxIm_lt_two_of_im_bounds {z : ℍ} (h1 : 3 / 4 < z.im) (h2 : z.im < 2) :
    maxIm z < 2 := by
  let g : SL(2, ℤ) := (ModularGroup.exists_max_im z).choose
  change (g • z).im < 2
  have him_eq : (g • z).im = z.im / mobiusDenom g (ofUHP z) :=
    congrArg Prod.snd (mobiusAct_ofUHP g z).symm
  rw [him_eq]; unfold mobiusDenom
  by_cases hc : g 1 0 = 0
  · have hdet := g.property; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hd : (g 1 1 : ℝ) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> simp [h1']
    simp [hc, hd, h2]
  · have hc1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(g 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      nlinarith [sq_abs (g 1 0 : ℝ)]
    have hden : z.im ^ 2 ≤ ((g 1 0 : ℝ) * (ofUHP z).1 + (g 1 1 : ℝ)) ^ 2 + ((g 1 0 : ℝ) * (ofUHP z).2) ^ 2 := by
      dsimp only [ofUHP]
      nlinarith [sq_nonneg ((g 1 0 : ℝ) * z.re + (g 1 1 : ℝ)), mul_pow (g 1 0 : ℝ) z.im 2]
    rw [div_lt_iff₀ (lt_of_lt_of_le (sq_pos_of_pos z.im_pos) hden)]; nlinarith [h1]

def psiCut (Y L y : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((Real.log y - Real.log Y) / L)

lemma exists_smoothTransition_deriv_bound :
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Cη := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ))).continuous_deriv (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, by positivity, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left M 1)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; exact ht ⟨h.ge, by linarith⟩) with hlt | hgt
      · exact (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ))
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => Real.smoothTransition.zero_of_nonpos hs.le)).deriv
      · have hgt1 : 1 < t := by by_contra hle; exact ht ⟨hgt.le, not_lt.mp hle⟩
        exact (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (1 : ℝ))
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun s hs => Real.smoothTransition.one_of_one_le hs.le)).deriv
    rw [h0, abs_zero]; positivity

def imsAlpha (Y L : ℝ) (p : ℝ × ℝ) : ℝ :=
  if hp : 0 < p.2 then Real.cos (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp⟩)) else 0

def imsBeta (Y L : ℝ) (p : ℝ × ℝ) : ℝ :=
  if hp : 0 < p.2 then Real.sin (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp⟩)) else 0

lemma imsAlpha_apply (Y L : ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    imsAlpha Y L p = Real.cos (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp⟩)) := by
  unfold imsAlpha; split_ifs; rfl

lemma imsBeta_apply (Y L : ℝ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    imsBeta Y L p = Real.sin (psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp⟩)) := by
  unfold imsBeta; split_ifs; rfl

lemma imsAlpha_ofUHP (Y L : ℝ) (z : ℍ) :
    imsAlpha Y L (ofUHP z) = Real.cos (psiCut Y L (maxIm z)) := by
  rw [imsAlpha_apply Y L z.im_pos]; rfl

private lemma imsBeta_ofUHP (Y L : ℝ) (z : ℍ) :
    imsBeta Y L (ofUHP z) = Real.sin (psiCut Y L (maxIm z)) := by
  rw [imsBeta_apply Y L z.im_pos]; rfl

lemma imsAlpha_mobius (Y L : ℝ) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    imsAlpha Y L (mobiusAct g p) = imsAlpha Y L p := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  have hgp : mobiusAct g p = ofUHP (g • z) := mobiusAct_ofUHP g z
  rw [hgp, imsAlpha_ofUHP, imsAlpha_apply Y L hp, maxIm_smul]

lemma imsBeta_mobius (Y L : ℝ) (g : SL(2, ℤ)) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    imsBeta Y L (mobiusAct g p) = imsBeta Y L p := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  have hgp : mobiusAct g p = ofUHP (g • z) := mobiusAct_ofUHP g z
  rw [hgp, imsBeta_ofUHP, imsBeta_apply Y L hp, maxIm_smul]

lemma ims_sq_add_sq (Y L : ℝ) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    imsAlpha Y L p ^ 2 + imsBeta Y L p ^ 2 = 1 := by
  rw [imsAlpha_apply Y L hp, imsBeta_apply Y L hp]; exact Real.cos_sq_add_sin_sq _

private lemma psiCut_eq_on_modularD0 {Y L : ℝ} (hY : 2 ≤ Y) (hL : 0 < L)
    {p : ℝ × ℝ} (hp : p ∈ modularD0) :
    psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp.2.2.2⟩) = psiCut Y L p.2 := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp.2.2.2⟩
  by_cases h1 : 1 < z.im
  · rw [maxIm_eq_im_of_one_lt h1]; rfl
  · push Not at h1
    have hp2_le1 : p.2 ≤ 1 := h1
    have hgt : 3 / 4 < z.im := by
      have : p.1 ^ 2 < 1 / 4 := by nlinarith [hp.1, hp.2.1]
      dsimp [z]; nlinarith [hp.2.2.1, hp.2.2.2]
    have hlt2 := maxIm_lt_two_of_im_bounds hgt (by linarith)
    have hpos_m : 0 < maxIm z := lt_of_lt_of_le z.im_pos (by simpa using le_maxIm 1 z)
    unfold psiCut
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.log_le_log hpos_m (by linarith))) hL.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.log_le_log hp.2.2.2 (by linarith))) hL.le)]

lemma imsAlpha_eq_on_modularD0 {Y L : ℝ} (hY : 2 ≤ Y) (hL : 0 < L)
    {p : ℝ × ℝ} (hp : p ∈ modularD0) : imsAlpha Y L p = Real.cos (psiCut Y L p.2) := by
  rw [imsAlpha_apply Y L hp.2.2.2, psiCut_eq_on_modularD0 hY hL hp]

lemma imsBeta_eq_on_modularD0 {Y L : ℝ} (hY : 2 ≤ Y) (hL : 0 < L)
    {p : ℝ × ℝ} (hp : p ∈ modularD0) : imsBeta Y L p = Real.sin (psiCut Y L p.2) := by
  rw [imsBeta_apply Y L hp.2.2.2, psiCut_eq_on_modularD0 hY hL hp]

lemma contDiffOn_ims {Y L : ℝ} (hY : 2 ≤ Y) (hL : 0 < L) :
    ContDiffOn ℝ ∞ (imsAlpha Y L) upperHalfPlaneSet ∧
    ContDiffOn ℝ ∞ (imsBeta Y L) upperHalfPlaneSet := by
  have hpsi_sm : ContDiffOn ℝ ∞ (psiCut Y L) (Ioi (0 : ℝ)) := by
    unfold psiCut
    refine contDiffOn_const.mul (Real.smoothTransition.contDiff.comp_contDiffOn ?_)
    exact ((Real.contDiffOn_log.mono fun y (hy : y ∈ Ioi (0 : ℝ)) =>
      Set.mem_compl_singleton_iff.mpr hy.ne').sub contDiffOn_const).div_const L
  have hloc : ∀ p₀ ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (imsAlpha Y L) p₀ ∧ ContDiffAt ℝ ∞ (imsBeta Y L) p₀ := by
    intro p₀ hp₀
    let z₀ : ℍ := ⟨⟨p₀.1, p₀.2⟩, hp₀⟩
    by_cases hlt : maxIm z₀ < 2
    · obtain ⟨g₀, hg₀⟩ := ModularGroup.exists_smul_mem_fd z₀
      have hfd_lo : 3 / 4 < (g₀ • z₀).im := by
        have hre := abs_le.mp hg₀.2
        have hns : (g₀ • z₀).re ^ 2 + (g₀ • z₀).im ^ 2 = ((g₀ • z₀ : ℍ) : ℂ).normSq := by
          simp [Complex.normSq_apply, sq]
        nlinarith [hg₀.1, hns, hre.1, hre.2, (g₀ • z₀).im_pos]
      have hcont_snd : ContinuousAt (fun p => (mobiusAct g₀ p).2) p₀ :=
        (continuous_snd.comp_continuousOn (mobiusAct_contDiff g₀).continuousOn).continuousAt
          (isOpen_uhp_local.mem_nhds hp₀)
      have heq0 : (mobiusAct g₀ p₀).2 = (g₀ • z₀).im := congrArg Prod.snd (mobiusAct_ofUHP g₀ z₀)
      have hU_nhds : upperHalfPlaneSet ∩ (fun p => (mobiusAct g₀ p).2) ⁻¹' Ioo (3 / 4) 2 ∈ 𝓝 p₀ :=
        Filter.inter_mem (isOpen_uhp_local.mem_nhds hp₀)
          (hcont_snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds
            (by rw [heq0]; exact ⟨hfd_lo, lt_of_le_of_lt (le_maxIm g₀ z₀) hlt⟩)))
      have hpsi0 : ∀ p ∈ upperHalfPlaneSet ∩ (fun p => (mobiusAct g₀ p).2) ⁻¹' Ioo (3 / 4) 2,
          ∀ hp : 0 < p.2, psiCut Y L (maxIm ⟨⟨p.1, p.2⟩, hp⟩) = 0 := fun p ⟨_, hlo, hhi⟩ hp => by
        let zp : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
        have hgp : (g₀ • zp).im = (mobiusAct g₀ p).2 := congrArg Prod.snd (mobiusAct_ofUHP g₀ zp).symm
        have hm2 : maxIm zp < 2 := by rw [← maxIm_smul g₀ zp]; exact maxIm_lt_two_of_im_bounds (hgp ▸ hlo) (hgp ▸ hhi)
        have hpos_m : 0 < maxIm zp := lt_of_lt_of_le zp.im_pos (by simpa using le_maxIm 1 zp)
        unfold psiCut
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.log_le_log hpos_m (by linarith))) hL.le), mul_zero]
      exact ⟨(contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem hU_nhds fun p hp => by
          rw [imsAlpha_apply Y L hp.1, hpsi0 p hp hp.1, Real.cos_zero]),
        (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.eventually_of_mem hU_nhds fun p hp => by
          rw [imsBeta_apply Y L hp.1, hpsi0 p hp hp.1, Real.sin_zero])⟩
    · push Not at hlt
      let g₀ := (ModularGroup.exists_max_im z₀).choose
      have hg₀_gt : 1 < (mobiusAct g₀ p₀).2 := by
        have : (mobiusAct g₀ p₀).2 = maxIm z₀ := congrArg Prod.snd (mobiusAct_ofUHP g₀ z₀); linarith
      have hcont_snd : ContinuousAt (fun p => (mobiusAct g₀ p).2) p₀ :=
        (continuous_snd.comp_continuousOn (mobiusAct_contDiff g₀).continuousOn).continuousAt
          (isOpen_uhp_local.mem_nhds hp₀)
      have hU_nhds : upperHalfPlaneSet ∩ (fun p => (mobiusAct g₀ p).2) ⁻¹' Ioi (1 : ℝ) ∈ 𝓝 p₀ :=
        Filter.inter_mem (isOpen_uhp_local.mem_nhds hp₀)
          (hcont_snd.preimage_mem_nhds (isOpen_Ioi.mem_nhds hg₀_gt))
      have hcomp_sm : ContDiffAt ℝ ∞ (fun p => psiCut Y L (mobiusAct g₀ p).2) p₀ :=
        ContDiffAt.comp (g := psiCut Y L) (f := fun p => (mobiusAct g₀ p).2) p₀
          (hpsi_sm.contDiffAt (isOpen_Ioi.mem_nhds (show (0 : ℝ) < (mobiusAct g₀ p₀).2 by linarith)))
          ((contDiffOn_snd.comp (mobiusAct_contDiff g₀) fun _ _ => mem_univ _).contDiffAt
            (isOpen_uhp_local.mem_nhds hp₀))
      have hmax_eq : ∀ p ∈ upperHalfPlaneSet ∩ (fun p => (mobiusAct g₀ p).2) ⁻¹' Ioi (1 : ℝ),
          ∀ hp : 0 < p.2, maxIm ⟨⟨p.1, p.2⟩, hp⟩ = (mobiusAct g₀ p).2 := fun p ⟨_, hgt1⟩ hp => by
        let zp : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
        have hgp : (g₀ • zp).im = (mobiusAct g₀ p).2 := congrArg Prod.snd (mobiusAct_ofUHP g₀ zp).symm
        rw [← maxIm_smul g₀ zp, maxIm_eq_im_of_one_lt (hgp ▸ hgt1), hgp]
      exact ⟨(Real.contDiff_cos.contDiffAt.comp p₀ hcomp_sm).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU_nhds fun p hp => by
            change imsAlpha Y L p = Real.cos (psiCut Y L (mobiusAct g₀ p).2)
            rw [imsAlpha_apply Y L hp.1, hmax_eq p hp hp.1]),
        (Real.contDiff_sin.contDiffAt.comp p₀ hcomp_sm).congr_of_eventuallyEq
          (Filter.eventually_of_mem hU_nhds fun p hp => by
            change imsBeta Y L p = Real.sin (psiCut Y L (mobiusAct g₀ p).2)
            rw [imsBeta_apply Y L hp.1, hmax_eq p hp hp.1])⟩
  exact ⟨fun p hp => (hloc p hp).1.contDiffWithinAt, fun p hp => (hloc p hp).2.contDiffWithinAt⟩

lemma ims_grad_pointwise_modularD0 {Y L Cη : ℝ} (hY : 2 ≤ Y) (hL : 0 < L)
    (hCη : ∀ t, |deriv Real.smoothTransition t| ≤ Cη)
    {w : ℝ × ℝ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet) {p : ℝ × ℝ} (hp : p ∈ modularD0) :
    hypGradSqC (fun q => ((imsAlpha Y L q : ℝ) : ℂ) * w q) p +
      hypGradSqC (fun q => ((imsBeta Y L q : ℝ) : ℂ) * w q) p ≤
      hypGradSqC w p + ((Real.pi / 2) * Cη / L) ^ 2 * ‖w p‖ ^ 2 := by
  have hp_uhp : p ∈ upperHalfPlaneSet := hp.2.2.2
  have hp2 : 0 < p.2 := hp_uhp
  have hdw := (hw.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds hp_uhp)
  let t0 := (Real.log p.2 - Real.log Y) / L
  let dpsi := (Real.pi / 2) * deriv Real.smoothTransition t0 * (L * p.2)⁻¹
  have hd_psi : HasDerivAt (psiCut Y L) dpsi p.2 := by
    have hd_log : HasDerivAt (fun y => (Real.log y - Real.log Y) / L) (L * p.2)⁻¹ p.2 :=
      (((Real.hasDerivAt_log hp2.ne').sub_const (Real.log Y)).div_const L).congr_deriv
        (by rw [mul_inv, div_eq_mul_inv, mul_comm])
    have hd_st := ((Real.smoothTransition.contDiffAt (x := t0) (n := 1)).differentiableAt (by simp)).hasDerivAt
    exact ((hd_st.comp p.2 hd_log).const_mul (Real.pi / 2)).congr_deriv (by dsimp [dpsi]; ring)
  set θ := psiCut Y L p.2
  have hd_A : HasFDerivAt (imsAlpha Y L) ((-Real.sin θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h0 := ((Real.hasDerivAt_cos θ).comp p.2 hd_psi).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin θ * dpsi)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (-Real.sin θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (psiCut Y L q.2))
        ((-Real.sin θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      rw [← heq]; exact h0
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_modularD0_local.mem_nhds hp)
      fun _ hq => imsAlpha_eq_on_modularD0 hY hL hq)
  have hd_B : HasFDerivAt (imsBeta Y L) ((Real.cos θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h0 := ((Real.hasDerivAt_sin θ).comp p.2 hd_psi).hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos θ * dpsi)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (Real.cos θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
      simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.sin (psiCut Y L q.2))
        ((Real.cos θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      rw [← heq]; exact h0
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_modularD0_local.mem_nhds hp)
      fun _ hq => imsBeta_eq_on_modularD0 hY hL hq)
  have hfd_Aw : fderiv ℝ (fun q => ((imsAlpha Y L q : ℝ) : ℂ) * w q) p =
      w p • (Complex.ofRealCLM.comp ((-Real.sin θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      ((Real.cos θ : ℝ) : ℂ) • fderiv ℝ w p := by
    have hmul := (Complex.ofRealCLM.hasFDerivAt.comp p hd_A).mul hdw.hasFDerivAt
    have hf : (Complex.ofRealCLM ∘ imsAlpha Y L) * w = fun q => ((imsAlpha Y L q : ℝ) : ℂ) * w q := rfl
    rw [hf] at hmul
    rw [hmul.fderiv, Function.comp_apply, Complex.ofRealCLM_apply, imsAlpha_eq_on_modularD0 hY hL hp, add_comm]
  have hfd_Bw : fderiv ℝ (fun q => ((imsBeta Y L q : ℝ) : ℂ) * w q) p =
      w p • (Complex.ofRealCLM.comp ((Real.cos θ * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
      ((Real.sin θ : ℝ) : ℂ) • fderiv ℝ w p := by
    have hmul := (Complex.ofRealCLM.hasFDerivAt.comp p hd_B).mul hdw.hasFDerivAt
    have hf : (Complex.ofRealCLM ∘ imsBeta Y L) * w = fun q => ((imsBeta Y L q : ℝ) : ℂ) * w q := rfl
    rw [hf] at hmul
    rw [hmul.fderiv, Function.comp_apply, Complex.ofRealCLM_apply, imsBeta_eq_on_modularD0 hY hL hp, add_comm]
  have hsum_x : ‖partialX (fun q => ((imsAlpha Y L q : ℝ) : ℂ) * w q) p‖ ^ 2 +
      ‖partialX (fun q => ((imsBeta Y L q : ℝ) : ℂ) * w q) p‖ ^ 2 = ‖partialX w p‖ ^ 2 := by
    unfold partialX; rw [hfd_Aw, hfd_Bw]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_zero, map_zero, zero_add, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
  have hsum_y : ‖partialY (fun q => ((imsAlpha Y L q : ℝ) : ℂ) * w q) p‖ ^ 2 +
      ‖partialY (fun q => ((imsBeta Y L q : ℝ) : ℂ) * w q) p‖ ^ 2 =
      dpsi ^ 2 * ‖w p‖ ^ 2 + ‖partialY w p‖ ^ 2 := by
    unfold partialY; rw [hfd_Aw, hfd_Bw]
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [hns, add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, Complex.ofRealCLM_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination (dpsi ^ 2 * ((w p).re ^ 2 + (w p).im ^ 2) +
      ((fderiv ℝ w p (0, 1)).re ^ 2 + (fderiv ℝ w p (0, 1)).im ^ 2)) * (Real.cos_sq_add_sin_sq θ)
  have hdpsi_bd : p.2 ^ 2 * dpsi ^ 2 ≤ ((Real.pi / 2) * Cη / L) ^ 2 := by
    have hprod : p.2 * dpsi = (Real.pi / 2) * deriv Real.smoothTransition t0 / L := by
      dsimp [dpsi]; field_simp [hL.ne', hp2.ne']
    rw [← mul_pow, hprod, ← sq_abs, abs_div, abs_mul, abs_of_pos hL,
      abs_of_pos (div_pos Real.pi_pos two_pos)]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCη t0) (by positivity)) hL.le) 2
  unfold hypGradSqC; nlinarith [hsum_x, hsum_y, hdpsi_bd, sq_nonneg ‖w p‖]

lemma ims_alpha_grad_bd {Y L Cη : ℝ} (hY : 2 ≤ Y) (hL : 0 < L)
    (hCη : ∀ t, |deriv Real.smoothTransition t| ≤ Cη) (c : ℂ)
    {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) p ≤ (‖c‖ * ((Real.pi / 2) * Cη / L)) ^ 2 := by
  let z : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hαc_sm : ContDiffOn ℝ ∞ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) upperHalfPlaneSet :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_ims hY hL).1).mul contDiffOn_const
  have hconf : hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) p =
      hypGradSqC (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP (g • z)) := by
    rw [show ofUHP (g • z) = mobiusAct g p from (mobiusAct_ofUHP g z).symm,
      hypGradSqC_comp_mobius g hαc_sm hp]
    have hfeq : fderiv ℝ (fun r => ((imsAlpha Y L (mobiusAct g r) : ℝ) : ℂ) * c) p =
        fderiv ℝ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) p :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_uhp_local.mem_nhds hp)
        fun r hr => by dsimp only; rw [imsAlpha_mobius Y L g hr])
    unfold hypGradSqC partialX partialY; rw [hfeq]
  rw [hconf]; set w0 := g • z
  by_cases hw1 : 1 < w0.im
  · let t0 := (Real.log w0.im - Real.log Y) / L
    let dpsi := (Real.pi / 2) * deriv Real.smoothTransition t0 * (L * w0.im)⁻¹
    have hd_psi : HasDerivAt (psiCut Y L) dpsi w0.im := by
      have hd_log : HasDerivAt (fun y => (Real.log y - Real.log Y) / L) (L * w0.im)⁻¹ w0.im :=
        (((Real.hasDerivAt_log w0.im_pos.ne').sub_const (Real.log Y)).div_const L).congr_deriv
          (by rw [mul_inv, div_eq_mul_inv, mul_comm])
      have hd_st := ((Real.smoothTransition.contDiffAt (x := t0) (n := 1)).differentiableAt (by simp)).hasDerivAt
      exact ((hd_st.comp w0.im hd_log).const_mul (Real.pi / 2)).congr_deriv (by dsimp [dpsi]; ring)
    have hd_A : HasFDerivAt (imsAlpha Y L)
        ((-Real.sin (psiCut Y L w0.im) * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ofUHP w0) := by
      have h0 := ((Real.hasDerivAt_cos (psiCut Y L w0.im)).comp w0.im hd_psi).hasFDerivAt.comp (ofUHP w0)
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin (psiCut Y L w0.im) * dpsi)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          (-Real.sin (psiCut Y L w0.im) * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
        simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (psiCut Y L q.2))
          ((-Real.sin (psiCut Y L w0.im) * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ofUHP w0) := by
        rw [← heq]; exact h0
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_snd).mem_nhds
          (show (1 : ℝ) < (ofUHP w0).2 from hw1)) fun q hq => by
          have hq1 : (1 : ℝ) < q.2 := hq
          have hq_pos : 0 < q.2 := by linarith
          rw [imsAlpha_apply Y L hq_pos, maxIm_eq_im_of_one_lt (z := ⟨⟨q.1, q.2⟩, hq_pos⟩) hq1]; rfl)
    have hfd_eq : fderiv ℝ (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) (ofUHP w0) =
        c • (Complex.ofRealCLM.comp ((-Real.sin (psiCut Y L w0.im) * dpsi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      have hmul := (Complex.ofRealCLM.hasFDerivAt.comp (ofUHP w0) hd_A).mul (hasFDerivAt_const c (ofUHP w0))
      have hf : (Complex.ofRealCLM ∘ imsAlpha Y L) * (fun _ => c) = fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c := rfl
      rw [hf] at hmul
      rw [hmul.fderiv]
      ext <;> simp
    unfold hypGradSqC partialX partialY; rw [hfd_eq]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_zero, mul_one, norm_zero, zero_pow two_ne_zero, zero_add,
      Complex.ofRealCLM_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      abs_neg, sq_abs]
    have hdpsi_bd : w0.im ^ 2 * dpsi ^ 2 ≤ ((Real.pi / 2) * Cη / L) ^ 2 := by
      have hprod : w0.im * dpsi = (Real.pi / 2) * deriv Real.smoothTransition t0 / L := by
        dsimp [dpsi]; field_simp [hL.ne', w0.im_pos.ne']
      rw [← mul_pow, hprod, ← sq_abs, abs_div, abs_mul, abs_of_pos hL,
        abs_of_pos (div_pos Real.pi_pos two_pos)]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCη t0) (by positivity)) hL.le) 2
    dsimp [ofUHP]
    calc
      _ = ‖c‖ ^ 2 * (Real.sin (psiCut Y L w0.im) ^ 2 * (w0.im ^ 2 * dpsi ^ 2)) := by ring
      _ ≤ ‖c‖ ^ 2 * (w0.im ^ 2 * dpsi ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one _)) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdpsi_bd (sq_nonneg _)
  · push Not at hw1
    have hfd_lo : 3 / 4 < w0.im := by
      have hre := abs_le.mp hg.2
      have hns : w0.re ^ 2 + w0.im ^ 2 = (w0 : ℂ).normSq := by simp [Complex.normSq_apply, sq]
      nlinarith [hg.1, hns, hre.1, hre.2, w0.im_pos]
    have hfeq : (fun r => ((imsAlpha Y L r : ℝ) : ℂ) * c) =ᶠ[𝓝 (ofUHP w0)] fun _ => c := by
      filter_upwards [((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds
          ⟨show (3 / 4 : ℝ) < (ofUHP w0).2 from hfd_lo, show (ofUHP w0).2 < 2 by dsimp [ofUHP]; linarith⟩]
        with q ⟨hlo, hhi⟩
      have hlo' : (3 / 4 : ℝ) < q.2 := hlo
      have hhi' : q.2 < 2 := hhi
      have hq_pos : 0 < q.2 := by linarith
      let zq : ℍ := ⟨⟨q.1, q.2⟩, hq_pos⟩
      have hm2 := maxIm_lt_two_of_im_bounds (z := zq) hlo' hhi'
      have hpos_m : 0 < maxIm zq := lt_of_lt_of_le zq.im_pos (by simpa using le_maxIm 1 zq)
      rw [imsAlpha_apply Y L hq_pos]
      unfold psiCut
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.log_le_log hpos_m (by linarith))) hL.le), mul_zero,
        Real.cos_zero, Complex.ofReal_one, one_mul]
    unfold hypGradSqC partialX partialY
    rw [(Filter.EventuallyEq.fderiv_eq hfeq).trans (hasFDerivAt_const c (ofUHP w0)).fderiv]; simp; positivity

lemma hardy_modularD0_beta {Y L R : ℝ} (hY : 2 ≤ Y) (hL : 0 < L) (hYR : Y ≤ R)
    {w : ℝ × ℝ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hvan : ∀ p : ℝ × ℝ, R ≤ p.2 → w p = 0) :
    (1 / 4 : ℝ) * hypIntegralD0 (fun p => ‖((imsBeta Y L p : ℝ) : ℂ) * w p‖ ^ 2) ≤
      hypIntegralD0 (hypGradSqC (fun p => ((imsBeta Y L p : ℝ) : ℂ) * w p)) := by
  let g : ℝ × ℝ → ℂ := fun p => ((imsBeta Y L p : ℝ) : ℂ) * w p
  have hg_sm : ContDiffOn ℝ ∞ g upperHalfPlaneSet :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_ims hY hL).2).mul hw
  have hfd_cont := hg_sm.continuousOn_fderiv_of_isOpen isOpen_uhp_local (by simp)
  have hsub_rect : Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R ⊆ modularD0 := fun p ⟨hx, hy⟩ =>
    ⟨hx.1, hx.2, by nlinarith [hy.1, sq_nonneg p.1], by linarith [hy.1]⟩
  have hvan_off : ∀ p ∈ modularD0, p ∉ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R →
      g p = 0 ∧ hypGradSqC g p = 0 := fun p hp hnot => by
    have hy_or : p.2 ≤ Y ∨ R ≤ p.2 := by by_contra h; push Not at h; exact hnot ⟨⟨hp.1, hp.2.1⟩, h.1, h.2⟩
    rcases hy_or with hyY | hyR
    · have h0_on : ∀ q ∈ modularD0, q.2 ≤ Y → g q = 0 := fun q hq hqY => by
        dsimp [g]; rw [imsBeta_eq_on_modularD0 hY hL hq]; unfold psiCut
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (Real.log_le_log hq.2.2.2 hqY)) hL.le), mul_zero,
          Real.sin_zero, Complex.ofReal_zero, zero_mul]
      refine ⟨h0_on p hp hyY, ?_⟩
      have hseq : Tendsto (fun n : ℕ => (p.1, min p.2 Y - 1 / ((n : ℝ) + 4))) atTop (𝓝 p) := by
        rw [min_eq_left hyY]
        have h1 : Tendsto (fun n : ℕ => p.2 - 1 / ((n : ℝ) + 4)) atTop (𝓝 p.2) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
          have h0' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
            h0.congr fun n => by dsimp only [Function.comp_def]; push_cast; ring_nf
          simpa only [sub_zero] using (tendsto_const_nhds (x := p.2)).sub h0'
        have hp_eq : p = (p.1, p.2) := rfl
        rw [hp_eq, nhds_prod_eq]; exact tendsto_const_nhds.prodMk h1
      have h0_seq : ∀ᶠ n : ℕ in atTop, fderiv ℝ g (p.1, min p.2 Y - 1 / ((n : ℝ) + 4)) = 0 := by
        have hopen_sub : IsOpen (modularD0 ∩ {q : ℝ × ℝ | q.2 < Y}) :=
          isOpen_modularD0_local.inter (isOpen_lt continuous_snd continuous_const)
        have hlt_nhds : ∀ᶠ n : ℕ in atTop, (p.1, min p.2 Y - 1 / ((n : ℝ) + 4)) ∈ modularD0 :=
          hseq.eventually (isOpen_modularD0_local.mem_nhds hp)
        filter_upwards [hlt_nhds] with n hqn
        have hq_lt : (p.1, min p.2 Y - 1 / ((n : ℝ) + 4)).2 < Y := by
          dsimp only; linarith [min_le_right p.2 Y, show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
        have hU : modularD0 ∩ {q : ℝ × ℝ | q.2 < Y} ∈ 𝓝 (p.1, min p.2 Y - 1 / ((n : ℝ) + 4)) :=
          hopen_sub.mem_nhds ⟨hqn, hq_lt⟩
        exact (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hU fun q ⟨hq, hqY⟩ =>
          h0_on q hq hqY.le)).trans (hasFDerivAt_const (0 : ℂ) _).fderiv
      have hfd0 : fderiv ℝ g p = 0 :=
        tendsto_nhds_unique ((hfd_cont.continuousAt (isOpen_uhp_local.mem_nhds hp.2.2.2)).tendsto.comp hseq)
          (tendsto_const_nhds.congr' (h0_seq.mono fun _ h => h.symm))
      unfold hypGradSqC partialX partialY; rw [hfd0]; simp
    · refine ⟨by dsimp [g]; rw [hvan p hyR, mul_zero], ?_⟩
      have hseq : Tendsto (fun n : ℕ => (p.1, p.2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 p) := by
        have h1 : Tendsto (fun n : ℕ => p.2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 p.2) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := p.2)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hp_eq : p = (p.1, p.2) := rfl
        rw [hp_eq, nhds_prod_eq]; exact tendsto_const_nhds.prodMk h1
      have h0_seq : ∀ n : ℕ, fderiv ℝ g (p.1, p.2 + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
        have hq_gt : R < (p.1, p.2 + 1 / ((n : ℝ) + 1)).2 := by
          dsimp only; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        exact (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hq_gt)
          fun q hq => by dsimp [g]; rw [hvan q hq.le, mul_zero])).trans (hasFDerivAt_const (0 : ℂ) _).fderiv
      have hfd0 : fderiv ℝ g p = 0 :=
        tendsto_nhds_unique ((hfd_cont.continuousAt (isOpen_uhp_local.mem_nhds hp.2.2.2)).tendsto.comp hseq)
          (tendsto_const_nhds.congr fun n => (h0_seq n).symm)
      unfold hypGradSqC partialX partialY; rw [hfd0]; simp
  have hrect_eq : ∀ (H : ℝ × ℝ → ℝ), (∀ p ∈ modularD0, p ∉ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R → H p = 0) →
      hypIntegralD0 H = ∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R, H p / p.2 ^ 2 := fun H hH => by
    unfold hypIntegralD0
    rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      ← integral_indicator isOpen_modularD0_local.measurableSet]
    congr 1; ext p
    by_cases h1 : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R
    · rw [Set.indicator_of_mem (hsub_rect h1), Set.indicator_of_mem h1]
    · by_cases h2 : p ∈ modularD0
      · rw [Set.indicator_of_mem h2, Set.indicator_of_notMem h1, hH p h2 h1, zero_div]
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1]
  have hcont_L : ContinuousOn (fun p : ℝ × ℝ => ‖g p‖ ^ 2 / p.2 ^ 2) (Icc (-1 / 2) (1 / 2) ×ˢ Icc Y R) :=
    ((hg_sm.continuousOn.mono fun _ hp => show (0 : ℝ) < _ by linarith [hp.2.1]).norm.pow 2).div
      (continuousOn_snd.pow 2) fun _ hp => pow_ne_zero 2 (by linarith [hp.2.1])
  have hfd_box := hfd_cont.mono (fun _ hp => show (0 : ℝ) < _ by linarith [hp.2.1] :
    Icc (-1 / 2) (1 / 2) ×ˢ Icc Y R ⊆ upperHalfPlaneSet)
  have hcont_R : ContinuousOn (fun p : ℝ × ℝ => ‖partialX g p‖ ^ 2 + ‖partialY g p‖ ^ 2)
      (Icc (-1 / 2) (1 / 2) ×ˢ Icc Y R) :=
    ((hfd_box.clm_apply continuousOn_const).norm.pow 2).add ((hfd_box.clm_apply continuousOn_const).norm.pow 2)
  have hint_Lp : Integrable (fun p : ℝ × ℝ => ‖g p‖ ^ 2 / p.2 ^ 2)
      ((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioo Y R))) := by
    rw [Measure.prod_restrict]
    exact (hcont_L.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint_Rp : Integrable (fun p : ℝ × ℝ => ‖partialX g p‖ ^ 2 + ‖partialY g p‖ ^ 2)
      ((volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioo Y R))) := by
    rw [Measure.prod_restrict]
    exact (hcont_R.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hR_eq : (∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R, hypGradSqC g p / p.2 ^ 2) =
      ∫ p in Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R, (‖partialX g p‖ ^ 2 + ‖partialY g p‖ ^ 2) :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => by
      unfold hypGradSqC; field_simp [(show (0 : ℝ) < p.2 by linarith [hp.2.1]).ne']
  rw [hrect_eq _ fun p hp hnot => by change ‖g p‖ ^ 2 = 0; rw [(hvan_off p hp hnot).1, norm_zero, zero_pow two_ne_zero],
    hrect_eq _ fun p hp hnot => (hvan_off p hp hnot).2, hR_eq,
    show (volume : Measure (ℝ × ℝ)).restrict (Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo Y R) =
      (volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Ioo Y R)) from (Measure.prod_restrict _ _).symm,
    integral_prod _ hint_Lp, integral_prod _ hint_Rp, ← integral_const_mul]
  refine setIntegral_mono_on (hint_Lp.integral_prod_left.const_mul _) hint_Rp.integral_prod_left measurableSet_Ioo fun x hx => ?_
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hYR,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hYR]
  have hY_pos : 0 < Y := by linarith
  have hdg_y : ∀ y ∈ Icc Y R, HasDerivAt (fun t => g (x, t)) (partialY g (x, y)) y := fun y hy =>
    ((hg_sm.differentiableOn (by simp)).differentiableAt
      (isOpen_uhp_local.mem_nhds (show (0 : ℝ) < y by linarith [hy.1]))).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hgY0 : g (x, Y) = 0 := by
    have hmem : (x, Y) ∈ modularD0 := ⟨hx.1, hx.2, by nlinarith [sq_nonneg x], hY_pos⟩
    dsimp [g]; rw [imsBeta_eq_on_modularD0 hY hL hmem]; unfold psiCut
    rw [sub_self, zero_div, Real.smoothTransition.zero, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_mul]
  have hcont_re : ContinuousOn (fun y => (partialY g (x, y)).re) (Icc Y R) :=
    Complex.continuous_re.comp_continuousOn ((hfd_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => show (0 : ℝ) < y by linarith [hy.1]).clm_apply continuousOn_const)
  have hcont_im : ContinuousOn (fun y => (partialY g (x, y)).im) (Icc Y R) :=
    Complex.continuous_im.comp_continuousOn ((hfd_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun y hy => show (0 : ℝ) < y by linarith [hy.1]).clm_apply continuousOn_const)
  have hRe := hardy_oneD_Icc hY_pos hYR
    (fun y hy => Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdg_y y hy)) (by simp [hgY0]) hcont_re
  have hIm := hardy_oneD_Icc hY_pos hYR
    (fun y hy => Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hdg_y y hy)) (by simp [hgY0]) hcont_im
  have hint_re : IntervalIntegrable (fun y => (g (x, y)).re ^ 2 / y ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr
      ((((Complex.continuous_re.comp_continuousOn (hg_sm.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy => show (0 : ℝ) < y by linarith [hy.1])).pow 2).div
        (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (show (0 : ℝ) < y by linarith [hy.1]).ne').integrableOn_compact isCompact_Icc)
  have hint_im : IntervalIntegrable (fun y => (g (x, y)).im ^ 2 / y ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr
      ((((Complex.continuous_im.comp_continuousOn (hg_sm.continuousOn.comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy => show (0 : ℝ) < y by linarith [hy.1])).pow 2).div
        (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (show (0 : ℝ) < y by linarith [hy.1]).ne').integrableOn_compact isCompact_Icc)
  have hint_dyr : IntervalIntegrable (fun y => (partialY g (x, y)).re ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr ((hcont_re.pow 2).integrableOn_compact isCompact_Icc)
  have hint_dyi : IntervalIntegrable (fun y => (partialY g (x, y)).im ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr ((hcont_im.pow 2).integrableOn_compact isCompact_Icc)
  have hint_dx : IntervalIntegrable (fun y => ‖partialX g (x, y)‖ ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr
      ((((hfd_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => show (0 : ℝ) < y by linarith [hy.1]).clm_apply continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc)
  have hsum_L : (∫ y in Y..R, ‖g (x, y)‖ ^ 2 / y ^ 2) =
      (∫ y in Y..R, (g (x, y)).re ^ 2 / y ^ 2) + (∫ y in Y..R, (g (x, y)).im ^ 2 / y ^ 2) := by
    rw [← intervalIntegral.integral_add hint_re hint_im]
    exact intervalIntegral.integral_congr fun y _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsum_dy : (∫ y in Y..R, ‖partialY g (x, y)‖ ^ 2) =
      (∫ y in Y..R, (partialY g (x, y)).re ^ 2) + (∫ y in Y..R, (partialY g (x, y)).im ^ 2) := by
    rw [← intervalIntegral.integral_add hint_dyr hint_dyi]
    exact intervalIntegral.integral_congr fun y _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdy_int : IntervalIntegrable (fun y => ‖partialY g (x, y)‖ ^ 2) volume Y R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hYR).mpr
      ((((hfd_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy => show (0 : ℝ) < y by linarith [hy.1]).clm_apply continuousOn_const).norm.pow 2).integrableOn_compact isCompact_Icc)
  have hle_R : (∫ y in Y..R, ‖partialY g (x, y)‖ ^ 2) ≤
      ∫ y in Y..R, (‖partialX g (x, y)‖ ^ 2 + ‖partialY g (x, y)‖ ^ 2) :=
    intervalIntegral.integral_mono_on hYR hdy_int (hint_dx.add hdy_int) fun _ _ => le_add_of_nonneg_left (sq_nonneg _)
  dsimp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm ⊢
  linarith

end

end Kontorovich.ApollonianLocalGlobal
