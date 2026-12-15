module

public import Kontorovich.ApollonianLocalGlobal.RellichPositive
import Kontorovich.ApollonianLocalGlobal.RellichReal
import Kontorovich.ApollonianLocalGlobal.RellichTail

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

private lemma exists_smooth_approx_min {N : ℕ} [NeZero N] {lam : ℝ}
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ x : SobH N, (⟪x, gramM N x⟫_ℂ).re = 1 ∧ ‖x‖ ^ 2 < 1 + lam + ε)
    (n : ℕ) :
    ∃ (v : ℝ × ℝ → ℂ) (hv : IsTestFn N v),
      ‖(embedTest N v hv) 0‖ ^ 2 = 1 ∧ ‖embedTest N v hv‖ ^ 2 < 1 + lam + 1 / ((n : ℝ) + 1) := by
  obtain ⟨x, hx1, hx_norm⟩ := hmin (1 / (2 * ((n : ℝ) + 1))) (by positivity)
  have hx_n1 : ‖x.1 0‖ = 1 := by
    have : ‖x.1 0‖ ^ 2 = 1 := by rwa [← gramM_re_eq_norm_sq]
    nlinarith [norm_nonneg (x.1 0)]
  have hx_lt : ‖x.1‖ ^ 2 < 1 + lam + 1 / ((n : ℝ) + 1) := by
    have hx_eq : ‖x.1‖ = ‖x‖ := rfl
    have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith
    rw [hx_eq]; linarith
  let f_rat : AmbH N → ℝ := fun y => ‖y‖ ^ 2 / ‖y 0‖ ^ 2
  have hf_cont : ContinuousAt f_rat x.1 :=
    (continuous_norm.pow 2).continuousAt.div (((PiLp.continuous_apply 2 _ 0).norm.pow 2).continuousAt)
      (by rw [hx_n1]; norm_num)
  have h1_mem : {y : AmbH N | 0 < ‖y 0‖} ∈ 𝓝 x.1 :=
    (show ContinuousAt (fun y : AmbH N => ‖y 0‖) x.1 from
      (PiLp.continuous_apply 2 _ 0).norm.continuousAt).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ‖x.1 0‖ by linarith))
  have h2_mem : {y : AmbH N | f_rat y < 1 + lam + 1 / ((n : ℝ) + 1)} ∈ 𝓝 x.1 :=
    hf_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds (show f_rat x.1 < 1 + lam + 1 / ((n : ℝ) + 1) by
      dsimp [f_rat]; rw [hx_n1, one_pow, div_one]; exact hx_lt))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1_mem h2_mem)
  obtain ⟨_, ⟨v0, hv0, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp x.2 δ hδ_pos
  have hy_mem : 0 < ‖(embedTest N v0 hv0) 0‖ ∧ f_rat (embedTest N v0 hv0) < 1 + lam + 1 / ((n : ℝ) + 1) :=
    hδ_sub (Metric.mem_ball.mpr (by rwa [dist_comm]))
  let c : ℝ := ‖(embedTest N v0 hv0) 0‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hy_mem.1
  refine ⟨fun p => (c : ℂ) * v0 p, isTestFn_smul (c : ℂ) hv0, ?_, ?_⟩
  · rw [embedTest_smul_eq (c : ℂ) hv0]; change ‖(c : ℂ) • (embedTest N v0 hv0) 0‖ ^ 2 = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hy_mem.1.ne')]
  · rw [embedTest_smul_eq (c : ℂ) hv0, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      mul_pow, inv_pow, inv_mul_eq_div]; exact hy_mem.2

private lemma rellich_gradient_sub {N : ℕ} [NeZero N]
    (v : ℕ → ℝ × ℝ → ℂ) (hv : ∀ n, IsTestFn N (v n))
    (hy_bd : ∀ n, ‖embedTest N (v n) (hv n)‖ ≤ 2) (k l : ℕ) :
    let wdiff : ℝ × ℝ → ℂ := fun p => v k p - v l p
    let hwdiff : IsTestFn N wdiff := isTestFn_sub (hv k) (hv l)
    ‖(embedTest N wdiff hwdiff) 1‖ ^ 2 + ‖(embedTest N wdiff hwdiff) 2‖ ^ 2 ≤ 16 := by
  intro wdiff hwdiff
  have h1 : ‖(embedTest N wdiff hwdiff) 1‖ ≤ ‖(embedTest N (v k) (hv k)) 1‖ + ‖(embedTest N (v l) (hv l)) 1‖ := by
    have heq1 : (embedTest N wdiff hwdiff) 1 = (embedTest N (v k) (hv k)) 1 - (embedTest N (v l) (hv l)) 1 := by
      apply Lp.ext_iff.mpr
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hwdiff).2.1,
        Lp.coeFn_sub ((embedTest N (v k) (hv k)) 1) ((embedTest N (v l) (hv l)) 1),
        MemLp.coeFn_toLp (isTestFn_memLp (hv k)).2.1, MemLp.coeFn_toLp (isTestFn_memLp (hv l)).2.1] with z h1 h2 h3 h4'
      change ((isTestFn_memLp hwdiff).2.1.toLp _) z = _
      rw [h1, h2]; change _ = ((isTestFn_memLp (hv k)).2.1.toLp _) z - ((isTestFn_memLp (hv l)).2.1.toLp _) z
      rw [h3, h4']
      have hd1 := ((hv k).1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      have hd2 := ((hv l).1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      unfold partialX; rw [show wdiff = v k - v l from rfl, fderiv_sub hd1 hd2]; simp [mul_sub]
    rw [heq1]; exact norm_sub_le _ _
  have h2 : ‖(embedTest N wdiff hwdiff) 2‖ ≤ ‖(embedTest N (v k) (hv k)) 2‖ + ‖(embedTest N (v l) (hv l)) 2‖ := by
    have heq2 : (embedTest N wdiff hwdiff) 2 = (embedTest N (v k) (hv k)) 2 - (embedTest N (v l) (hv l)) 2 := by
      apply Lp.ext_iff.mpr
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp hwdiff).2.2,
        Lp.coeFn_sub ((embedTest N (v k) (hv k)) 2) ((embedTest N (v l) (hv l)) 2),
        MemLp.coeFn_toLp (isTestFn_memLp (hv k)).2.2, MemLp.coeFn_toLp (isTestFn_memLp (hv l)).2.2] with z h1 h2 h3 h4'
      change ((isTestFn_memLp hwdiff).2.2.toLp _) z = _
      rw [h1, h2]; change _ = ((isTestFn_memLp (hv k)).2.2.toLp _) z - ((isTestFn_memLp (hv l)).2.2.toLp _) z
      rw [h3, h4']
      have hd1 := ((hv k).1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      have hd2 := ((hv l).1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
      unfold partialY; rw [show wdiff = v k - v l from rfl, fderiv_sub hd1 hd2]; simp [mul_sub]
    rw [heq2]; exact norm_sub_le _ _
  have hgrad (n : ℕ) : ‖(embedTest N (v n) (hv n)) 1‖ ^ 2 +
      ‖(embedTest N (v n) (hv n)) 2‖ ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hy_bd n) 2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h
    linarith only [h, sq_nonneg ‖(embedTest N (v n) (hv n)) 0‖]
  linarith only [hgrad k, hgrad l, pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
    sq_nonneg (‖(embedTest N (v k) (hv k)) 1‖ - ‖(embedTest N (v l) (hv l)) 1‖),
    sq_nonneg (‖(embedTest N (v k) (hv k)) 2‖ - ‖(embedTest N (v l) (hv l)) 2‖)]

private lemma rellich_integral_split {N : ℕ} [NeZero N] (H : ℕ)
    {wdiff : ℝ × ℝ → ℂ} (hwdiff : IsTestFn N wdiff) :
    congruenceIntegral N (fun p => ‖wdiff p‖ ^ 2) =
        (∑ q : (sl2CongruenceReduction N).range,
          ∫ p in modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 +
        (∑ q : (sl2CongruenceReduction N).range,
          ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 := by
  unfold congruenceIntegral; rw [← add_div, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨Mw, -, hMw⟩ := isTestFn_bounded_and_grad hwdiff
  have hint_q := integrableOn_modularD0_of_bdd
    (((hwdiff.1.continuousOn.comp (mobiusAct_contDiff (congruenceLift N q)).continuousOn
      fun _ hp => mobiusAct_mem_uhp _ hp).norm.pow 2).mono fun _ hp => hp.2.2.2) (B := Mw ^ 2) fun p hp => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := (hMw ((congruenceLift N q) • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hunion : modularD0 = (modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}) ∪ (modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}) := by
    ext p; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
    · intro hp; rcases le_or_gt p.2 (H : ℝ) with h | h <;> [exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, h⟩]
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}) (modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}) :=
    Set.disjoint_left.mpr fun p h1 h2 => not_lt_of_ge (show p.2 ≤ (H : ℝ) from h1.2) h2.2
  unfold hypIntegralD0
  conv_lhs => rw [hunion]
  exact setIntegral_union hdisj
    (isOpen_modularD0_local.measurableSet.inter (measurableSet_lt measurable_const continuous_snd.measurable))
    (hint_q.mono_set Set.inter_subset_left) (hint_q.mono_set Set.inter_subset_left)

private lemma rellich_tail_sub {N : ℕ} [NeZero N] (H : ℕ)
    (v : ℕ → ℝ × ℝ → ℂ) (hv : ∀ n, IsTestFn N (v n)) (k l : ℕ) :
    let wdiff : ℝ × ℝ → ℂ := fun p => v k p - v l p
    (∑ q : (sl2CongruenceReduction N).range,
        ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) ≤
        2 * (∑ q : (sl2CongruenceReduction N).range,
          ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}, ‖v k (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) +
        2 * (∑ q : (sl2CongruenceReduction N).range,
          ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}, ‖v l (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) := by
  intro wdiff
  have hwdiff := isTestFn_sub (hv k) (hv l)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have hint_v : ∀ n, IntegrableOn (fun p => ‖v n (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2)
      (modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}) := fun n => by
    obtain ⟨Mn, -, hMn⟩ := isTestFn_bounded_and_grad (hv n)
    exact (integrableOn_modularD0_of_bdd
      (((hv n).1.continuousOn.comp (mobiusAct_contDiff (congruenceLift N q)).continuousOn
        fun _ hp => mobiusAct_mem_uhp _ hp).norm.pow 2 |>.mono fun _ hp => hp.2.2.2) (B := Mn ^ 2) fun p hp => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := (hMn ((congruenceLift N q) • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2).mono_set Set.inter_subset_left
  have hint_w : IntegrableOn (fun p => ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2)
      (modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}) := by
    obtain ⟨Mw, -, hMw⟩ := isTestFn_bounded_and_grad hwdiff
    exact (integrableOn_modularD0_of_bdd
      ((hwdiff.1.continuousOn.comp (mobiusAct_contDiff (congruenceLift N q)).continuousOn
        fun _ hp => mobiusAct_mem_uhp _ hp).norm.pow 2 |>.mono fun _ hp => hp.2.2.2) (B := Mw ^ 2) fun p hp => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := (hMw ((congruenceLift N q) • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2).mono_set Set.inter_subset_left
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint_v k).const_mul 2) ((hint_v l).const_mul 2)]
  refine setIntegral_mono_on hint_w (((hint_v k).const_mul 2).add ((hint_v l).const_mul 2))
    (isOpen_modularD0_local.measurableSet.inter (measurableSet_lt measurable_const continuous_snd.measurable)) fun p _ => by
      have htri := norm_sub_le (v k (mobiusAct (congruenceLift N q) p)) (v l (mobiusAct (congruenceLift N q) p))
      have hsq : ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 ≤
          2 * ‖v k (mobiusAct (congruenceLift N q) p)‖ ^ 2 + 2 * ‖v l (mobiusAct (congruenceLift N q) p)‖ ^ 2 := by
        dsimp [wdiff]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖v k (mobiusAct (congruenceLift N q) p)‖ - ‖v l (mobiusAct (congruenceLift N q) p)‖)]
      simpa [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hsq (sq_nonneg p.2)

private lemma rellich_cell_integrable {N : ℕ} [NeZero N] (H M : ℕ)
    (hH2R : (2 : ℝ) ≤ H) (hM_pos : 0 < M) (gq : SL(2, ℤ)) (i j : Fin M)
    (v : ℕ → ℝ × ℝ → ℂ) (hv : ∀ n, IsTestFn N (v n)) :
    ∀ n, IntegrableOn (fun p => v n (mobiusAct gq p))
        (Ioc (-1 / 2 + (i : ℝ) * (((1 / 2 : ℝ) - (-1 / 2)) / (M : ℝ)))
          (-1 / 2 + ((i : ℝ) + 1) * (((1 / 2 : ℝ) - (-1 / 2)) / (M : ℝ))) ×ˢ
          Ioc (3 / 4 + (j : ℝ) * (((H : ℝ) - 3 / 4) / (M : ℝ)))
          (3 / 4 + ((j : ℝ) + 1) * (((H : ℝ) - 3 / 4) / (M : ℝ)))) := by
  have hQ_sub' : Ioc (-1 / 2 + (i : ℝ) * (((1 / 2 : ℝ) - (-1 / 2)) / (M : ℝ)))
      (-1 / 2 + ((i : ℝ) + 1) * (((1 / 2 : ℝ) - (-1 / 2)) / (M : ℝ))) ×ˢ
      Ioc (3 / 4 + (j : ℝ) * (((H : ℝ) - 3 / 4) / (M : ℝ)))
      (3 / 4 + ((j : ℝ) + 1) * (((H : ℝ) - 3 / 4) / (M : ℝ))) ⊆
      Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (3 / 4 : ℝ) (H : ℝ) := by
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    refine prod_mono (fun x hx' => ?_) (fun y hy' => ?_)
    · have hiM : ((i : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), hx'.1, show (0 : ℝ) < ((1 / 2 : ℝ) - (-1 / 2)) / (M : ℝ) by positivity],
        by nlinarith [mul_div_cancel₀ ((1 / 2 : ℝ) - (-1 / 2)) hMposR.ne', hx'.2]⟩
    · have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ), hy'.1, show (0 : ℝ) < ((H : ℝ) - 3 / 4) / (M : ℝ) by exact div_pos (by linarith) hMposR],
        by nlinarith [mul_div_cancel₀ ((H : ℝ) - 3 / 4) hMposR.ne', hy'.2]⟩
  intro n
  exact
    (((hv n).1.continuousOn.comp (mobiusAct_contDiff gq).continuousOn fun _ hp => mobiusAct_mem_uhp gq hp).mono
      (fun p hp => by change 0 < p.2; linarith [hp.2.1]) |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub'

private lemma rellich_thick_tile {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (H M : ℕ) (hH2R : (2 : ℝ) ≤ H) (hM_pos : 0 < M)
    {wdiff : ℝ × ℝ → ℂ} (hwdiff : IsTestFn N wdiff)
    (hgrad_diff_bd : ‖(embedTest N wdiff hwdiff) 1‖ ^ 2 + ‖(embedTest N wdiff hwdiff) 2‖ ^ 2 ≤ 16)
    (δ_avg : ℝ) (q : (sl2CongruenceReduction N).range)
    (havg_sum : (∑ i : Fin M, ∑ j : Fin M, ‖cellAvg (-1 / 2) (1 / 2) (3 / 4) (H : ℝ) M (fun r => wdiff (mobiusAct (congruenceLift N q) r)) i j‖ ^ 2) ≤
        (M : ℝ) ^ 2 * δ_avg ^ 2) :
    let hx := (1 : ℝ) / (M : ℝ)
    let hy := ((H : ℝ) - 3 / 4) / (M : ℝ)
    (∫ p in modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) ≤
          (16 / 9 : ℝ) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16)) +
            2 * (hx * hy) * ((M : ℝ) ^ 2 * δ_avg ^ 2)) := by
  intro hx hy
  let gq := congruenceLift N q
  have hsub : modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)} ⊆ Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) (H : ℝ) :=
    fun p ⟨hp, hpH⟩ => ⟨⟨hp.1, hp.2.1.le⟩, by
      have hx : p.1 ^ 2 < 1 / 4 := by nlinarith [hp.1, hp.2.1]
      nlinarith [hp.2.2.1, hp.2.2.2], hpH⟩
  have hwq_sm : ContDiffOn ℝ ∞ (fun r => wdiff (mobiusAct gq r)) upperHalfPlaneSet :=
    hwdiff.1.comp (mobiusAct_contDiff gq) fun _ hp => mobiusAct_mem_uhp gq hp
  have hbox_int : IntegrableOn (fun p => ‖wdiff (mobiusAct gq p)‖ ^ 2)
      (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) (H : ℝ)) :=
    (((hwq_sm.continuousOn.norm.pow 2).mono fun p hp => by change 0 < p.2; linarith [hp.2.1]).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have h1 : (∫ p in modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}, ‖wdiff (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2) ≤
      (16 / 9 : ℝ) * ∫ p in Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) (H : ℝ), ‖wdiff (mobiusAct gq p)‖ ^ 2 := by
    have hint_l : IntegrableOn (fun p => ‖wdiff (mobiusAct gq p)‖ ^ 2 / p.2 ^ 2)
        (modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}) := by
      obtain ⟨Mw, -, hMw⟩ := isTestFn_bounded_and_grad hwdiff
      exact (integrableOn_modularD0_of_bdd ((hwq_sm.continuousOn.norm.pow 2).mono fun _ hp => hp.2.2.2)
        (B := Mw ^ 2) fun p hp => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have := (hMw (gq • ⟨⟨p.1, p.2⟩, hp.2.2.2⟩)).1; rw [← mobiusAct_ofUHP] at this
          exact pow_le_pow_left₀ (norm_nonneg _) this 2).mono_set Set.inter_subset_left
    have hstep1 := setIntegral_mono_on hint_l ((hbox_int.mono_set hsub).const_mul (16 / 9 : ℝ))
      (isOpen_modularD0_local.measurableSet.inter (measurableSet_le continuous_snd.measurable measurable_const)) fun p hp => by
        have hp34 : 3 / 4 < p.2 := (hsub hp).2.1
        rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
        have ht : 1 ≤ (16/9:ℝ) * p.2 ^ 2 := by nlinarith
        linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖wdiff (mobiusAct gq p)‖)]
    rw [integral_const_mul] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hbox_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)) (by norm_num))
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hpoinc := poincare_rect_grid (a := -1 / 2) (b := 1 / 2) (c := 3 / 4) (d := (H : ℝ))
    (by norm_num) (by linarith) (by norm_num) M hM_pos hwq_sm
  have hgrad := grad_rect_le_of_cover h4 (by norm_num) (cover_main_box (H : ℝ)) gq hwdiff
  have hcard4 : (({1, ModularGroup.S, ModularGroup.S * ModularGroup.T⁻¹, ModularGroup.S * ModularGroup.T} : Finset SL(2, ℤ)).card : ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_insert_le _ _).trans (by
      have h1' := Finset.card_insert_le ModularGroup.S {ModularGroup.S * ModularGroup.T⁻¹, ModularGroup.S * ModularGroup.T}
      have h2' := Finset.card_insert_le (ModularGroup.S * ModularGroup.T⁻¹) {ModularGroup.S * ModularGroup.T}
      simp at h1' h2' ⊢; omega)
  have hgrad_le : (∫ p in Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) (H : ℝ),
      (‖partialX (fun r => wdiff (mobiusAct gq r)) p‖ ^ 2 + ‖partialY (fun r => wdiff (mobiusAct gq r)) p‖ ^ 2)) ≤ 4 * (2 * 16) :=
    hgrad.trans (by nlinarith [hgrad_diff_bd, show 0 ≤ ‖(embedTest N wdiff hwdiff) 1‖ ^ 2 + ‖(embedTest N wdiff hwdiff) 2‖ ^ 2 by positivity])
  have h12 : (1 / 2 : ℝ) - (-1 / 2) = 1 := by norm_num
  rw [h12] at hpoinc
  have hstep1 := mul_le_mul_of_nonneg_left hgrad_le (show 0 ≤ 4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left havg_sum (show 0 ≤ 2 * (hx * hy) by dsimp [hx, hy]; exact mul_nonneg two_pos.le (mul_nonneg (by positivity) (div_nonneg (by linarith) (Nat.cast_nonneg _))))
  dsimp [hx, hy] at hstep2 ⊢; linarith

theorem exists_real_rayleigh_minimizer (N : ℕ) [NeZero N] (h4 : 4 ∣ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 3 / 16)
    (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    (hmin : ∀ ε : ℝ, 0 < ε → ∃ x : SobH N, (⟪x, gramM N x⟫_ℂ).re = 1 ∧ ‖x‖ ^ 2 < 1 + lam + ε) :
    0 < lam ∧ ∃ u : SobH N,
      ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re ∧
      (⟪u, gramM N u⟫_ℂ).re = 1 ∧
      starAmb N u.1 = u.1 := by
  -- Approximate the infimum by smooth test functions.
  choose v hv hv1 hv_norm using exists_smooth_approx_min hmin
  let y : ℕ → SobH N := fun n =>
    ⟨embedTest N (v n) (hv n), Submodule.le_topologicalClosure (testSubmodule N) ⟨v n, hv n, rfl⟩⟩
  have hy_bd : ∀ n, ‖y n‖ ≤ 2 := fun n => by
    have h1 : ‖y n‖ ^ 2 < 4 := by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      change ‖embedTest N (v n) (hv n)‖ ^ 2 < 4; linarith [hv_norm n, hlam1]
    nlinarith [norm_nonneg (y n)]
  -- Choose one subsequence for weak convergence and convergence of all cell averages.
  let ι := ℕ ⊕ ((sl2CongruenceReduction N).range × ℕ × (M : ℕ) × Fin (M + 1) × Fin (M + 1))
  let diagFn : ι → ℕ → ℂ := fun idx k =>
    match idx with
    | Sum.inl m => ⟪y m, y k⟫_ℂ
    | Sum.inr ⟨q, H, M, i, j⟩ =>
        cellAvg (-1 / 2) (1 / 2) (3 / 4) ((H + 2 : ℕ) : ℝ) (M + 1)
          (fun p => v k (mobiusAct (congruenceLift N q) p)) i j
  have hdiag_bd : ∃ C : ι → ℝ, ∀ idx k, ‖diagFn idx k‖ ≤ C idx := by
    refine ⟨fun idx => match idx with
      | Sum.inl _ => 4
      | Sum.inr ⟨_, H, M, _, _⟩ =>
          let hx := (1 : ℝ) / ((M + 1 : ℕ) : ℝ)
          let hy := (((H + 2 : ℕ) : ℝ) - 3 / 4) / ((M + 1 : ℕ) : ℝ)
          (hx * hy)⁻¹ * Real.sqrt ((hx * hy) * (((H + 2 : ℕ) : ℝ) ^ 2 * 8)), fun idx k => ?_⟩
    cases idx with
    | inl m =>
      exact (norm_inner_le_norm (y m) (y k)).trans (by nlinarith [hy_bd m, hy_bd k, norm_nonneg (y m), norm_nonneg (y k)])
    | inr p =>
      rcases p with ⟨q, H, M, i, j⟩
      dsimp only [diagFn, cellAvg]
      have hH2 : (2 : ℝ) ≤ ((H + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 H
      have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
      let hx := ((1 / 2 : ℝ) - (-1 / 2)) / ((M + 1 : ℕ) : ℝ)
      let hy := (((H + 2 : ℕ) : ℝ) - 3 / 4) / ((M + 1 : ℕ) : ℝ)
      have hhx : 0 < hx := by dsimp [hx]; positivity
      have hhy : 0 < hy := by dsimp [hy]; exact div_pos (by linarith) hMpos
      have hhx_eq : hx = 1 / ((M + 1 : ℕ) : ℝ) := by dsimp [hx]; ring
      let Q' := Ioc (-1 / 2 + (i : ℝ) * hx) (-1 / 2 + ((i : ℝ) + 1) * hx) ×ˢ
                Ioc (3 / 4 + (j : ℝ) * hy) (3 / 4 + ((j : ℝ) + 1) * hy)
      have hQ'_sub : Q' ⊆ Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) ((H + 2 : ℕ) : ℝ) := by
        refine prod_mono (fun x hx' => ?_) (fun y hy' => ?_)
        · have hiM : ((i : ℝ) + 1) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
          exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), hx'.1],
            by nlinarith [mul_div_cancel₀ ((1 / 2 : ℝ) - (-1 / 2)) hMpos.ne', hx'.2]⟩
        · have hjM : ((j : ℝ) + 1) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
          exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ), hy'.1],
            by nlinarith [mul_div_cancel₀ (((H + 2 : ℕ) : ℝ) - 3 / 4) hMpos.ne', hy'.2]⟩
      have hQ'_fin : (volume : Measure (ℝ × ℝ)) Q' ≠ ⊤ := by
        simp [Q', Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top]
      have hQ'_vol : (volume : Measure (ℝ × ℝ)).real Q' = hx * hy := by
        simp [Q', Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
          show (-1 / 2 + ((i : ℝ) + 1) * hx) - (-1 / 2 + (i : ℝ) * hx) = hx by ring,
          show (3 / 4 + ((j : ℝ) + 1) * hy) - (3 / 4 + (j : ℝ) * hy) = hy by ring,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hhx.le, ENNReal.toReal_ofReal hhy.le]
      have hvg_cont : ContinuousOn (fun r => v k (mobiusAct (congruenceLift N q) r))
          (Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (3 / 4 : ℝ) ((H + 2 : ℕ) : ℝ)) :=
        ((hv k).1.continuousOn.comp (mobiusAct_contDiff _).continuousOn fun _ hp => mobiusAct_mem_uhp _ hp).mono
          fun p hp => by change 0 < p.2; linarith [hp.2.1]
      have hvg_int : IntegrableOn (fun r => v k (mobiusAct (congruenceLift N q) r)) Q' :=
        (hvg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (hQ'_sub.trans (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      have hvg2_big : IntegrableOn (fun r => ‖v k (mobiusAct (congruenceLift N q) r)‖ ^ 2)
          (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) ((H + 2 : ℕ) : ℝ)) :=
        ((hvg_cont.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      have hjen := jensen_setIntegral_sq hQ'_fin hvg_int (hvg2_big.mono_set hQ'_sub)
      rw [hQ'_vol] at hjen
      have hL2 := L2_rect_le_of_cover (d := ((H + 2 : ℕ) : ℝ)) h4 (by norm_num) (by push_cast; linarith) (cover_main_box ((H + 2 : ℕ) : ℝ)) (congruenceLift N q) (hv k)
      rw [hv1 k] at hL2
      have hcard4 : (({1, ModularGroup.S, ModularGroup.S * ModularGroup.T⁻¹, ModularGroup.S * ModularGroup.T} : Finset SL(2, ℤ)).card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_insert_le _ _).trans (by
          have h1 := Finset.card_insert_le ModularGroup.S {ModularGroup.S * ModularGroup.T⁻¹, ModularGroup.S * ModularGroup.T}
          have h2 := Finset.card_insert_le (ModularGroup.S * ModularGroup.T⁻¹) {ModularGroup.S * ModularGroup.T}
          simp at h1 h2 ⊢; omega)
      have hbox_le : (∫ r in Q', ‖v k (mobiusAct (congruenceLift N q) r)‖ ^ 2) ≤ ((H + 2 : ℕ) : ℝ) ^ 2 * 8 :=
        (setIntegral_mono_set hvg2_big (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hQ'_sub)).trans (hL2.trans (by nlinarith [sq_nonneg ((H + 2 : ℕ) : ℝ)]))
      have hsq : ‖∫ r in Q', v k (mobiusAct (congruenceLift N q) r)‖ ≤
          Real.sqrt ((hx * hy) * (((H + 2 : ℕ) : ℝ) ^ 2 * 8)) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hjen.trans (mul_le_mul_of_nonneg_left hbox_le (mul_pos hhx hhy).le))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hhx hhy).le), ← hhx_eq]
      exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (mul_pos hhx hhy).le)
  obtain ⟨C_diag, hC_diag⟩ := hdiag_bd
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := exists_diag_subseq_countable (f := diagFn) hC_diag
  -- The weak limit u satisfies ‖u‖² ≤ 1 + λ.
  obtain ⟨u, hu_weak⟩ := weak_limit_of_diag (y := fun k => y (φ k)) (B := 2) (by norm_num)
    (fun k => hy_bd (φ k)) (fun m => hφ_conv (Sum.inl (φ m)))
  have hnorm_lim : Tendsto (fun k => ‖y (φ k)‖ ^ 2) atTop (𝓝 (1 + lam)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop).const_add (1 + lam))
      (fun k => by
        have hr := hray (y (φ k)); rw [gramM_re_eq_norm_sq] at hr
        change (1 + lam) * ‖(embedTest N (v (φ k)) (hv (φ k))) 0‖ ^ 2 ≤ _ at hr
        rw [hv1 (φ k), mul_one] at hr; exact hr)
      (fun k => (hv_norm (φ k)).le)
  have hu_le : ‖u‖ ^ 2 ≤ 1 + lam := norm_sq_le_of_weak_tendsto hu_weak hnorm_lim
  -- The IMS cusp bound and the grid Poincaré inequality give an L² Cauchy sequence.
  have hcauchy : CauchySeq (fun k => (y (φ k)).1 0) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨H, hH2, η, hη, htail⟩ := ims_cusp_tail_bound h4 hlam0 hlam1 hray (ε := ε ^ 2 / 16) (by positivity)
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)) η hη
    let Qcard : ℝ := (Fintype.card (sl2CongruenceReduction N).range : ℝ)
    have hQcard_pos : 0 < Qcard := Nat.cast_pos.mpr Fintype.card_pos
    let M : ℕ := ⌈Real.sqrt (2048 * Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) / ε ^ 2)⌉₊ + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have hM_bd : (16 / 9 : ℝ) * (Qcard / 2) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16))) < ε ^ 2 / 4 := by
      have hM_gt : Real.sqrt (2048 * Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) / ε ^ 2) < (M : ℝ) := by
        dsimp [M]; push_cast; linarith [Nat.le_ceil (Real.sqrt (2048 * Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) / ε ^ 2))]
      have hM_sq : 2048 * Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) / ε ^ 2 < (M : ℝ) ^ 2 := by
        have h1 := pow_lt_pow_left₀ hM_gt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hrewrite : (16 / 9 : ℝ) * (Qcard / 2) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16))) =
          (4096 / 9) * Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) / (M : ℝ) ^ 2 := by field_simp [hM_posR.ne']; ring
      rw [hrewrite, div_lt_iff₀ (sq_pos_of_pos hM_posR)]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hM_sq
      nlinarith [show 0 < Qcard * (1 + ((H : ℝ) - 3 / 4) ^ 2) by positivity]
    -- The diagonal sequence indexes the height and grid size by H − 2 and M − 1.
    let H' : ℕ := H - 2
    let M' : ℕ := M - 1
    have hH'_eq : ((H' + 2 : ℕ) : ℝ) = (H : ℝ) := by exact_mod_cast Nat.sub_add_cancel hH2
    have hM'_eq : M' + 1 = M := Nat.sub_add_cancel hM_pos
    let hx := (1 : ℝ) / (M : ℝ)
    let hy := ((H : ℝ) - 3 / 4) / (M : ℝ)
    have hcoeff_pos : 0 < (16 / 9 : ℝ) * (Qcard / 2) * (2 * (hx * hy)) * (M : ℝ) ^ 2 := by
      have : 0 < (H : ℝ) - 3 / 4 := by linarith [show (2 : ℝ) ≤ (H : ℝ) by exact_mod_cast hH2]
      dsimp [hx, hy]; positivity
    let δ_avg : ℝ := Real.sqrt (ε ^ 2 / (4 * ((16 / 9 : ℝ) * (Qcard / 2) * (2 * (hx * hy)) * (M : ℝ) ^ 2)))
    have hδ_avg : 0 < δ_avg := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hε) (by positivity))
    have hall_fin : ∀ p : (sl2CongruenceReduction N).range × Fin (M' + 1) × Fin (M' + 1),
        ∃ K : ℕ, ∀ k ≥ K, ∀ l ≥ K,
          ‖diagFn (Sum.inr ⟨p.1, H', M', p.2.1, p.2.2⟩) (φ k) - diagFn (Sum.inr ⟨p.1, H', M', p.2.1, p.2.2⟩) (φ l)‖ < δ_avg := by
      intro p
      obtain ⟨c, hc⟩ := hφ_conv (Sum.inr ⟨p.1, H', M', p.2.1, p.2.2⟩)
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq δ_avg hδ_avg
      exact ⟨K, fun k hk l hl => by simpa [dist_eq_norm] using hK k hk l hl⟩
    choose K_fin hK_fin using hall_fin
    let K₁ : ℕ := max K₀ (Finset.univ.sup K_fin)
    refine ⟨K₁, fun k hk l hl => ?_⟩
    rw [dist_eq_norm]
    let wdiff : ℝ × ℝ → ℂ := fun p => v (φ k) p - v (φ l) p
    have hwdiff : IsTestFn N wdiff := isTestFn_sub (hv (φ k)) (hv (φ l))
    have hnorm_eq : ‖(y (φ k)).1 0 - (y (φ l)).1 0‖ ^ 2 = congruenceIntegral N (fun p => ‖wdiff p‖ ^ 2) := by
      rw [← embedTest_L2_eq_congruenceIntegral h4 hwdiff, embedTest_sub_coord0 (hv (φ k)) (hv (φ l))]
    have hgrad_diff_bd := rellich_gradient_sub v hv hy_bd (φ k) (φ l)
    have hsplit := rellich_integral_split H hwdiff
    have htail_lt : (∑ q : (sl2CongruenceReduction N).range,
        ∫ p in modularD0 ∩ {p : ℝ × ℝ | (H : ℝ) < p.2}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 <
        ε ^ 2 / 4 := by
      have hk_tail := htail (hv (φ k)) (hv1 (φ k)) (by
        have h1 := hK₀ k (le_trans (le_max_left _ _) hk)
        dsimp only [Function.comp_apply] at h1
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; linarith [hv_norm (φ k)])
      have hl_tail := htail (hv (φ l)) (hv1 (φ l)) (by
        have h1 := hK₀ l (le_trans (le_max_left _ _) hl)
        dsimp only [Function.comp_apply] at h1
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; linarith [hv_norm (φ l)])
      have hle_sum := rellich_tail_sub H v hv (φ k) (φ l)
      linarith only [hle_sum, hk_tail, hl_tail]
    have hthick_lt : (∑ q : (sl2CongruenceReduction N).range,
        ∫ p in modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) / 2 <
        ε ^ 2 / 2 := by
      have hH2R : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
      have hterm : ∀ q : (sl2CongruenceReduction N).range,
          (∫ p in modularD0 ∩ {p : ℝ × ℝ | p.2 ≤ (H : ℝ)}, ‖wdiff (mobiusAct (congruenceLift N q) p)‖ ^ 2 / p.2 ^ 2) ≤
            (16 / 9 : ℝ) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16)) +
              2 * (hx * hy) * ((M : ℝ) ^ 2 * δ_avg ^ 2)) := fun q => by
        let gq := congruenceLift N q
        have havg_sum : (∑ i : Fin M, ∑ j : Fin M, ‖cellAvg (-1 / 2) (1 / 2) (3 / 4) (H : ℝ) M (fun r => wdiff (mobiusAct gq r)) i j‖ ^ 2) ≤
            (M : ℝ) ^ 2 * δ_avg ^ 2 := by
          have hcell_le : ∀ (i j : Fin M), ‖cellAvg (-1 / 2) (1 / 2) (3 / 4) (H : ℝ) M (fun r => wdiff (mobiusAct gq r)) i j‖ ^ 2 ≤ δ_avg ^ 2 := by
            intro i j
            let i' : Fin (M' + 1) := ⟨i.1, hM'_eq.symm ▸ i.2⟩
            let j' : Fin (M' + 1) := ⟨j.1, hM'_eq.symm ▸ j.2⟩
            have hlt_ij := hK_fin (q, i', j') k (le_trans (le_trans (Finset.le_sup (f := K_fin) (Finset.mem_univ (q, i', j'))) (le_max_right _ _)) hk)
              l (le_trans (le_trans (Finset.le_sup (f := K_fin) (Finset.mem_univ (q, i', j'))) (le_max_right _ _)) hl)
            have heq_cell : cellAvg (-1 / 2) (1 / 2) (3 / 4) (H : ℝ) M (fun r => wdiff (mobiusAct gq r)) i j =
                diagFn (Sum.inr ⟨q, H', M', i', j'⟩) (φ k) - diagFn (Sum.inr ⟨q, H', M', i', j'⟩) (φ l) := by
              dsimp only [diagFn, cellAvg]
              have hM_cast : ((M' + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hM'_eq
              rw [hH'_eq, hM_cast]
              have hint_sub := rellich_cell_integrable H M hH2R hM_pos gq i j v hv
              rw [← mul_sub, ← integral_sub (hint_sub (φ k)) (hint_sub (φ l))]
            rw [heq_cell]
            exact (pow_lt_pow_left₀ hlt_ij (norm_nonneg _) two_ne_zero).le
          calc (∑ i : Fin M, ∑ j : Fin M, ‖cellAvg (-1 / 2) (1 / 2) (3 / 4) (H : ℝ) M (fun r => wdiff (mobiusAct gq r)) i j‖ ^ 2)
              ≤ ∑ _i : Fin M, ∑ _j : Fin M, δ_avg ^ 2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell_le i j
            _ = (M : ℝ) ^ 2 * δ_avg ^ 2 := by simp [sq, mul_assoc]
        exact rellich_thick_tile h4 H M hH2R hM_pos hwdiff hgrad_diff_bd δ_avg q havg_sum
      have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hterm q
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      have hδ_sq : (16 / 9 : ℝ) * (Qcard / 2) * (2 * (hx * hy)) * (M : ℝ) ^ 2 * δ_avg ^ 2 = ε ^ 2 / 4 := by
        dsimp [δ_avg]; rw [Real.sq_sqrt (div_nonneg (sq_nonneg _) (by positivity))]
        generalize ((16 / 9 : ℝ) * (Qcard / 2) * (2 * (hx * hy)) * (M : ℝ) ^ 2) = C at hcoeff_pos ⊢
        field_simp [hcoeff_pos.ne']
      have hcomb : Qcard * ((16 / 9 : ℝ) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16)) +
          2 * (hx * hy) * ((M : ℝ) ^ 2 * δ_avg ^ 2))) / 2 =
          (16 / 9 : ℝ) * (Qcard / 2) * (4 * ((1 / (M : ℝ)) ^ 2 + (((H : ℝ) - 3 / 4) / (M : ℝ)) ^ 2) * (4 * (2 * 16))) +
          (16 / 9 : ℝ) * (Qcard / 2) * (2 * (hx * hy)) * (M : ℝ) ^ 2 * δ_avg ^ 2 := by ring
      dsimp [Qcard] at hcomb hM_bd hδ_sq ⊢; linarith
    have hsq_lt : ‖(y (φ k)).1 0 - (y (φ l)).1 0‖ ^ 2 < ε ^ 2 := by
      rw [hnorm_eq, hsplit]
      linarith only [htail_lt, hthick_lt, sq_pos_of_pos hε]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq_lt
  -- Strong convergence preserves the unit L² norm. Pass to a real minimizer.
  have hu1 : (⟪u, gramM N u⟫_ℂ).re = 1 :=
    gramM_eq_one_of_weak_and_cauchy hu_weak (fun k => by rw [gramM_re_eq_norm_sq]; exact hv1 (φ k)) hcauchy
  have hu_ray : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re := by rw [hu1, mul_one]; exact hu_le
  exact ⟨pos_lam_of_minimizer h4 hlam0 hu_ray hu1, exists_real_minimizer_of_minimizer hray hu_ray hu1⟩

end

end Kontorovich.ApollonianLocalGlobal
