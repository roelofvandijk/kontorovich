module

public import Kontorovich.ApollonianLocalGlobal.RellichTiles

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

/-! ### 6. Positivity `0 < lam` and Main Theorem `exists_real_rayleigh_minimizer` -/

lemma isTestFn_sub {N : ℕ} [NeZero N] {v w : ℝ × ℝ → ℂ} (hv : IsTestFn N v) (hw : IsTestFn N w) :
    IsTestFn N (fun p => v p - w p) := by
  have heq : (fun p => v p - w p) = v + (-1 : ℂ) • w := by ext p; simp [sub_eq_add_neg]
  rw [heq]; exact isTestFn_add hv (isTestFn_smul (-1) hw)

lemma embedTest_sub_coord0 {N : ℕ} [NeZero N] {v w : ℝ × ℝ → ℂ}
    (hv : IsTestFn N v) (hw : IsTestFn N w) :
    (embedTest N (fun p => v p - w p) (isTestFn_sub hv hw)) 0 = (embedTest N v hv) 0 - (embedTest N w hw) 0 := by
  apply Lp.ext_iff.mpr
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_sub hv hw)).1,
    Lp.coeFn_sub ((embedTest N v hv) 0) ((embedTest N w hw) 0),
    MemLp.coeFn_toLp (isTestFn_memLp hv).1, MemLp.coeFn_toLp (isTestFn_memLp hw).1] with z h1 h2 h3 h4
  change ((isTestFn_memLp (isTestFn_sub hv hw)).1.toLp _) z = ((embedTest N v hv) 0 - (embedTest N w hw) 0) z
  rw [h1, h2]; change _ = ((isTestFn_memLp hv).1.toLp _) z - ((isTestFn_memLp hw).1.toLp _) z
  rw [h3, h4]

lemma embedTest_smul_eq {N : ℕ} [NeZero N] (c : ℂ) {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    embedTest N (fun p => c * v p) (isTestFn_smul c hv) = c • embedTest N v hv := by
  apply PiLp.ext; intro i; fin_cases i
  · apply Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).1,
      Lp.coeFn_smul c ((embedTest N v hv) 0), MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z h1 h2 h3
    change ((isTestFn_memLp (isTestFn_smul c hv)).1.toLp _) z = (c • (embedTest N v hv) 0) z
    rw [h1, h2]; change _ = c * ((isTestFn_memLp hv).1.toLp _) z; rw [h3]; rfl
  · apply Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).2.1,
      Lp.coeFn_smul c ((embedTest N v hv) 1), MemLp.coeFn_toLp (isTestFn_memLp hv).2.1] with z h1 h2 h3
    change ((isTestFn_memLp (isTestFn_smul c hv)).2.1.toLp _) z = (c • (embedTest N v hv) 1) z
    rw [h1, h2]; change _ = c * ((isTestFn_memLp hv).2.1.toLp _) z; rw [h3]
    have hdv := (hv.1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
    unfold partialX; rw [fderiv_const_smul hdv]; simp [mul_left_comm]
  · apply Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_smul c hv)).2.2,
      Lp.coeFn_smul c ((embedTest N v hv) 2), MemLp.coeFn_toLp (isTestFn_memLp hv).2.2] with z h1 h2 h3
    change ((isTestFn_memLp (isTestFn_smul c hv)).2.2.toLp _) z = (c • (embedTest N v hv) 2) z
    rw [h1, h2]; change _ = c * ((isTestFn_memLp hv).2.2.toLp _) z; rw [h3]
    have hdv := (hv.1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
    unfold partialY; rw [fderiv_const_smul hdv]; simp [mul_left_comm]

private lemma eq_const_of_L2_tendsto_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs_pos : 0 < μ.real s) (hs_fin : μ s ≠ ⊤)
    {f : ℕ → α → ℂ} {c₁ c₂ : ℂ}
    (hf : ∀ n, IntegrableOn (fun x => ‖f n x - c₁‖ ^ 2) s μ ∧ IntegrableOn (fun x => ‖f n x - c₂‖ ^ 2) s μ)
    (h1 : Tendsto (fun n => ∫ x in s, ‖f n x - c₁‖ ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∫ x in s, ‖f n x - c₂‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    c₁ = c₂ := by
  have hle : ∀ n, μ.real s * ‖c₁ - c₂‖ ^ 2 ≤
      2 * (∫ x in s, ‖f n x - c₁‖ ^ 2 ∂μ) + 2 * (∫ x in s, ‖f n x - c₂‖ ^ 2 ∂μ) := fun n => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hf n).1.const_mul 2) ((hf n).2.const_mul 2)]
    have hconst : μ.real s * ‖c₁ - c₂‖ ^ 2 = ∫ _x in s, ‖c₁ - c₂‖ ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    rw [hconst]
    refine integral_mono_ae (integrableOn_const hs_fin) (((hf n).1.const_mul 2).add ((hf n).2.const_mul 2))
      (Filter.Eventually.of_forall fun x => ?_)
    have htri : ‖c₁ - c₂‖ ≤ ‖f n x - c₁‖ + ‖f n x - c₂‖ := by
      have : c₁ - c₂ = -(f n x - c₁) + (f n x - c₂) := by ring
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    dsimp only [Pi.add_apply]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖f n x - c₁‖ - ‖f n x - c₂‖)]
  have h0 : μ.real s * ‖c₁ - c₂‖ ^ 2 ≤ 0 :=
    ge_of_tendsto (by simpa using (h1.const_mul 2).add (h2.const_mul 2)) (Filter.Eventually.of_forall hle)
  have hsq0 : ‖c₁ - c₂‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h0 hs_pos) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (c₁ - c₂)]))

/-- Vanishing gradient energy forces a constant limit on each covered rectangle. -/
private lemma constant_on_covered_rectangle {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {u : SobH N} (v : ℕ → ℝ × ℝ → ℂ) (hv : ∀ n, IsTestFn N (v n))
    (hL2_tend : Tendsto (fun n => (embedTest N (v n) (hv n)) 0) atTop (𝓝 (u.1 0)))
    (hgrad_tend : Tendsto (fun n => ‖(embedTest N (v n) (hv n)) 1‖ ^ 2 +
      ‖(embedTest N (v n) (hv n)) 2‖ ^ 2) atTop (𝓝 0)) :
    ∀ (g : SL(2, ℤ)) (a b c d : ℝ), a < b → c < d → 0 < c →
      (∃ S : Finset SL(2, ℤ), ∀ z : ℍ, z.re ∈ Ioc a b → z.im ∈ Ioc c d → ∃ h ∈ S, h⁻¹ • z ∈ ModularGroup.fd) →
      ∃ α : ℂ, Tendsto (fun n => ∫ p in Ioc a b ×ˢ Ioc c d, ‖v n (mobiusAct g p) - α‖ ^ 2) atTop (𝓝 0) := by
  intro g a b c d hab hcd hc ⟨S, hcov⟩
  let Q := Ioc a b ×ˢ Ioc c d
  let A := (b - a) * (d - c)
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hQ_vol : (volume : Measure (ℝ × ℝ)).real Q = A := by
    simp [Q, A, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, ENNReal.toReal_ofReal (sub_pos.mpr hcd).le]
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q ≠ ⊤ := by
    simp [Q, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top]
  let avg : ℕ → ℂ := fun n => ((A⁻¹ : ℝ) : ℂ) * ∫ p in Q, v n (mobiusAct g p)
  have hdiff_tend : Tendsto (fun n => ∫ p in Q, ‖v n (mobiusAct g p) - avg n‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa using hgrad_tend.const_mul (2 * ((b - a) ^ 2 + (d - c) ^ 2) * ((S.card : ℝ) * 2)))
    have hvg_sm : ContDiffOn ℝ ∞ (fun r => v n (mobiusAct g r)) upperHalfPlaneSet :=
      (hv n).1.comp (mobiusAct_contDiff g) fun _ hp => mobiusAct_mem_uhp g hp
    exact (poincare_rect_one hab hcd hc hvg_sm).trans
      (by nlinarith [grad_rect_le_of_cover h4 hc hcov g (hv n),
        show 0 ≤ 2 * ((b - a) ^ 2 + (d - c) ^ 2) by positivity])
  have hvg_int : ∀ n, IntegrableOn (fun p => v n (mobiusAct g p)) Q := fun n =>
    (((hv n).1.continuousOn.comp (mobiusAct_contDiff g).continuousOn fun _ hp => mobiusAct_mem_uhp g hp).mono
      (fun _ (hp : _ ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1) |>.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have havg_cauchy : CauchySeq avg := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hcau := hL2_tend.cauchySeq; rw [Metric.cauchySeq_iff] at hcau
    have hfac : 0 < A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) + 1 := by positivity
    obtain ⟨K, hK⟩ := hcau (ε / Real.sqrt (A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) + 1))
      (div_pos hε (Real.sqrt_pos.mpr hfac))
    refine ⟨K, fun m hm n hn => ?_⟩
    let hsub : IsTestFn N (fun p => v m p - v n p) := isTestFn_sub (hv m) (hv n)
    have hL2_bd := L2_rect_le_of_cover h4 hc hcd.le hcov g hsub
    rw [embedTest_sub_coord0 (hv m) (hv n)] at hL2_bd
    have havg_diff : avg m - avg n = ((A⁻¹ : ℝ) : ℂ) * ∫ p in Q, (v m (mobiusAct g p) - v n (mobiusAct g p)) := by
      dsimp [avg]; rw [← mul_sub, ← integral_sub (hvg_int m) (hvg_int n)]
    have hjen := jensen_setIntegral_sq hQ_fin ((hvg_int m).sub (hvg_int n))
      ((((((hv m).1.continuousOn.sub (hv n).1.continuousOn).comp (mobiusAct_contDiff g).continuousOn
        fun _ hp => mobiusAct_mem_uhp g hp).norm.pow 2).mono
        fun _ (hp : _ ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
    rw [hQ_vol] at hjen; dsimp only [Pi.sub_apply] at hjen
    have hsq : ‖avg m - avg n‖ ^ 2 ≤ A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) *
        ‖(embedTest N (v m) (hv m)) 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2 := by
      rw [havg_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), mul_pow]
      have h1 := mul_le_mul_of_nonneg_left (hjen.trans (mul_le_mul_of_nonneg_left hL2_bd hA_pos.le)) (sq_nonneg A⁻¹)
      have h2 : A⁻¹ ^ 2 * (A * (d ^ 2 * ((S.card : ℝ) * (2 * ‖(embedTest N (v m) (hv m)) 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2)))) =
          A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) * ‖(embedTest N (v m) (hv m)) 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2 := by
        field_simp [hA_pos.ne']
      linarith
    have hdist : ‖(embedTest N (v m) (hv m)) 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2 <
        ε ^ 2 / (A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) + 1) := by
      have h1 := pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hK m hm n hn) (norm_nonneg _) two_ne_zero
      rwa [div_pow, Real.sq_sqrt hfac.le] at h1
    rw [dist_eq_norm]
    have hlt_sq : ‖avg m - avg n‖ ^ 2 < ε ^ 2 := by
      have hnn : 0 ≤ A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) := by positivity
      have hle1 : A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) * (ε ^ 2 / (A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) + 1)) ≤ ε ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hfac]; nlinarith [sq_nonneg ε]
      by_cases h0 : A⁻¹ * (d ^ 2 * ((S.card : ℝ) * 2)) = 0
      · rw [h0, zero_mul] at hsq; nlinarith [sq_pos_of_pos hε]
      · exact (hsq.trans_lt (mul_lt_mul_of_pos_left hdist (lt_of_le_of_ne hnn (Ne.symm h0)))).trans_le hle1
    nlinarith [norm_nonneg (avg m - avg n)]
  obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete havg_cauchy
  refine ⟨α, squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (by simpa using (hdiff_tend.const_mul 2).add (((tendsto_iff_norm_sub_tendsto_zero.mp hα).pow 2).const_mul (2 * A)))⟩
  have hpt : ∀ p ∈ Q, ‖v n (mobiusAct g p) - α‖ ^ 2 ≤ 2 * ‖v n (mobiusAct g p) - avg n‖ ^ 2 + 2 * ‖avg n - α‖ ^ 2 := fun p _ => by
    have htri : ‖v n (mobiusAct g p) - α‖ ≤ ‖v n (mobiusAct g p) - avg n‖ + ‖avg n - α‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (v n (mobiusAct g p) - avg n) (avg n - α)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖v n (mobiusAct g p) - avg n‖ - ‖avg n - α‖)]
  have hcont_sub : ∀ c0 : ℂ, IntegrableOn (fun p => ‖v n (mobiusAct g p) - c0‖ ^ 2) Q := fun c0 =>
    (((((hv n).1.continuousOn.comp (mobiusAct_contDiff g).continuousOn fun _ hp => mobiusAct_mem_uhp g hp).sub
      continuousOn_const).norm.pow 2).mono fun _ (hp : _ ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hle := setIntegral_mono_on (hcont_sub α) (((hcont_sub (avg n)).const_mul 2).add (integrableOn_const hQ_fin))
    (measurableSet_Ioc.prod measurableSet_Ioc) hpt
  dsimp only [Pi.add_apply] at hle
  rw [integral_add ((hcont_sub (avg n)).const_mul 2) (integrableOn_const hQ_fin),
    integral_const_mul, setIntegral_const, smul_eq_mul, hQ_vol] at hle
  linarith

lemma pos_lam_of_minimizer {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    {lam : ℝ} (hlam0 : 0 ≤ lam)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    (hu1 : (⟪u, gramM N u⟫_ℂ).re = 1) :
    0 < lam := by
  by_contra hnot
  have hlam : lam = 0 := le_antisymm (not_lt.mp hnot) hlam0
  subst hlam
  have hgrad0 : u.1 1 = 0 ∧ u.1 2 = 0 := by
    rw [norm_sq_SobH, ← gramM_re_eq_norm_sq, hu1] at hu
    exact ⟨norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1 1‖, sq_nonneg ‖u.1 2‖, norm_nonneg (u.1 1)]),
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1 1‖, sq_nonneg ‖u.1 2‖, norm_nonneg (u.1 2)])⟩
  have happrox : ∀ n : ℕ, ∃ (v : ℝ × ℝ → ℂ) (hv : IsTestFn N v), ‖embedTest N v hv - u.1‖ < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp u.2 (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨v, hv, by simpa [dist_eq_norm, norm_sub_rev] using hy⟩
  choose v hv hv_dist using happrox
  have hL2_tend : Tendsto (fun n => (embedTest N (v n) (hv n)) 0) atTop (𝓝 (u.1 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (PiLp.norm_apply_le (embedTest N (v n) (hv n) - u.1) 0).trans (hv_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hgrad_tend : Tendsto (fun n => ‖(embedTest N (v n) (hv n)) 1‖ ^ 2 +
      ‖(embedTest N (v n) (hv n)) 2‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
    have hsq : ‖embedTest N (v n) (hv n) - u.1‖ ^ 2 =
        ‖(embedTest N (v n) (hv n)) 0 - u.1 0‖ ^ 2 + ‖(embedTest N (v n) (hv n)) 1‖ ^ 2 +
        ‖(embedTest N (v n) (hv n)) 2‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      change _ + ‖(embedTest N (v n) (hv n)) 1 - u.1 1‖ ^ 2 + ‖(embedTest N (v n) (hv n)) 2 - u.1 2‖ ^ 2 = _
      rw [hgrad0.1, hgrad0.2, sub_zero, sub_zero]
      rfl
    have h1 : ‖(embedTest N (v n) (hv n)) 1‖ ^ 2 + ‖(embedTest N (v n) (hv n)) 2‖ ^ 2 ≤
        ‖embedTest N (v n) (hv n) - u.1‖ ^ 2 := by linarith [sq_nonneg ‖(embedTest N (v n) (hv n)) 0 - u.1 0‖]
    simpa using h1.trans (pow_le_pow_left₀ (norm_nonneg _) (hv_dist n).le 2)
  have hbox_const := constant_on_covered_rectangle h4 (u := u) v hv hL2_tend hgrad_tend
  -- Define `α g` on `B₀ := Ioc (-1/2) (1/2) ×ˢ Ioc 1 2` (covered by `{1}`)
  have hcov_B0 : ∀ z : ℍ, z.re ∈ Ioc (-1 / 2 : ℝ) (1 / 2) → z.im ∈ Ioc (1 : ℝ) 2 →
      ∃ h ∈ ({1} : Finset SL(2, ℤ)), h⁻¹ • z ∈ ModularGroup.fd := fun z hx hy =>
    ⟨1, by simp, by rw [inv_one, one_smul]; exact ⟨by simp [Complex.normSq_apply]; nlinarith [hy.1, sq_nonneg z.re], abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩⟩
  let α : SL(2, ℤ) → ℂ := fun g => (hbox_const g (-1 / 2) (1 / 2) 1 2 (by norm_num) (by norm_num) one_pos ⟨{1}, hcov_B0⟩).choose
  have hα_tend : ∀ g, Tendsto (fun n => ∫ p in Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2, ‖v n (mobiusAct g p) - α g‖ ^ 2) atTop (𝓝 0) :=
    fun g => (hbox_const g (-1 / 2) (1 / 2) 1 2 (by norm_num) (by norm_num) one_pos ⟨{1}, hcov_B0⟩).choose_spec
  have hint_box : ∀ (g : SL(2, ℤ)) (a b c d : ℝ), 0 < c → ∀ (n : ℕ) (c0 : ℂ),
      IntegrableOn (fun p => ‖v n (mobiusAct g p) - c0‖ ^ 2) (Ioc a b ×ˢ Ioc c d) := fun g a b c d hc n c0 => by
    by_cases h1 : a < b ∧ c < d
    · exact (((((hv n).1.continuousOn.comp (mobiusAct_contDiff g).continuousOn fun _ hp => mobiusAct_mem_uhp g hp).sub
        continuousOn_const).norm.pow 2).mono fun _ (hp : _ ∈ Icc a b ×ˢ Icc c d) => lt_of_lt_of_le hc hp.2.1).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    · rcases not_and_or.mp h1 with hab | hcd
      · rw [Ioc_eq_empty hab, empty_prod]; exact integrableOn_empty
      · rw [Ioc_eq_empty hcd, prod_empty]; exact integrableOn_empty
  have hsub_tend : ∀ (g : SL(2, ℤ)) {a b c d a' b' c' d' : ℝ} (hc : 0 < c)
      (hsub : Ioc a' b' ×ˢ Ioc c' d' ⊆ Ioc a b ×ˢ Ioc c d) {c0 : ℂ},
      Tendsto (fun n => ∫ p in Ioc a b ×ˢ Ioc c d, ‖v n (mobiusAct g p) - c0‖ ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ p in Ioc a' b' ×ˢ Ioc c' d', ‖v n (mobiusAct g p) - c0‖ ^ 2) atTop (𝓝 0) := by
    intro g a b c d a' b' c' d' hc hsub c0 ht
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
      setIntegral_mono_set (hint_box g _ _ _ _ hc n _) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hsub)) ht
  -- `α (g * T) = α g` via `B_T = Ioc (-1/2) (3/2) ×ˢ Ioc 1 2`
  have hα_T : ∀ g : SL(2, ℤ), α (g * ModularGroup.T) = α g := fun g => by
    obtain ⟨β, hβ⟩ := hbox_const g (-1 / 2) (3 / 2) 1 2 (by norm_num) (by norm_num) one_pos ⟨{1, ModularGroup.T}, cover_T_box⟩
    have h1 : β = α g := eq_const_of_L2_tendsto_two (s := Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2)
      (by simp [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)
      (by simp [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top])
      (fun n => ⟨hint_box g _ _ _ _ one_pos n β, hint_box g _ _ _ _ one_pos n (α g)⟩)
      (hsub_tend g one_pos (prod_mono (Ioc_subset_Ioc_right (by norm_num)) Subset.rfl) hβ) (hα_tend g)
    have hshift : Tendsto (fun n => ∫ p in Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2, ‖v n (mobiusAct (g * ModularGroup.T) p) - β‖ ^ 2) atTop (𝓝 0) := by
      have hsub := hsub_tend g one_pos (a' := 1 / 2) (b' := 3 / 2) (c' := 1) (d' := 2)
        (prod_mono (Ioc_subset_Ioc_left (by norm_num)) Subset.rfl) hβ
      refine hsub.congr fun n => ?_
      have hmp : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + 1, p.2)) volume volume :=
        (measurePreserving_add_right volume (1 : ℝ)).prod (MeasurePreserving.id volume)
      have him : (fun p : ℝ × ℝ => (p.1 + 1, p.2)) '' (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2) =
          Ioc (1 / 2 : ℝ) (3 / 2) ×ˢ Ioc 1 2 := by
        ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioc, Prod.mk.injEq]
        exact ⟨by rintro ⟨⟨u, v⟩, ⟨⟨h1, h2⟩, hy⟩, rfl, rfl⟩; exact ⟨⟨by linarith, by linarith⟩, hy⟩,
          fun ⟨⟨h1, h2⟩, hy⟩ => ⟨(x - 1, y), ⟨⟨by linarith, by linarith⟩, hy⟩, by ring, rfl⟩⟩
      rw [← him, hmp.setIntegral_image_emb (by
        exact (measurableEmbedding_addRight (1 : ℝ)).prodMap MeasurableEmbedding.id)]
      refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
      have hp_uhp : p ∈ upperHalfPlaneSet := lt_trans one_pos hp.2.1
      let z : ℍ := ⟨⟨p.1, p.2⟩, hp_uhp⟩
      have hact : mobiusAct g (p.1 + 1, p.2) = mobiusAct (g * ModularGroup.T) p := by
        have hT : ofUHP (ModularGroup.T • z) = (p.1 + 1, p.2) :=
          Prod.ext (ModularGroup.re_T_smul z) (ModularGroup.im_T_smul z)
        rw [← hT, mobiusAct_ofUHP, show p = ofUHP z from rfl, mobiusAct_ofUHP, mul_smul]
      exact congrArg (fun t => ‖v n t - β‖ ^ 2) hact
    have h2 : β = α (g * ModularGroup.T) := eq_const_of_L2_tendsto_two (s := Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2)
      (by simp [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)
      (by simp [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top])
      (fun n => ⟨hint_box (g * ModularGroup.T) _ _ _ _ one_pos n β, hint_box (g * ModularGroup.T) _ _ _ _ one_pos n (α (g * ModularGroup.T))⟩)
      hshift (hα_tend (g * ModularGroup.T))
    rw [← h1, h2]
  -- Transport rectangular L² convergence across the upper half-plane chart.
  have hbox_int (g : SL(2, ℤ)) (a b c d : ℝ) (hc : 0 < c) (n : ℕ) (c₀ : ℂ) :
      IntegrableOn (fun z : ℍ => ‖v n (ofUHP (g • z)) - c₀‖ ^ 2) (ofUHP ⁻¹' (Ioc a b ×ˢ Ioc c d)) volume := by
    have hcomp : IsCompact (ofUHP ⁻¹' (Icc a b ×ˢ Icc c d)) := by
      rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
      have him : UpperHalfPlane.coe '' (ofUHP ⁻¹' (Icc a b ×ˢ Icc c d)) =
          Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨ofUHP z, hz, by apply Complex.ext <;> simp [ofUHP]⟩
        · rintro ⟨⟨x, y⟩, hxy, rfl⟩
          exact ⟨⟨Complex.equivRealProdCLM.symm (x, y), hc.trans_le hxy.2.1⟩, hxy, rfl⟩
      rw [him]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hcont : Continuous (fun z : ℍ => v n (ofUHP (g • z))) :=
      (hv n).1.continuousOn.comp_continuous
        ((UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).comp (continuous_const_smul g))
        (fun z => ofUHP_mem_uhp _)
    exact (((hcont.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set
      (preimage_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hbox_transfer (g : SL(2, ℤ)) {a b c d : ℝ} (hc : 0 < c) (c₀ : ℂ)
      (hs : Set ℍ) (hsub : hs ⊆ ofUHP ⁻¹' (Ioc a b ×ˢ Ioc c d))
      (ht : Tendsto (fun n => ∫ p in Ioc a b ×ˢ Ioc c d, ‖v n (mobiusAct g p) - c₀‖ ^ 2) atTop (𝓝 0)) :
      Tendsto (fun n => ∫ z in hs, ‖v n (ofUHP (g • z)) - c₀‖ ^ 2 ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by simpa only [mul_zero] using ht.const_mul (1 / c ^ 2))
    refine (setIntegral_mono_set (hbox_int g a b c d hc n c₀)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hsub)).trans ?_
    let F : ℝ × ℝ → ℝ := fun p => if p ∈ upperHalfPlaneSet then ‖v n (mobiusAct g p) - c₀‖ ^ 2 else 0
    have hmeas : Measurable F := measurable_uhp_ite
      ((((hv n).1.continuousOn.comp (mobiusAct_contDiff g).continuousOn fun _ hp => mobiusAct_mem_uhp g hp).sub
        continuousOn_const).norm.pow 2)
    have hfn : (fun z : ℍ => ‖v n (ofUHP (g • z)) - c₀‖ ^ 2) = fun z => F (ofUHP z) := by
      funext z; simp only [F, ofUHP_mem_uhp, ite_true, mobiusAct_ofUHP]
    rw [hfn, setIntegral_uhp_eq_realProd_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
      (fun _ hp => hc.trans hp.2.1) (fun p => by dsimp [F]; split_ifs <;> positivity) hmeas,
      ← integral_const_mul]
    by_cases hI : IntegrableOn (fun p => F p / p.2 ^ 2) (Ioc a b ×ˢ Ioc c d)
    · refine setIntegral_mono_on hI ((hint_box g a b c d hc n c₀).const_mul (1 / c ^ 2))
        (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => ?_
      dsimp only [F]
      rw [ite_eq_left (show p ∈ upperHalfPlaneSet from hc.trans hp.2.1), one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hc.le hp.2.1.le 2)
    · rw [integral_undef hI]
      exact integral_nonneg fun _ => mul_nonneg (by positivity) (sq_nonneg _)
  -- `α (g * S) = α g` via `B_S = Ioc (-1/4) (1/4) ×ˢ Ioc (3/4) (5/4)`
  have hα_S : ∀ g : SL(2, ℤ), α (g * ModularGroup.S) = α g := fun g => by
    obtain ⟨β, hβ⟩ := hbox_const g (-1 / 4) (1 / 4) (3 / 4) (5 / 4) (by norm_num) (by norm_num) (by norm_num) ⟨{1, ModularGroup.S}, cover_S_box⟩
    have h1 : β = α g := eq_const_of_L2_tendsto_two (s := Ioc (-1 / 4 : ℝ) (1 / 4) ×ˢ Ioc 1 (5 / 4))
      (by simp [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)
      (by simp [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top])
      (fun n => ⟨hint_box g _ _ _ _ one_pos n β, hint_box g _ _ _ _ one_pos n (α g)⟩)
      (hsub_tend g (by norm_num) (prod_mono Subset.rfl (Ioc_subset_Ioc_left (by norm_num))) hβ)
      (hsub_tend g one_pos (prod_mono (Ioc_subset_Ioc (by norm_num) (by norm_num)) (Ioc_subset_Ioc_right (by norm_num))) (hα_tend g))
    let E_S : Set (ℝ × ℝ) := Ioc (-1 / 5 : ℝ) (1 / 5) ×ˢ Ioc (3 / 4 : ℝ) (4 / 5)
    have hES_maps : MapsTo (fun z : ℍ => ModularGroup.S • z) (ofUHP ⁻¹' E_S)
        (ofUHP ⁻¹' (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2)) := fun z hz => by
      obtain ⟨hSre, hSim⟩ := smul_S_re_im z
      have hx : z.re ∈ Ioc (-1/5 : ℝ) (1/5) := hz.1
      have hy : z.im ∈ Ioc (3/4 : ℝ) (4/5) := hz.2
      have hlo : 9 / 16 < z.re ^ 2 + z.im ^ 2 := by nlinarith [hy.1, sq_nonneg z.re]
      have hhi : z.re ^ 2 + z.im ^ 2 ≤ 17 / 25 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1.le),
          pow_le_pow_left₀ z.im_pos.le hy.2 2]
      have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by linarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · change -1 / 2 < (ModularGroup.S • z).re; rw [hSre, lt_div_iff₀ hpos]; nlinarith [hx.2]
      · change (ModularGroup.S • z).re ≤ 1 / 2; rw [hSre, div_le_iff₀ hpos]; nlinarith [hx.1]
      · change 1 < (ModularGroup.S • z).im; rw [hSim, lt_div_iff₀ hpos]; linarith [hy.1]
      · change (ModularGroup.S • z).im ≤ 2; rw [hSim, div_le_iff₀ hpos]; linarith [hy.2]
    have hES_uhp1 : Tendsto (fun n => ∫ z in ofUHP ⁻¹' E_S, ‖v n (ofUHP (g • z)) - β‖ ^ 2 ∂volume) atTop (𝓝 0) := by
      exact hbox_transfer g (a := -1/5) (b := 1/5) (c := 3/4) (d := 4/5) (by norm_num) β _ Subset.rfl
        (hsub_tend g (by norm_num) (prod_mono (Ioc_subset_Ioc (by norm_num) (by norm_num))
          (Ioc_subset_Ioc_right (by norm_num))) hβ)
    have hES_uhp2 : Tendsto (fun n => ∫ z in ofUHP ⁻¹' E_S, ‖v n (ofUHP (g • z)) - α (g * ModularGroup.S)‖ ^ 2 ∂volume) atTop (𝓝 0) := by
      have hsub_smul : ModularGroup.S • (ofUHP ⁻¹' E_S) ⊆ ofUHP ⁻¹' (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2) := by
        rintro _ ⟨z, hz, rfl⟩; exact hES_maps hz
      refine (hbox_transfer (g * ModularGroup.S) one_pos _ _ hsub_smul (hα_tend _)).congr fun n => ?_
      have heq : (∫ z in ofUHP ⁻¹' E_S, ‖v n (ofUHP (g • z)) - α (g * ModularGroup.S)‖ ^ 2 ∂volume) =
          ∫ w in ModularGroup.S • (ofUHP ⁻¹' E_S), ‖v n (ofUHP ((g * ModularGroup.S) • w)) - α (g * ModularGroup.S)‖ ^ 2 ∂volume := by
        rw [← Set.image_smul, (measurePreserving_smul ModularGroup.S volume).setIntegral_image_emb
          (measurableEmbedding_const_smul ModularGroup.S)]
        refine setIntegral_congr_fun ((measurableSet_Ioc.prod measurableSet_Ioc).preimage
            (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).measurable) fun z _ => ?_
        have hSS : (g * ModularGroup.S) • (ModularGroup.S • z) = g • z := by
          rw [mul_smul, ← S_inv_smul_eq (ModularGroup.S • z), inv_smul_smul]
        exact congrArg (fun t => ‖v n (ofUHP t) - α (g * ModularGroup.S)‖ ^ 2) hSS.symm
      exact heq.symm
    have hES_pos : 0 < (volume : Measure ℍ).real (ofUHP ⁻¹' E_S) := by
      have ht := setIntegral_uhp_eq_realProd_nonneg (s := E_S) (measurableSet_Ioc.prod measurableSet_Ioc)
        (fun _ hp => lt_trans (show (0:ℝ) < 3/4 by norm_num) hp.2.1) (F := fun _ => (1:ℝ))
        (fun _ => zero_le_one) measurable_const
      rw [setIntegral_const, smul_eq_mul, mul_one] at ht
      rw [ht]
      have hI : IntegrableOn (fun p : ℝ × ℝ => (1:ℝ) / p.2 ^ 2) E_S := by
        have hcont : ContinuousOn (fun p : ℝ × ℝ => (1:ℝ) / p.2 ^ 2)
            (Icc (-1 / 5 : ℝ) (1 / 5) ×ˢ Icc (3 / 4 : ℝ) (4 / 5)) :=
          continuousOn_const.div (continuous_snd.continuousOn.pow 2)
            (fun _ hp => pow_ne_zero 2 ((show (0:ℝ) < 3/4 by norm_num).trans_le hp.2.1).ne')
        exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      refine (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun p => div_nonneg zero_le_one (sq_nonneg _)) hI).mpr ?_
      rw [Set.inter_eq_self_of_subset_right (by
        intro p hp
        exact div_ne_zero one_ne_zero (pow_ne_zero 2 ((show (0:ℝ) < 3/4 by norm_num).trans hp.2.1).ne'))]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hES_fin : (volume : Measure ℍ) (ofUHP ⁻¹' E_S) ≠ ⊤ := by
      have := hES_pos; rw [Measure.real] at this; exact (ENNReal.toReal_pos_iff.mp this).2.ne
    have hES_int : ∀ (n : ℕ) (c0 : ℂ), IntegrableOn (fun z => ‖v n (ofUHP (g • z)) - c0‖ ^ 2) (ofUHP ⁻¹' E_S) volume := fun n c0 => by
      exact hbox_int g (-1/5) (1/5) (3/4) (4/5) (by norm_num) n c0
    have h2 : β = α (g * ModularGroup.S) := eq_const_of_L2_tendsto_two hES_pos hES_fin
      (fun n => ⟨hES_int n β, hES_int n (α (g * ModularGroup.S))⟩) hES_uhp1 hES_uhp2
    rw [← h1, h2]
  -- Invariance under S and T makes the limiting constant independent of the tile.
  have hα_const : ∀ g : SL(2, ℤ), α g = α 1 := by
    let K : Subgroup SL(2, ℤ) :=
      { carrier := {k : SL(2, ℤ) | ∀ h : SL(2, ℤ), α (h * k) = α h}
        one_mem' := fun h => by rw [mul_one]
        mul_mem' := fun {a b} ha hb h => by rw [← mul_assoc, hb, ha]
        inv_mem' := fun {a} ha h => by simpa [inv_mul_cancel_right] using (ha (h * a⁻¹)).symm }
    have hgen : (sl2StandardGen : Set SL(2, ℤ)) ⊆ K := by
      intro x hx
      simp only [sl2StandardGen, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hα_T
      · exact K.inv_mem hα_T
      · exact hα_S
      · exact K.inv_mem hα_S
    have htop : K = ⊤ := eq_top_iff.mpr (by rw [← subgroup_closure_sl2StandardGen]; exact (Subgroup.closure_le _).mpr hgen)
    intro g
    have hg : g ∈ K := by rw [htop]; exact Subgroup.mem_top g
    simpa using hg 1
  -- The tiles cover the fundamental domain up to a null set.
  have hu_ae : ∀ᵐ z ∂hypMeas N, u.1 0 z = α 1 := by
    rw [ae_restrict_iff' (measurableSet_fundDom_local N), fundDom]
    have htile : ∀ (c : Quotient (negIdSetoid N)) (H : ℕ),
        ∀ᵐ z ∂volume, z ∈ (tileLift N c) • (ModularGroup.fdo ∩ {w : ℍ | w.im ≤ (H + 2 : ℕ)}) → u.1 0 z = α 1 := by
      intro c H
      let g := tileLift N c
      obtain ⟨β, hβ⟩ := hbox_const g (-1 / 2) (1 / 2) (3 / 4) ((H + 2 : ℕ) : ℝ)
        (by norm_num) (by linarith [show (2 : ℝ) ≤ ((H + 2 : ℕ) : ℝ) by exact_mod_cast Nat.le_add_left 2 H])
        (by norm_num) ⟨{1, ModularGroup.S, ModularGroup.S * ModularGroup.T⁻¹, ModularGroup.S * ModularGroup.T}, cover_main_box _⟩
      have hβ_eq : β = α 1 := by
        rw [← hα_const g]
        exact eq_const_of_L2_tendsto_two (s := Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc 1 2)
          (by simp [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; norm_num)
          (by simp [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top])
          (fun n => ⟨hint_box g _ _ _ _ one_pos n β, hint_box g _ _ _ _ one_pos n (α g)⟩)
          (hsub_tend g (by norm_num) (prod_mono Subset.rfl (Ioc_subset_Ioc (by norm_num)
            (by exact_mod_cast Nat.le_add_left 2 H))) hβ) (hα_tend g)
      rw [hβ_eq] at hβ
      let Tset : Set ℍ := g • (ModularGroup.fdo ∩ {w : ℍ | w.im ≤ ((H + 2 : ℕ) : ℝ)})
      have hT_sub : Tset ⊆ fundDom N := fun _ ⟨w, ⟨hw, _⟩, heq⟩ => Set.mem_iUnion.mpr ⟨c, w, hw, heq⟩
      have hT_meas : MeasurableSet Tset :=
        (ModularGroup.isOpen_fdo.measurableSet.inter (measurableSet_le UpperHalfPlane.continuous_im.measurable measurable_const)).const_smul g
      have hT_int0 : (∫ z in Tset, ‖u.1 0 z - α 1‖ ^ 2 ∂volume) = 0 := by
        refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
        have hvT_tend : Tendsto (fun n => ∫ z in Tset, ‖v n (ofUHP z) - α 1‖ ^ 2 ∂volume) atTop (𝓝 0) := by
          have htrans := hbox_transfer g (a := -1/2) (b := 1/2) (c := 3/4) (d := ((H + 2 : ℕ) : ℝ))
            (by norm_num) (α 1) (ModularGroup.fdo ∩ {w : ℍ | w.im ≤ ((H + 2 : ℕ) : ℝ)})
          have hsub_box : ModularGroup.fdo ∩ {w : ℍ | w.im ≤ ((H + 2 : ℕ) : ℝ)} ⊆
              ofUHP ⁻¹' (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (3 / 4 : ℝ) ((H + 2 : ℕ) : ℝ)) := fun w ⟨hw, hwH⟩ => by
            have hre := abs_lt.mp hw.2
            exact ⟨⟨show -1/2 < w.re by linarith [hre.1], hre.2.le⟩, show 3/4 < w.im by
              nlinarith [ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hw, w.im_pos], hwH⟩
          refine (htrans hsub_box hβ).congr fun n => ?_
          rw [show Tset = (fun w => g • w) '' (ModularGroup.fdo ∩ {w : ℍ | w.im ≤ ((H + 2 : ℕ) : ℝ)}) from
            (Set.image_smul).symm, (measurePreserving_smul g volume).setIntegral_image_emb
            (measurableEmbedding_const_smul g)]
        have htri_tend : ∀ n, (∫ z in Tset, ‖u.1 0 z - α 1‖ ^ 2 ∂volume) ≤
            2 * ‖u.1 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2 + 2 * ∫ z in Tset, ‖v n (ofUHP z) - α 1‖ ^ 2 ∂volume := fun n => by
          have : IsFiniteMeasure (hypMeas N) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
          have hu_int : IntegrableOn (fun z => ‖u.1 0 z - α 1‖ ^ 2) Tset volume :=
            IntegrableOn.mono_set (((Lp.memLp (u.1 0)).sub (memLp_const (α 1))).norm.integrable_sq) hT_sub
          have hdiff_int : IntegrableOn (fun z => ‖u.1 0 z - v n (ofUHP z)‖ ^ 2) Tset volume :=
            IntegrableOn.mono_set (((Lp.memLp (u.1 0)).sub (isTestFn_memLp (hv n)).1).norm.integrable_sq) hT_sub
          have hv_int : IntegrableOn (fun z => ‖v n (ofUHP z) - α 1‖ ^ 2) Tset volume :=
            IntegrableOn.mono_set (((isTestFn_memLp (hv n)).1.sub (memLp_const (α 1))).norm.integrable_sq) hT_sub
          have h1 := setIntegral_mono_on hu_int ((hdiff_int.const_mul 2).add (hv_int.const_mul 2)) hT_meas fun z _ => by
            have htri : ‖u.1 0 z - α 1‖ ≤ ‖u.1 0 z - v n (ofUHP z)‖ + ‖v n (ofUHP z) - α 1‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (u.1 0 z - v n (ofUHP z)) (v n (ofUHP z) - α 1)
            dsimp only [Pi.add_apply]
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖u.1 0 z - v n (ofUHP z)‖ - ‖v n (ofUHP z) - α 1‖),
              norm_nonneg (u.1 0 z - v n (ofUHP z)), norm_nonneg (v n (ofUHP z) - α 1)]
          dsimp only [Pi.add_apply] at h1
          rw [integral_add (hdiff_int.const_mul 2) (hv_int.const_mul 2), integral_const_mul, integral_const_mul] at h1
          have h2 : (∫ z in Tset, ‖u.1 0 z - v n (ofUHP z)‖ ^ 2 ∂volume) ≤
              ‖u.1 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2 := by
            rw [L2_norm_sq_eq_integral]
            have hae : (fun z => ‖u.1 0 z - v n (ofUHP z)‖ ^ 2) =ᵐ[hypMeas N]
                fun z => ‖(u.1 0 - (embedTest N (v n) (hv n)) 0) z‖ ^ 2 := by
              filter_upwards [Lp.coeFn_sub (u.1 0) ((embedTest N (v n) (hv n)) 0),
                MemLp.coeFn_toLp (isTestFn_memLp (hv n)).1] with z h1' h2'
              rw [h1']; change ‖u.1 0 z - v n (ofUHP z)‖ ^ 2 = ‖u.1 0 z - ((isTestFn_memLp (hv n)).1.toLp _) z‖ ^ 2
              rw [h2']
            have hcongr : (∫ z in Tset, ‖u.1 0 z - v n (ofUHP z)‖ ^ 2 ∂volume) =
                ∫ z in Tset, ‖(u.1 0 - (embedTest N (v n) (hv n)) 0) z‖ ^ 2 ∂volume :=
              setIntegral_congr_ae hT_meas (by
                have := ae_restrict_of_ae_restrict_of_subset hT_sub hae
                rw [ae_restrict_iff' hT_meas] at this; exact this)
            rw [hcongr]
            exact setIntegral_mono_set (Lp.memLp (u.1 0 - (embedTest N (v n) (hv n)) 0)).norm.integrable_sq
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hT_sub)
          linarith
        exact ge_of_tendsto (by
          have ht1 : Tendsto (fun n => ‖u.1 0 - (embedTest N (v n) (hv n)) 0‖ ^ 2) atTop (𝓝 0) := by
            simpa [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tend).pow 2
          simpa using (ht1.const_mul 2).add (hvT_tend.const_mul 2)) (Filter.Eventually.of_forall htri_tend)
      have : IsFiniteMeasure (hypMeas N) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
      have hu_int : IntegrableOn (fun z => ‖u.1 0 z - α 1‖ ^ 2) Tset volume :=
        IntegrableOn.mono_set (((Lp.memLp (u.1 0)).sub (memLp_const (α 1))).norm.integrable_sq) hT_sub
      have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hu_int).mp hT_int0
      rw [Filter.EventuallyEq, ae_restrict_iff' hT_meas] at hzero
      filter_upwards [hzero] with z hz hzin
      have hs : ‖u.1 0 z - α 1‖ ^ 2 = 0 := hz hzin
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
    have hall_c : ∀ c : Quotient (negIdSetoid N), ∀ᵐ z ∂volume, z ∈ (tileLift N c) • ModularGroup.fdo → u.1 0 z = α 1 := fun c => by
      filter_upwards [ae_all_iff.mpr (htile c)] with z hz ⟨w, hw, heq⟩
      exact hz ⌈w.im⌉₊ ⟨w, ⟨hw, le_trans (Nat.le_ceil w.im) (by exact_mod_cast Nat.le_add_right _ 2)⟩, heq⟩
    filter_upwards [ae_all_iff.mpr hall_c] with z hz hzin
    rcases Set.mem_iUnion.mp hzin with ⟨c, hc⟩
    exact hz c hc
  -- The constant has mean zero, contradicting the unit L² norm.
  have : IsFiniteMeasure (hypMeas N) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
  have hmean_u : (∫ z in fundDom N, u.1 0 z ∂volume) = 0 := by
    have htend : Tendsto (fun n => ∫ z in fundDom N, (embedTest N (v n) (hv n)) 0 z ∂volume) atTop
        (𝓝 (∫ z in fundDom N, u.1 0 z ∂volume)) := by
      let e : Lp ℂ 2 (hypMeas N) :=
        indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (hypMeas N) univ) 1
      have he (f : Lp ℂ 2 (hypMeas N)) : ⟪e, f⟫_ℂ = ∫ z in fundDom N, f z ∂volume := by
        rw [show e = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (hypMeas N) univ) (1 : ℂ) from rfl,
          MeasureTheory.L2.inner_indicatorConstLp_one, setIntegral_univ]
      simp_rw [← he]
      exact tendsto_const_nhds.inner hL2_tend
    have h0 : ∀ n, (∫ z in fundDom N, (embedTest N (v n) (hv n)) 0 z ∂volume) = 0 := fun n => by
      rw [← (hv n).2.2.2]
      refine setIntegral_congr_ae (measurableSet_fundDom_local N) ?_
      rw [← ae_restrict_iff' (measurableSet_fundDom_local N)]
      filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (hv n)).1] with z hz
      change ((isTestFn_memLp (hv n)).1.toLp _) z = _; rw [hz]
    simp_rw [h0] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hα0 : α 1 = 0 := by
    have heq : (∫ z in fundDom N, u.1 0 z ∂volume) = (((volume : Measure ℍ).real (fundDom N) : ℝ) : ℂ) * α 1 := by
      have hae : ⇑(u.1 0) =ᵐ[hypMeas N] fun _ => α 1 := hu_ae
      rw [integral_congr_ae hae]
      exact (setIntegral_const (s := fundDom N) (μ := volume) (α 1)).trans Complex.real_smul
    rw [heq] at hmean_u
    have hμ0_ne : (((volume : Measure ℍ).real (fundDom N) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos (volume_fundDom_pos N).ne' (volume_fundDom_lt_top N).ne).ne'
    exact (mul_eq_zero.mp hmean_u).resolve_left hμ0_ne
  have hz : u.1 0 = 0 := by
    apply Lp.ext
    filter_upwards [hu_ae, Lp.coeFn_zero ℂ 2 (hypMeas N)] with z hz h0
    rw [hz, hα0, h0]
    rfl
  rw [gramM_re_eq_norm_sq, hz, norm_zero] at hu1
  norm_num at hu1

end

end Kontorovich.ApollonianLocalGlobal
