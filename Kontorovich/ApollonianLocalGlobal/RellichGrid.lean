module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase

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

/-! ### 1. Diagonal Subsequence & Weak Sequential Compactness in Complex Hilbert Spaces -/

private lemma exists_diag_subseq {f : ℕ → ℕ → ℂ} {C : ℕ → ℝ}
    (hC : ∀ m k, ‖f m k‖ ≤ C m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, ∃ c : ℂ, Tendsto (fun k => f m (φ k)) atTop (𝓝 c) := by
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ c : ℂ, Tendsto (fun k => f m (ψ (χ k))) atTop (𝓝 c) := by
    intro m ψ _
    have hmem : ∀ k, f m (ψ k) ∈ Metric.closedBall (0 : ℂ) (C m) := fun k => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC m (ψ k)
    obtain ⟨c, -, χ, hχ, ht⟩ := (isCompact_closedBall (0 : ℂ) (C m)).tendsto_subseq hmem
    exact ⟨χ, hχ, c, ht⟩
  let seq : ℕ → { ψ : ℕ → ℕ // StrictMono ψ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      let χ := (hstep m prev.1 prev.2).choose
      ⟨prev.1 ∘ χ, prev.2.comp (hstep m prev.1 prev.2).choose_spec.1⟩
  have hcomp_tail : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq n).1 = (seq m).1 ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨τ, hτ, hseq⟩ := ih
      let χ := (hstep k (seq k).1 (seq k).2).choose
      have hχ : StrictMono χ := (hstep k (seq k).1 (seq k).2).choose_spec.1
      exact ⟨τ ∘ χ, hτ.comp hχ, by change (seq k).1 ∘ χ = _; rw [hseq]; rfl⟩
  let φ : ℕ → ℕ := fun k => (seq k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    let χ := (hstep k (seq k).1 (seq k).2).choose
    have hχ : StrictMono χ := (hstep k (seq k).1 (seq k).2).choose_spec.1
    change (seq k).1 k < (seq k).1 (χ (k + 1))
    exact (seq k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hχ.id_le (k + 1)))
  refine ⟨φ, hφ_mono, fun m => ?_⟩
  obtain ⟨c, hc⟩ := (hstep m (seq m).1 (seq m).2).choose_spec.2
  refine ⟨c, ?_⟩
  rw [Metric.tendsto_atTop] at hc ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hc ε hε
  refine ⟨max K (m + 1), fun k hk => ?_⟩
  obtain ⟨τ, hτ, hseq⟩ := hcomp_tail (m + 1) k (le_of_max_le_right hk)
  have hφk : φ k = (seq m).1 ((hstep m (seq m).1 (seq m).2).choose (τ k)) := by
    change (seq k).1 k = _; rw [hseq]; rfl
  rw [hφk]
  exact hK (τ k) (le_trans (le_of_max_le_left hk) (hτ.id_le k))

lemma exists_diag_subseq_countable {ι : Type*} [Countable ι]
    {f : ι → ℕ → ℂ} {C : ι → ℝ} (hC : ∀ i k, ‖f i k‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ c : ℂ, Tendsto (fun k => f i (φ k)) atTop (𝓝 c) := by
  by_cases hne : Nonempty ι
  · obtain ⟨g, hg⟩ := exists_surjective_nat ι
    obtain ⟨φ, hφ, hconv⟩ := exists_diag_subseq (f := fun m k => f (g m) k)
      (C := fun m => C (g m)) (fun m k => hC (g m) k)
    refine ⟨φ, hφ, fun i => ?_⟩
    obtain ⟨m, rfl⟩ := hg i
    exact hconv m
  · refine ⟨id, strictMono_id, fun i => (hne ⟨i⟩).elim⟩

lemma weak_limit_of_diag {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {y : ℕ → H} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k, ‖y k‖ ≤ B)
    (hconv : ∀ m, ∃ c : ℂ, Tendsto (fun k => ⟪y m, y k⟫_ℂ) atTop (𝓝 c)) :
    ∃ u : H, ∀ w : H, Tendsto (fun k => ⟪w, y k⟫_ℂ) atTop (𝓝 ⟪w, u⟫_ℂ) := by
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  let V : Submodule ℂ H := S.topologicalClosure
  have hS_cauchy : ∀ w ∈ S, CauchySeq (fun k => ⟪w, y k⟫_ℂ) := fun w hw => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨m, rfl⟩; obtain ⟨c, hc⟩ := hconv m; exact hc.cauchySeq
    · simpa using tendsto_const_nhds (x := (0 : ℂ)).cauchySeq
    · intro x z _ _ hx hz; simp only [inner_add_left]; exact hx.add hz
    · intro a x _ hx; simp only [inner_smul_left]
      exact (ContinuousLinearMap.mul ℂ ℂ (starRingEnd ℂ a)).uniformContinuous.comp_cauchySeq hx
  have hV_cauchy : ∀ w ∈ V, CauchySeq (fun k => ⟪w, y k⟫_ℂ) := fun w hw => by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨s, hs, hws⟩ := Metric.mem_closure_iff.mp hw (ε / (3 * (B + 1))) (div_pos hε (by positivity))
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hS_cauchy s hs) (ε / 3) (by linarith)
    refine ⟨K, fun m hm n hn => ?_⟩
    have h1 : ‖⟪w - s, y m⟫_ℂ‖ ≤ ‖w - s‖ * B :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _))
    have h2 : ‖⟪w - s, y n⟫_ℂ‖ ≤ ‖w - s‖ * B :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg _))
    have hws' : ‖w - s‖ * B < ε / 3 := by
      have : ‖w - s‖ < ε / (3 * (B + 1)) := by simpa [dist_eq_norm] using hws
      nlinarith [norm_nonneg (w - s), div_mul_cancel₀ ε (show 3 * (B + 1) ≠ 0 by positivity)]
    have hsplit : ⟪w, y m⟫_ℂ - ⟪w, y n⟫_ℂ =
        ⟪w - s, y m⟫_ℂ + (⟪s, y m⟫_ℂ - ⟪s, y n⟫_ℂ) - ⟪w - s, y n⟫_ℂ := by
      simp [inner_sub_left]
    rw [dist_eq_norm, hsplit]
    have hK' : ‖⟪s, y m⟫_ℂ - ⟪s, y n⟫_ℂ‖ < ε / 3 := by simpa [dist_eq_norm] using hK m hm n hn
    linarith [norm_sub_le (⟪w - s, y m⟫_ℂ + (⟪s, y m⟫_ℂ - ⟪s, y n⟫_ℂ)) ⟪w - s, y n⟫_ℂ,
      norm_add_le ⟪w - s, y m⟫_ℂ (⟪s, y m⟫_ℂ - ⟪s, y n⟫_ℂ)]
  have : CompleteSpace V := S.isClosed_topologicalClosure.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have hall : ∀ w : H, ∃ c : ℂ, Tendsto (fun k => ⟪w, y k⟫_ℂ) atTop (𝓝 c) := fun w => by
    let v₁ : H := (V.orthogonalProjectionOnto w : H)
    let v₂ : H := w - v₁
    have hv₂ : v₂ ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal w
    obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (hV_cauchy v₁ (V.orthogonalProjectionOnto w).2)
    refine ⟨c, hc.congr fun k => ?_⟩
    have hyk : y k ∈ V := Submodule.le_topologicalClosure S (Submodule.subset_span ⟨k, rfl⟩)
    have h0 : ⟪v₂, y k⟫_ℂ = 0 := by rw [← inner_conj_symm, hv₂ (y k) hyk, map_zero]
    conv_rhs => rw [(add_sub_cancel v₁ w).symm, inner_add_left, h0, add_zero]
  let L : H → ℂ := fun w => star (hall w).choose
  have hLtend : ∀ w : H, Tendsto (fun k => ⟪y k, w⟫_ℂ) atTop (𝓝 (L w)) := fun w => by
    have h := (Complex.continuous_conj.tendsto _).comp (hall w).choose_spec
    simpa [Function.comp_def, L, inner_conj_symm] using h
  have hL_add : ∀ w₁ w₂, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ =>
    tendsto_nhds_unique (hLtend (w₁ + w₂)) (by simpa [inner_add_right] using (hLtend w₁).add (hLtend w₂))
  have hL_smul : ∀ (a : ℂ) (w : H), L (a • w) = a * L w := fun a w =>
    tendsto_nhds_unique (hLtend (a • w)) (by simpa [inner_smul_right] using (hLtend w).const_mul a)
  have hL_bd : ∀ w : H, ‖L w‖ ≤ B * ‖w‖ := fun w =>
    le_of_tendsto (hLtend w).norm (Filter.Eventually.of_forall fun k =>
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg w)))
  let φL : H →L[ℂ] ℂ := LinearMap.mkContinuous ⟨⟨L, hL_add⟩, hL_smul⟩ B hL_bd
  let u : H := (InnerProductSpace.toDual ℂ H).symm φL
  refine ⟨u, fun w => ?_⟩
  have huw : ⟪w, u⟫_ℂ = star (L w) := by
    rw [← inner_conj_symm]; change star (⟪u, w⟫_ℂ) = star (L w); simp [u, φL]
  rw [huw]
  have h := (Complex.continuous_conj.tendsto _).comp (hLtend w)
  simpa [Function.comp_def, inner_conj_symm] using h

lemma norm_sq_le_of_weak_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {y : ℕ → H} {u : H} {L : ℝ}
    (hweak : ∀ w : H, Tendsto (fun k => ⟪w, y k⟫_ℂ) atTop (𝓝 ⟪w, u⟫_ℂ))
    (hlim : Tendsto (fun k => ‖y k‖ ^ 2) atTop (𝓝 L)) :
    ‖u‖ ^ 2 ≤ L := by
  have hre : Tendsto (fun k => (⟪u, y k⟫_ℂ).re) atTop (𝓝 (‖u‖ ^ 2)) := by
    simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, pow_two] using
      (Complex.continuous_re.tendsto _).comp (hweak u)
  have hdiff := (hlim.sub (hre.const_mul 2)).add (tendsto_const_nhds (x := ‖u‖ ^ 2))
  have hnn : ∀ k, 0 ≤ ‖y k‖ ^ 2 - 2 * (⟪u, y k⟫_ℂ).re + ‖u‖ ^ 2 := fun k => by
    have := norm_sub_sq (𝕜 := ℂ) (y k) u
    simp only [RCLike.re_to_complex] at this
    have hsym : (⟪y k, u⟫_ℂ).re = (⟪u, y k⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    linarith [sq_nonneg ‖y k - u‖]
  linarith [ge_of_tendsto' hdiff hnn]

lemma gramM_eq_one_of_weak_and_cauchy {N : ℕ} [NeZero N]
    {y : ℕ → SobH N} {u : SobH N}
    (hweak : ∀ w : SobH N, Tendsto (fun k => ⟪w, y k⟫_ℂ) atTop (𝓝 ⟪w, u⟫_ℂ))
    (h1 : ∀ k, (⟪y k, gramM N (y k)⟫_ℂ).re = 1)
    (hcauchy : CauchySeq (fun k => (y k).1 0)) :
    (⟪u, gramM N u⟫_ℂ).re = 1 := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hg_norm : ‖g‖ ^ 2 = 1 := by
    have hnt : Tendsto (fun k => ‖(y k).1 0‖ ^ 2) atTop (𝓝 (‖g‖ ^ 2)) := hg.norm.pow 2
    have hconst : (fun k => ‖(y k).1 0‖ ^ 2) = fun _ => (1 : ℝ) := by
      ext k; rw [← gramM_re_eq_norm_sq, h1 k]
    rw [hconst] at hnt; exact tendsto_nhds_unique hnt tendsto_const_nhds
  have hpair : ∀ m, ⟪(y m).1 0, u.1 0⟫_ℂ = ⟪(y m).1 0, g⟫_ℂ := fun m =>
    tendsto_nhds_unique
      (by simpa only [← gramM_herm, inner_gramM] using hweak (gramM N (y m)))
      (tendsto_const_nhds.inner hg)
  have hlhs : Tendsto (fun m => ⟪(y m).1 0, u.1 0⟫_ℂ) atTop (𝓝 ⟪u.1 0, u.1 0⟫_ℂ) := by
    have h := (Complex.continuous_conj.tendsto _).comp (hweak (gramM N u))
    simpa only [Function.comp_def, inner_conj_symm, inner_gramM] using h
  have heq : ⟪u.1 0, u.1 0⟫_ℂ = ⟪g, g⟫_ℂ :=
    tendsto_nhds_unique hlhs ((hg.inner tendsto_const_nhds).congr fun m => (hpair m).symm)
  rw [gramM_re_eq_norm_sq, ← hg_norm]
  simpa [inner_self_eq_norm_sq_to_K, pow_two] using congrArg Complex.re heq

/-! ### 2. Elementary `1`-Cell and `M × M`-Grid Poincaré Inequalities on Rectangles -/

private lemma cauchy_schwarz_interval {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Icc a b)) :
    ‖∫ t in a..b, g t‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖g t‖ ^ 2 := by
  have hint1 : IntervalIntegrable (fun t => ‖g t‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hg.norm.integrableOn_compact isCompact_Icc)
  have hint2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg.norm.pow 2).integrableOn_compact isCompact_Icc)
  refine (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hab) 2).trans ?_
  by_cases hba : b - a = 0
  · have : a = b := by linarith
    subst this; simp
  · have hpos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm hba)
    let c : ℝ := (∫ t in a..b, ‖g t‖) / (b - a)
    have hnn : 0 ≤ ∫ t in a..b, (‖g t‖ - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    have hexp : (∫ t in a..b, (‖g t‖ - c) ^ 2) =
        (∫ t in a..b, ‖g t‖ ^ 2) - 2 * c * (∫ t in a..b, ‖g t‖) + c ^ 2 * (b - a) := by
      have hsub : (fun t => (‖g t‖ - c) ^ 2) = fun t => ‖g t‖ ^ 2 - (2 * c) * ‖g t‖ + c ^ 2 := by
        ext t; ring
      rw [hsub, intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hexp] at hnn
    nlinarith [mul_nonneg hnn hpos.le, div_mul_cancel₀ (∫ t in a..b, ‖g t‖) hpos.ne']

lemma jensen_setIntegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs_fin : μ s ≠ ⊤) {g : α → ℂ} (hg : IntegrableOn g s μ)
    (hg2 : IntegrableOn (fun x => ‖g x‖ ^ 2) s μ) :
    ‖∫ x in s, g x ∂μ‖ ^ 2 ≤ μ.real s * ∫ x in s, ‖g x‖ ^ 2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans ?_
  by_cases h0 : μ.real s = 0
  · have hμ0 : μ s = 0 := ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right hs_fin
    simp [Measure.restrict_eq_zero.mpr hμ0]
  · have hpos : 0 < μ.real s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
    let c : ℝ := (∫ x in s, ‖g x‖ ∂μ) / μ.real s
    have hnn : 0 ≤ ∫ x in s, (‖g x‖ - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h1 : IntegrableOn (fun x => ‖g x‖ ^ 2 - (2 * c) * ‖g x‖) s μ :=
      hg2.sub (hg.norm.const_mul (2 * c))
    have hexp : (∫ x in s, (‖g x‖ - c) ^ 2 ∂μ) =
        (∫ x in s, ‖g x‖ ^ 2 ∂μ) - 2 * c * (∫ x in s, ‖g x‖ ∂μ) + c ^ 2 * μ.real s := by
      have hfun : (fun x => (‖g x‖ - c) ^ 2) = fun x => (‖g x‖ ^ 2 - (2 * c) * ‖g x‖) + c ^ 2 := by
        ext x; ring
      rw [hfun, integral_add h1 (integrableOn_const hs_fin),
        integral_sub hg2 (hg.norm.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul]; ring
    rw [hexp] at hnn
    nlinarith [mul_nonneg hnn hpos.le, div_mul_cancel₀ (∫ x in s, ‖g x‖ ∂μ) hpos.ne']

private lemma interval_sq_le_big {a b u v : ℝ} (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Icc a b)) :
    ‖∫ t in u..v, g t‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖g t‖ ^ 2 := by
  have hint_ab : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ((hg.norm.pow 2).integrableOn_compact isCompact_Icc)
  rcases le_total u v with huv | huv
  · refine (cauchy_schwarz_interval huv (hg.mono (Icc_subset_Icc hu.1 hv.2))).trans ?_
    refine mul_le_mul (by linarith [hv.2, hu.1]) ?_
      (intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _) (sub_nonneg.mpr hab)
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_ab)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => Ioc_subset_Ioc hu.1 hv.2 ht)
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (cauchy_schwarz_interval huv (hg.mono (Icc_subset_Icc hv.1 hu.2))).trans ?_
    refine mul_le_mul (by linarith [hu.2, hv.1]) ?_
      (intervalIntegral.integral_nonneg huv fun _ _ => sq_nonneg _) (sub_nonneg.mpr hab)
    rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_ab)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ ht => Ioc_subset_Ioc hv.1 hu.2 ht)

private lemma poincare_pt_diff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 < c)
    {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet)
    {x x' y y' : ℝ} (hx : x ∈ Icc a b) (hx' : x' ∈ Icc a b)
    (hy : y ∈ Icc c d) (hy' : y' ∈ Icc c d) :
    ‖f (x, y) - f (x', y')‖ ^ 2 ≤
      2 * (b - a) * (∫ t in a..b, ‖partialX f (t, y)‖ ^ 2) +
      2 * (d - c) * (∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) := by
  have hopen : IsOpen upperHalfPlaneSet := isOpen_lt continuous_const continuous_snd
  have hfd_cont := hf.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hpx_cont : ContinuousOn (fun t => partialX f (t, y)) (Icc a b) :=
    (hfd_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => lt_of_lt_of_le hc hy.1).clm_apply continuousOn_const
  have hpy_cont : ContinuousOn (fun s => partialY f (x', s)) (Icc c d) :=
    (hfd_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s (hs : s ∈ Icc c d) => lt_of_lt_of_le hc hs.1).clm_apply continuousOn_const
  have hftc_x : (∫ t in x'..x, partialX f (t, y)) = f (x, y) - f (x', y) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (t, y)) (fun t _ => ?_)
      (hpx_cont.mono (uIcc_subset_Icc hx' hx)).intervalIntegrable
    exact ((hf.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds (lt_of_lt_of_le hc hy.1))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
  have hftc_y : (∫ s in y'..y, partialY f (x', s)) = f (x', y) - f (x', y') := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (x', s)) (fun s hs => ?_)
      (hpy_cont.mono (uIcc_subset_Icc hy' hy)).intervalIntegrable
    exact ((hf.differentiableOn (by simp)).differentiableAt
      (hopen.mem_nhds (lt_of_lt_of_le hc (uIcc_subset_Icc hy' hy hs).1))).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s x').prodMk (hasDerivAt_id s))
  have hsplit : f (x, y) - f (x', y') =
      (∫ t in x'..x, partialX f (t, y)) + (∫ s in y'..y, partialY f (x', s)) := by
    rw [hftc_x, hftc_y]; ring
  have h2sq : ‖f (x, y) - f (x', y')‖ ^ 2 ≤
      2 * ‖∫ t in x'..x, partialX f (t, y)‖ ^ 2 + 2 * ‖∫ s in y'..y, partialY f (x', s)‖ ^ 2 := by
    rw [hsplit]
    have htri := norm_add_le (∫ t in x'..x, partialX f (t, y)) (∫ s in y'..y, partialY f (x', s))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖∫ t in x'..x, partialX f (t, y)‖ - ‖∫ s in y'..y, partialY f (x', s)‖)]
  linarith [interval_sq_le_big hab hx' hx hpx_cont, interval_sq_le_big hcd hy' hy hpy_cont]

lemma poincare_rect_one {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hc : 0 < c)
    {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet) :
    let Q := Ioc a b ×ˢ Ioc c d
    let A := (b - a) * (d - c)
    let avg : ℂ := ((A⁻¹ : ℝ) : ℂ) * ∫ q in Q, f q
    (∫ p in Q, ‖f p - avg‖ ^ 2) ≤
      2 * ((b - a) ^ 2 + (d - c) ^ 2) *
        ∫ p in Q, (‖partialX f p‖ ^ 2 + ‖partialY f p‖ ^ 2) := by
  intro Q A avg
  have hA_pos : 0 < A := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hQ_meas : MeasurableSet Q := measurableSet_Ioc.prod measurableSet_Ioc
  have hQ_vol : (volume : Measure (ℝ × ℝ)).real Q = A := by
    simp [Q, A, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hab).le,
      ENNReal.toReal_ofReal (sub_pos.mpr hcd).le]
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q ≠ ⊤ := by
    simp [Q, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top]
  have hopen : IsOpen upperHalfPlaneSet := isOpen_lt continuous_const continuous_snd
  have hsub : Icc a b ×ˢ Icc c d ⊆ upperHalfPlaneSet := fun p hp => lt_of_lt_of_le hc hp.2.1
  have hQ_sub : Q ⊆ Icc a b ×ˢ Icc c d := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hf_cont : ContinuousOn f (Icc a b ×ˢ Icc c d) := hf.continuousOn.mono hsub
  have hfd_cont : ContinuousOn (fderiv ℝ f) (Icc a b ×ˢ Icc c d) :=
    (hf.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hsub
  have hpx2_int : IntegrableOn (fun p => ‖partialX f p‖ ^ 2) Q :=
    (((hfd_cont.clm_apply continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hpy2_int : IntegrableOn (fun p => ‖partialY f p‖ ^ 2) Q :=
    (((hfd_cont.clm_apply continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hf_int : IntegrableOn f Q :=
    (hf_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hpy_prod : Integrable (fun p : ℝ × ℝ => ‖partialY f p‖ ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by rwa [Measure.prod_restrict]
  have hpy_2d : IntegrableOn (fun q : ℝ × ℝ => 2 * (d - c) * ∫ s in c..d, ‖partialY f (q.1, s)‖ ^ 2) Q := by
    have hinner : IntegrableOn (fun x' => ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) (Ioc a b) :=
      hpy_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun _ =>
        (intervalIntegral.integral_of_le hcd.le).symm)
    have h2d := hinner.comp_fst (ν := volume.restrict (Ioc c d))
    rw [Measure.prod_restrict] at h2d; exact h2d.const_mul _
  have hpt : ∀ p ∈ Q, ‖f p - avg‖ ^ 2 ≤
      2 * (b - a) * (∫ t in a..b, ‖partialX f (t, p.2)‖ ^ 2) +
      2 * (d - c) / (b - a) * ∫ x' in Ioc a b, ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2 := by
    intro p hp
    have hdiff_eq : f p - avg = ((A⁻¹ : ℝ) : ℂ) * ∫ q in Q, (f p - f q) := by
      rw [integral_sub (integrableOn_const hQ_fin) hf_int, setIntegral_const,
        hQ_vol, Complex.real_smul]; dsimp [avg]
      rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hA_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le), mul_pow]
    have hsub_int : IntegrableOn (fun q => f p - f q) Q := (integrableOn_const hQ_fin).sub hf_int
    have hsub_sq : IntegrableOn (fun q => ‖f p - f q‖ ^ 2) Q :=
      ((((continuousOn_const.sub hf_cont).norm).pow 2).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
    have hjen := jensen_setIntegral_sq hQ_fin hsub_int hsub_sq
    rw [hQ_vol] at hjen
    have hstep1 : A⁻¹ ^ 2 * ‖∫ q in Q, (f p - f q)‖ ^ 2 ≤ A⁻¹ * ∫ q in Q, ‖f p - f q‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hjen (sq_nonneg A⁻¹)
      have h2 : A⁻¹ ^ 2 * (A * ∫ q in Q, ‖f p - f q‖ ^ 2) = A⁻¹ * ∫ q in Q, ‖f p - f q‖ ^ 2 := by
        field_simp [hA_pos.ne']
      linarith
    have hrhs_int : IntegrableOn (fun q : ℝ × ℝ =>
        2 * (b - a) * (∫ t in a..b, ‖partialX f (t, p.2)‖ ^ 2) +
        2 * (d - c) * (∫ s in c..d, ‖partialY f (q.1, s)‖ ^ 2)) Q :=
      (integrableOn_const hQ_fin).add hpy_2d
    have hmono := setIntegral_mono_on hsub_sq hrhs_int hQ_meas
      fun q hq => poincare_pt_diff hab.le hcd.le hc hf (Ioc_subset_Icc_self hp.1)
        (Ioc_subset_Icc_self hq.1) (Ioc_subset_Icc_self hp.2) (Ioc_subset_Icc_self hq.2)
    have hpy_eval : (∫ q in Q, 2 * (d - c) * ∫ s in c..d, ‖partialY f (q.1, s)‖ ^ 2) =
        (d - c) * (2 * (d - c) * ∫ x' in Ioc a b, ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) := by
      rw [show (volume : Measure (ℝ × ℝ)).restrict Q =
          (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) from (Measure.prod_restrict _ _).symm,
        integral_prod _ (by rwa [Measure.prod_restrict])]
      simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hcd).le, integral_const_mul]
    rw [integral_add (integrableOn_const hQ_fin) hpy_2d, setIntegral_const, smul_eq_mul, hQ_vol,
      hpy_eval] at hmono
    refine hstep1.trans ((mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hA_pos.le)).trans_eq ?_)
    dsimp [A]; field_simp [hA_pos.ne', (sub_pos.mpr hab).ne', (sub_pos.mpr hcd).ne']
  have hlhs_int : IntegrableOn (fun p => ‖f p - avg‖ ^ 2) Q :=
    ((((hf_cont.sub continuousOn_const).norm).pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hpx_prod : Integrable (fun p : ℝ × ℝ => ‖partialX f p‖ ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by rwa [Measure.prod_restrict]
  have hpx_2d : IntegrableOn (fun p : ℝ × ℝ => 2 * (b - a) * ∫ t in a..b, ‖partialX f (t, p.2)‖ ^ 2) Q := by
    have hinner : IntegrableOn (fun y => ∫ t in a..b, ‖partialX f (t, y)‖ ^ 2) (Ioc c d) :=
      hpx_prod.integral_prod_right.congr (Filter.Eventually.of_forall fun _ =>
        (intervalIntegral.integral_of_le hab.le).symm)
    have h2d := hinner.comp_snd (μ := volume.restrict (Ioc a b))
    rw [Measure.prod_restrict] at h2d; exact h2d.const_mul _
  have hadd_int : IntegrableOn (fun p : ℝ × ℝ =>
      2 * (b - a) * (∫ t in a..b, ‖partialX f (t, p.2)‖ ^ 2) +
      2 * (d - c) / (b - a) * ∫ x' in Ioc a b, ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) Q :=
    hpx_2d.add (integrableOn_const hQ_fin)
  have hstep_int := setIntegral_mono_on hlhs_int hadd_int hQ_meas hpt
  rw [integral_add hpx_2d (integrableOn_const hQ_fin), setIntegral_const, smul_eq_mul, hQ_vol] at hstep_int
  have hx_eval : (∫ p in Q, 2 * (b - a) * ∫ t in a..b, ‖partialX f (t, p.2)‖ ^ 2) =
      2 * (b - a) ^ 2 * ∫ p in Q, ‖partialX f p‖ ^ 2 := by
    conv_lhs =>
      rw [show (volume : Measure (ℝ × ℝ)).restrict Q =
          (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) from (Measure.prod_restrict _ _).symm,
        integral_prod_symm _ (by rwa [Measure.prod_restrict])]
    simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le, integral_const_mul]
    have heq : (∫ y in Ioc c d, ∫ t in a..b, ‖partialX f (t, y)‖ ^ 2) = ∫ p in Q, ‖partialX f p‖ ^ 2 := by
      conv_rhs =>
        rw [show (volume : Measure (ℝ × ℝ)).restrict Q =
            (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) from (Measure.prod_restrict _ _).symm,
          integral_prod_symm _ hpx_prod]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => intervalIntegral.integral_of_le hab.le
    rw [heq]; ring
  have hy_eval : A * (2 * (d - c) / (b - a) * ∫ x' in Ioc a b, ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) =
      2 * (d - c) ^ 2 * ∫ p in Q, ‖partialY f p‖ ^ 2 := by
    have heq : (∫ x' in Ioc a b, ∫ s in c..d, ‖partialY f (x', s)‖ ^ 2) = ∫ p in Q, ‖partialY f p‖ ^ 2 := by
      rw [show (volume : Measure (ℝ × ℝ)).restrict Q =
          (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) from (Measure.prod_restrict _ _).symm,
        integral_prod _ hpy_prod]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => intervalIntegral.integral_of_le hcd.le
    rw [heq]; dsimp [A]; field_simp [(sub_pos.mpr hab).ne']
  rw [hx_eval, hy_eval] at hstep_int
  rw [integral_add hpx2_int hpy2_int]
  nlinarith [integral_nonneg (f := fun p => ‖partialX f p‖ ^ 2) (μ := volume.restrict Q) fun _ => sq_nonneg _,
    integral_nonneg (f := fun p => ‖partialY f p‖ ^ 2) (μ := volume.restrict Q) fun _ => sq_nonneg _,
    sq_nonneg (b - a), sq_nonneg (d - c)]

def cellAvg (a b c d : ℝ) (M : ℕ) (f : ℝ × ℝ → ℂ) (i j : Fin M) : ℂ :=
  let hx := (b - a) / (M : ℝ)
  let hy := (d - c) / (M : ℝ)
  (((hx * hy)⁻¹ : ℝ) : ℂ) *
    ∫ p in Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) ×ˢ
           Ioc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy), f p

private lemma setIntegral_Ioc_grid {a b : ℝ} (hab : a < b) (M : ℕ) (hM : 0 < M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : IntegrableOn g (Ioc a b)) :
    (∫ x in Ioc a b, g x) =
      ∑ i : Fin M, ∫ x in Ioc (a + (i : ℝ) * ((b - a) / M)) (a + ((i : ℝ) + 1) * ((b - a) / M)), g x := by
  let hx := (b - a) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhx : 0 < hx := div_pos (sub_pos.mpr hab) hMpos
  have hunion : Ioc a b = ⋃ i : Fin M, Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro ⟨hax, hxb⟩
      let idx : ℕ := ⌊(x - a) / hx⌋₊
      have hpos_div : 0 < (x - a) / hx := div_pos (sub_pos.mpr hax) hhx
      have hle_M : (x - a) / hx ≤ (M : ℝ) := by
        rw [div_le_iff₀ hhx]; dsimp [hx]; field_simp [hMpos.ne']; linarith
      by_cases heq : (x - a) / hx = (idx : ℝ)
      · have hidx_pos : 0 < idx := by
          by_contra h0; push Not at h0; rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at heq; linarith
        have hltM : idx - 1 < M := by
          have h1 : (idx : ℝ) ≤ (M : ℝ) := by linarith
          have h2 : idx ≤ M := Nat.cast_le.mp h1
          omega
        refine ⟨⟨idx - 1, hltM⟩, ?_, ?_⟩
        · rw [Nat.cast_sub hidx_pos, Nat.cast_one]; nlinarith [div_mul_cancel₀ (x - a) hhx.ne']
        · rw [show ((idx - 1 : ℕ) : ℝ) + 1 = (idx : ℝ) by rw [Nat.cast_sub hidx_pos, Nat.cast_one]; ring]
          nlinarith [div_mul_cancel₀ (x - a) hhx.ne']
      · have hlt : (idx : ℝ) < (x - a) / hx := lt_of_le_of_ne (Nat.floor_le hpos_div.le) (Ne.symm heq)
        refine ⟨⟨idx, Nat.cast_lt.mp (lt_of_lt_of_le hlt hle_M)⟩,
          by linarith [(lt_div_iff₀ hhx).mp hlt],
          by linarith [(div_le_iff₀ hhx).mp (Nat.lt_floor_add_one ((x - a) / hx)).le]⟩
    · rintro ⟨i, h1, h2⟩
      have hiM : ((i : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)],
        by nlinarith [mul_div_cancel₀ (b - a) hMpos.ne']⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin M =>
      Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx)) := fun i j hne => by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hxi.2, hxj.1]
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith [hxj.2, hxi.1]
  conv_lhs => rw [hunion]
  exact integral_iUnion_fintype (fun _ => measurableSet_Ioc) hdisj
    fun i => hg.mono_set (by rw [hunion]; exact Set.subset_iUnion (fun i : Fin M => Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx)) i)

lemma poincare_rect_grid {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hc : 0 < c)
    (M : ℕ) (hM : 0 < M) {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet) :
    (∫ p in Ioc a b ×ˢ Ioc c d, ‖f p‖ ^ 2) ≤
      4 * (((b - a) / (M : ℝ)) ^ 2 + ((d - c) / (M : ℝ)) ^ 2) *
        (∫ p in Ioc a b ×ˢ Ioc c d, (‖partialX f p‖ ^ 2 + ‖partialY f p‖ ^ 2)) +
      2 * ((b - a) / (M : ℝ) * ((d - c) / (M : ℝ))) *
        ∑ i : Fin M, ∑ j : Fin M, ‖cellAvg a b c d M f i j‖ ^ 2 := by
  let hx := (b - a) / (M : ℝ)
  let hy := (d - c) / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hhx : 0 < hx := div_pos (sub_pos.mpr hab) hMpos
  have hhy : 0 < hy := div_pos (sub_pos.mpr hcd) hMpos
  have hi_sub : ∀ i : Fin M, Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) ⊆ Ioc a b := fun i x hx' => by
    have hiM : ((i : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), hx'.1],
      by nlinarith [mul_div_cancel₀ (b - a) hMpos.ne', hx'.2]⟩
  have hj_sub : ∀ j : Fin M, Ioc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy) ⊆ Ioc c d := fun j y hy' => by
    have hjM : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ), hy'.1],
      by nlinarith [mul_div_cancel₀ (d - c) hMpos.ne', hy'.2]⟩
  have hsum_rect : ∀ (G : ℝ × ℝ → ℝ), IntegrableOn G (Ioc a b ×ˢ Ioc c d) →
      (∫ p in Ioc a b ×ˢ Ioc c d, G p) =
        ∑ i : Fin M, ∑ j : Fin M,
          ∫ p in Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) ×ˢ
                 Ioc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy), G p := fun G hG => by
    have hGprod : Integrable G ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
      rwa [Measure.prod_restrict]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod G hGprod,
      setIntegral_Ioc_grid hab M hM hGprod.integral_prod_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hGi : Integrable G ((volume.restrict (Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx))).prod
        (volume.restrict (Ioc c d))) := by rw [Measure.prod_restrict]; exact hG.mono_set (prod_mono (hi_sub i) Subset.rfl)
    rw [← integral_prod G hGi, integral_prod_symm G hGi,
      setIntegral_Ioc_grid hcd M hM hGi.integral_prod_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hGij : Integrable G ((volume.restrict (Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx))).prod
        (volume.restrict (Ioc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy)))) := by
      rw [Measure.prod_restrict]; exact hG.mono_set (prod_mono (hi_sub i) (hj_sub j))
    rw [← Measure.prod_restrict, integral_prod_symm G hGij]
  have hopen : IsOpen upperHalfPlaneSet := isOpen_lt continuous_const continuous_snd
  have hsub : Icc a b ×ˢ Icc c d ⊆ upperHalfPlaneSet := fun p hp => lt_of_lt_of_le hc hp.2.1
  have hQ_sub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hf_int : IntegrableOn (fun p => ‖f p‖ ^ 2) (Ioc a b ×ˢ Ioc c d) :=
    (((hf.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  have hfd_cont := (hf.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hsub
  have hgrad_int : IntegrableOn (fun p => ‖partialX f p‖ ^ 2 + ‖partialY f p‖ ^ 2)
      (Ioc a b ×ˢ Ioc c d) :=
    ((((hfd_cont.clm_apply continuousOn_const).norm.pow 2).add
      ((hfd_cont.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hQ_sub
  rw [hsum_rect _ hf_int, hsum_rect _ hgrad_int, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  let Q' := Ioc (a + (i : ℝ) * hx) (a + ((i : ℝ) + 1) * hx) ×ˢ
            Ioc (c + (j : ℝ) * hy) (c + ((j : ℝ) + 1) * hy)
  have hba' : (a + ((i : ℝ) + 1) * hx) - (a + (i : ℝ) * hx) = hx := by ring
  have hdc' : (c + ((j : ℝ) + 1) * hy) - (c + (j : ℝ) * hy) = hy := by ring
  have hpoinc := poincare_rect_one (a := a + (i : ℝ) * hx) (b := a + ((i : ℝ) + 1) * hx)
    (c := c + (j : ℝ) * hy) (d := c + ((j : ℝ) + 1) * hy)
    (by linarith) (by linarith) (by nlinarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]) hf
  rw [hba', hdc'] at hpoinc
  have hQ'_fin : (volume : Measure (ℝ × ℝ)) Q' ≠ ⊤ := by
    simp [Q', Measure.volume_eq_prod, Measure.prod_prod, ENNReal.mul_eq_top]
  have hQ'_vol : (volume : Measure (ℝ × ℝ)).real Q' = hx * hy := by
    simp [Q', Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      hba', hdc', ENNReal.toReal_mul, ENNReal.toReal_ofReal hhx.le, ENNReal.toReal_ofReal hhy.le]
  let avg : ℂ := cellAvg a b c d M f i j
  have hdiff_int : IntegrableOn (fun p => ‖f p - avg‖ ^ 2) Q' :=
    ((((hf.continuousOn.mono hsub).sub continuousOn_const).norm.pow 2).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set ((prod_mono (hi_sub i) (hj_sub j)).trans hQ_sub)
  have hpt_le : (∫ p in Q', ‖f p‖ ^ 2) ≤ ∫ p in Q', (2 * ‖f p - avg‖ ^ 2 + 2 * ‖avg‖ ^ 2) := by
    have hrhs_int : IntegrableOn (fun p => 2 * ‖f p - avg‖ ^ 2 + 2 * ‖avg‖ ^ 2) Q' :=
      (hdiff_int.const_mul 2).add (integrableOn_const hQ'_fin)
    refine setIntegral_mono_on (hf_int.mono_set (prod_mono (hi_sub i) (hj_sub j))) hrhs_int
      (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ => ?_
    have htri : ‖f p‖ ≤ ‖f p - avg‖ + ‖avg‖ := by simpa using norm_add_le (f p - avg) avg
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖f p - avg‖ - ‖avg‖)]
  rw [integral_add (hdiff_int.const_mul 2) (integrableOn_const hQ'_fin),
    integral_const_mul, setIntegral_const, smul_eq_mul, hQ'_vol] at hpt_le
  have hpoinc' : (∫ p in Q', ‖f p - avg‖ ^ 2) ≤
      2 * (hx ^ 2 + hy ^ 2) * ∫ p in Q', (‖partialX f p‖ ^ 2 + ‖partialY f p‖ ^ 2) := by
    simpa only [Q', avg, cellAvg] using hpoinc
  change (∫ p in Q', ‖f p‖ ^ 2) ≤
    4 * (hx ^ 2 + hy ^ 2) * (∫ p in Q', (‖partialX f p‖ ^ 2 + ‖partialY f p‖ ^ 2)) +
    2 * (hx * hy) * ‖avg‖ ^ 2
  linarith [hpoinc', hpt_le]

end

end Kontorovich.ApollonianLocalGlobal
