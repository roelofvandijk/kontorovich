module

public import Kontorovich.ApollonianLocalGlobal.GapBaseGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer of expansion to a spectral gap on the congruence covers of the
Apollonian group in Appendix A, following Bourgain–Gamburd–Sarnak and Kim. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped BigOperators Classical ContDiff ENNReal Matrix Topology

/-! ### Section 1: Level-`q` to level-1 unfolding and fibre sums -/

private theorem bkAppendixQuotient_one_subsingleton : Subsingleton (BKAppendixQuotient 1) := by
  constructor; intro a b; apply Subtype.ext; apply Matrix.SpecialLinearGroup.ext; intro i j
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (a.val i j)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (b.val i j)
  rw [← hx, ← hy, Ideal.Quotient.mk_eq_mk_iff_sub_mem, bkGaussianLevelIdeal, Nat.cast_one, Ideal.span_singleton_one]
  trivial

private theorem bkH3StabMult_level_one : bkH3StabMult (bkAppendixH3Subgroup 1) = 2 := by
  have hneg1 : (-1 : BKH3Spin) ∈ bkAppendixH3Subgroup 1 := by
    obtain ⟨u, hu, hu'⟩ := spin_base_center
    exact (show u = -1 from Subtype.ext (hu'.trans (by simp))) ▸ hu
  simp [bkH3StabMult, hneg1]

private theorem bkH3StabMult_le_two (Γ : Subgroup BKH3Spin) : bkH3StabMult Γ ≤ 2 := by
  unfold bkH3StabMult; split_ifs <;> norm_num

private theorem bkH3_measurable_indicator_of_contOn {F : BKH3Coordinates → ℝ}
    (hFc : ContinuousOn F bkH3) : Measurable (bkH3.indicator fun z => ENNReal.ofReal (F z)) := by
  have h1 : Measurable (bkH3.indicator F) := measurable_of_isOpen fun U hU => by
    rw [show bkH3.indicator F ⁻¹' U = (bkH3 ∩ F ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then bkH3ᶜ else ∅) by
      ext z; by_cases hz : z ∈ bkH3 <;> simp [indicator, hz]]
    exact (hFc.isOpen_inter_preimage bkH3_isOpen hU).measurableSet.union
      (by split_ifs; exact bkH3_isOpen.measurableSet.compl; exact MeasurableSet.empty)
  rw [show (bkH3.indicator fun z => ENNReal.ofReal (F z)) = fun z => ENNReal.ofReal (bkH3.indicator F z) by
    funext z; by_cases hz : z ∈ bkH3 <;> simp [indicator, hz]]
  exact ENNReal.measurable_ofReal.comp h1

private theorem bkH3_integrableOn_of_lintegral {S : Set BKH3Coordinates} (hSm : MeasurableSet S)
    {F : BKH3Coordinates → ℝ} (hFc : ContinuousOn F S) (hFnn : ∀ z ∈ S, 0 ≤ F z)
    (hfin : (∫⁻ z in S, ENNReal.ofReal (F z)) < ⊤) : IntegrableOn F S := by
  refine ⟨hFc.aestronglyMeasurable hSm, (hasFiniteIntegral_iff_norm F).mpr ?_⟩
  rwa [setLIntegral_congr_fun hSm fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z hz)]]

private theorem bkH3_lintegral_lt_top_of_integrable {S : Set BKH3Coordinates} (hSm : MeasurableSet S)
    {F : BKH3Coordinates → ℝ} (hFnn : ∀ z ∈ S, 0 ≤ F z) (hInt : IntegrableOn F S) :
    (∫⁻ z in S, ENNReal.ofReal (F z)) < ⊤ := by
  have h := (hasFiniteIntegral_iff_norm F).mp hInt.2
  rwa [setLIntegral_congr_fun hSm fun z hz => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn z hz)]] at h

private theorem bkH3_integrableOn_div_mono {S : Set BKH3Coordinates} (hSm : MeasurableSet S) (hSsub : S ⊆ bkH3)
    {A B : BKH3Coordinates → ℝ} (hAc : ContinuousOn A bkH3) (hAnn : ∀ z ∈ bkH3, 0 ≤ A z)
    (hle : ∀ z ∈ bkH3, A z ≤ B z) (hBint : IntegrableOn (fun z => B z / z.2 ^ 3) S) :
    IntegrableOn (fun z => A z / z.2 ^ 3) S :=
  hBint.mono' (((hAc.mono hSsub).div (continuous_snd.pow 3).continuousOn
      fun _ hz => pow_ne_zero 3 (ne_of_gt (hSsub hz))).aestronglyMeasurable hSm)
    (by filter_upwards [ae_restrict_mem hSm] with z hz
        have hzb := hSsub hz
        rw [Real.norm_of_nonneg (div_nonneg (hAnn z hzb) (pow_pos hzb 3).le)]
        exact div_le_div_of_nonneg_right (hle z hzb) (pow_pos hzb 3).le)

private theorem bkCosetRep_translate_ennreal {q : ℕ} [NeZero q] {G : BKH3Coordinates → ℝ≥0∞}
    (hGinv : ∀ (k : bkAppendixH3Subgroup q) (z : BKH3Coordinates), z ∈ bkH3 → G (bkH3Act k.val z) = G z)
    (γ : bkAppendixH3Subgroup 1) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val (bkH3Act γ.val z))) =
      ∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z) := by
  obtain ⟨a, ha, hae⟩ := (SetLike.ext_iff.mp spin_level_one γ.val).mp γ.property
  let ρ := (bkAppendixReduction q).subgroupMap bkAppendixGroup; let y : BKAppendixQuotient q := ρ ⟨a, ha⟩
  have hterm (x : BKAppendixQuotient q) :
      G (bkH3Act (bkCosetRep q x).val (bkH3Act γ.val z)) = G (bkH3Act (bkCosetRep q (x * y)).val z) := by
    let b := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
    let c := Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup (x * y))
    have hb : ρ b = x := Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)
    have hc : ρ c = x * y := Classical.choose_spec ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup (x * y))
    have hk : bkAppendixSpinEmbedding (b.val * a * c.val⁻¹) ∈ bkAppendixH3Subgroup q := by
      refine ⟨b.val * a * c.val⁻¹, ⟨bkAppendixGroup.mul_mem (bkAppendixGroup.mul_mem b.property ha)
        (bkAppendixGroup.inv_mem c.property), ?_⟩, rfl⟩
      change bkAppendixReduction q (b.val * a * c.val⁻¹) = 1
      have hbc : bkAppendixReduction q (b.val * a) = bkAppendixReduction q c.val :=
        congrArg Subtype.val (show ρ (b * ⟨a, ha⟩) = ρ c by rw [map_mul, hb, hc])
      rw [map_mul, hbc, map_inv, mul_inv_cancel]
    have hact := hGinv ⟨_, hk⟩ (bkH3Act (bkCosetRep q (x * y)).val z) (bkH3Act_mem _ hz)
    change G (bkH3Act (bkAppendixSpinEmbedding (b.val * a * c.val⁻¹))
      (bkH3Act (bkAppendixSpinEmbedding c.val) z)) = G (bkH3Act (bkCosetRep q (x * y)).val z) at hact
    rwa [← bkH3Act_mul _ _ hz, ← map_mul, inv_mul_cancel_right, map_mul, bkH3Act_mul _ _ hz, hae] at hact
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulRight y) (fun x => G (bkH3Act (bkCosetRep q x).val z))

private theorem bkAppendixFibre_sum_invariant {q : ℕ} [NeZero q]
    {H : BKH3Coordinates → ℝ} (hHinv : bkH3Invariant (bkAppendixH3Subgroup q) H) :
    bkH3Invariant (bkAppendixH3Subgroup 1) (fun z => ∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) := by
  intro γ z hz; obtain ⟨a, ha, hae⟩ := (SetLike.ext_iff.mp spin_level_one γ.val).mp γ.property
  rw [← hae]; simp_rw [bkAppendixFibre_translate q H hHinv hz ⟨a, ha⟩]
  exact Equiv.sum_comp (Equiv.mulRight ((bkAppendixReduction q).subgroupMap bkAppendixGroup ⟨a, ha⟩)) (fun x => bkAppendixFibre q H z x)

private theorem bkH3_level_q_unfold_D1_lintegral (q : ℕ) [NeZero q]
    {D₁ D : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D) {G : BKH3Coordinates → ℝ≥0∞} (hGm : Measurable G)
    (hGinv : ∀ (k : bkAppendixH3Subgroup q) (z : BKH3Coordinates), z ∈ bkH3 → G (bkH3Act k.val z) = G z) :
    (2 : ℝ≥0∞) * (∫⁻ z in D, G z * ENNReal.ofReal (1 / z.2 ^ 3)) =
      (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) *
        ∫⁻ z in D₁, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3) := by
  let H (z : BKH3Coordinates) : ℝ≥0∞ := ∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)
  have hHm : Measurable H := Finset.measurable_sum Finset.univ fun x _ => hGm.comp (measurable_bkH3Act _)
  have hHinv : ∀ (k : bkAppendixH3Subgroup 1) (z : BKH3Coordinates), z ∈ bkH3 → H (bkH3Act k.val z) = H z :=
    fun k z hz => bkCosetRep_translate_ennreal hGinv k hz
  have hq := bkH3_level_q_unfold_chamber q hD hGm hGinv
  have h1 := bkH3_level_q_unfold_chamber 1 hD₁ hHm hHinv
  rw [bkH3StabMult_level_one, Nat.cast_ofNat] at h1
  have hDOm : MeasurableSet bkH3DoubledOpen := by
    rw [bkH3DoubledOpen, Set.ofPred_and]; refine bkH3_isOpen.measurableSet.inter (by
      simp only [Set.ofPred_forall]; exact chamberFaces.measurableSet_biInter fun N _ =>
        measurableSet_lt (by simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h3Chart]; fun_prop) measurable_const)
  have hsum1 : (∫⁻ z in bkH3DoubledOpen, (∑ x : BKAppendixQuotient 1, H (bkH3Act (bkCosetRep 1 x).val z)) *
      ENNReal.ofReal (1 / z.2 ^ 3)) = ∫⁻ z in bkH3DoubledOpen, H z * ENNReal.ofReal (1 / z.2 ^ 3) :=
    setLIntegral_congr_fun hDOm fun z hz => by
      have _ : Subsingleton (BKAppendixQuotient 1) := bkAppendixQuotient_one_subsingleton
      rw [show (Finset.univ : Finset (BKAppendixQuotient 1)) = {1} by ext x; simp [Subsingleton.elim x 1],
        Finset.sum_singleton, hHinv (bkCosetRep 1 1) z hz.1]
  rw [hsum1] at h1
  rw [(ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp h1]; exact hq

private theorem bkH3_level_q_unfold_D1_nonneg (q : ℕ) [NeZero q]
    {D₁ D : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {H : BKH3Coordinates → ℝ} (hHc : ContinuousOn H bkH3) (hHnn : ∀ z ∈ bkH3, 0 ≤ H z)
    (hHinv : bkH3Invariant (bkAppendixH3Subgroup q) H) :
    (IntegrableOn (fun z => H z / z.2 ^ 3) D ↔
      IntegrableOn (fun z => (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) / z.2 ^ 3) D₁) ∧
      2 * (∫ z in D, H z / z.2 ^ 3) = (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) *
        ∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) / z.2 ^ 3 := by
  let G := bkH3.indicator fun z => ENNReal.ofReal (H z)
  have hunf := bkH3_level_q_unfold_D1_lintegral q hD₁ hD (bkH3_measurable_indicator_of_contOn hHc)
    (fun k z hz => by simp [hz, bkH3Act_mem k.val hz, hHinv k z hz])
  let S (z : BKH3Coordinates) : ℝ := ∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x
  have hSc : ContinuousOn S bkH3 := continuousOn_finsetSum _ fun x _ =>
    hHc.comp (bkH3Act_contDiffOn _).continuousOn fun _ hz => bkH3Act_mem _ hz
  have hSnn : ∀ z ∈ bkH3, 0 ≤ S z := fun z hz => Finset.sum_nonneg fun x _ => hHnn _ (bkH3Act_mem _ hz)
  have hLHS : (∫⁻ z in D, ENNReal.ofReal (H z / z.2 ^ 3)) = ∫⁻ z in D, G z * ENNReal.ofReal (1 / z.2 ^ 3) :=
    setLIntegral_congr_fun hD.1 fun z hz => by dsimp only [G]; rw [indicator_of_mem (hD.2.1 hz), ← ENNReal.ofReal_mul (hHnn z (hD.2.1 hz)), mul_one_div]
  have hRHS : (∫⁻ z in D₁, ENNReal.ofReal (S z / z.2 ^ 3)) =
      ∫⁻ z in D₁, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3) :=
    setLIntegral_congr_fun hD₁.1 fun z hz => by
      have hzb := hD₁.2.1 hz; rw [← mul_one_div, ENNReal.ofReal_mul (hSnn z hzb)]
      dsimp only [S]; rw [ENNReal.ofReal_sum_of_nonneg (f := fun x => bkAppendixFibre q H z x) fun x _ => hHnn _ (bkH3Act_mem _ hzb)]
      congr 1; exact Finset.sum_congr rfl fun x _ => by dsimp only [G]; rw [indicator_of_mem (bkH3Act_mem _ hzb)]; rfl
  rw [← hLHS, ← hRHS] at hunf
  have hHD_c : ContinuousOn (fun z => H z / z.2 ^ 3) D :=
    (hHc.mono hD.2.1).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt (hD.2.1 hz))
  have hSD1_c : ContinuousOn (fun z => S z / z.2 ^ 3) D₁ :=
    (hSc.mono hD₁.2.1).div (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt (hD₁.2.1 hz))
  have hHD_nn : ∀ z ∈ D, 0 ≤ H z / z.2 ^ 3 := fun z hz => div_nonneg (hHnn z (hD.2.1 hz)) (pow_pos (hD.2.1 hz) 3).le
  have hSD1_nn : ∀ z ∈ D₁, 0 ≤ S z / z.2 ^ 3 := fun z hz => div_nonneg (hSnn z (hD₁.2.1 hz)) (pow_pos (hD₁.2.1 hz) 3).le
  have hsne : (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (bkH3StabMult_pos _).ne'
  refine ⟨⟨fun h => bkH3_integrableOn_of_lintegral hD₁.1 hSD1_c hSD1_nn (by
        have hlt := ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤) (bkH3_lintegral_lt_top_of_integrable hD.1 hHD_nn h)
        rw [hunf] at hlt; by_contra htop
        have heq : (∫⁻ z in D₁, ENNReal.ofReal (S z / z.2 ^ 3)) = ⊤ := top_le_iff.mp (le_of_not_gt htop)
        rw [heq, ENNReal.mul_top hsne] at hlt; exact lt_irrefl _ hlt),
      fun h => bkH3_integrableOn_of_lintegral hD.1 hHD_c hHD_nn (by
        have hlt := ENNReal.mul_lt_top (ENNReal.natCast_lt_top (bkH3StabMult (bkAppendixH3Subgroup q)))
          (bkH3_lintegral_lt_top_of_integrable hD₁.1 hSD1_nn h)
        change (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) * (∫⁻ z in D₁, ENNReal.ofReal (S z / z.2 ^ 3)) < ⊤ at hlt
        rw [← hunf] at hlt; by_contra htop
        have heq : (∫⁻ z in D, ENNReal.ofReal (H z / z.2 ^ 3)) = ⊤ := top_le_iff.mp (le_of_not_gt htop)
        rw [heq, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)] at hlt; exact lt_irrefl _ hlt)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hD.1] with z hz; exact hHD_nn z hz) (hHD_c.aestronglyMeasurable hD.1),
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hD₁.1] with z hz; exact hSD1_nn z hz) (hSD1_c.aestronglyMeasurable hD₁.1),
      ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, hunf]

/-! ### Section 2: Fibre averaging and exact orthogonal decomposition in `L²` and energy -/

def bkFibreAvg (q : ℕ) [NeZero q] (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  (∑ x : BKAppendixQuotient q, bkAppendixFibre q f z x) / (Fintype.card (BKAppendixQuotient q) : ℝ)

def bkFibrePerp (q : ℕ) [NeZero q] (f : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ :=
  f z - bkFibreAvg q f z

private theorem bkFibre_contDiffOn {q : ℕ} (f : BKH3Coordinates → ℝ) (hf : ContDiffOn ℝ ∞ f bkH3) (x : BKAppendixQuotient q) :
    ContDiffOn ℝ ∞ (fun w => bkAppendixFibre q f w x) bkH3 :=
  hf.comp (bkH3Act_contDiffOn (bkCosetRep q x).val) fun _ hw => bkH3Act_mem _ hw

theorem bkFibreAvg_smooth_inv {q : ℕ} [NeZero q] {f : BKH3Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f) :
    ContDiffOn ℝ ∞ (bkFibreAvg q f) bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup 1) (bkFibreAvg q f) :=
  ⟨(ContDiffOn.sum fun x _ => bkFibre_contDiffOn f hf x).div_const _,
   fun γ z hz => by unfold bkFibreAvg; congr 1; exact bkAppendixFibre_sum_invariant hfInv γ z hz⟩

theorem bkFibrePerp_props {q : ℕ} [NeZero q] {f : BKH3Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f) :
    ContDiffOn ℝ ∞ (bkFibrePerp q f) bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) (bkFibrePerp q f) ∧
      (∀ z ∈ bkH3, (∑ x : BKAppendixQuotient q, bkAppendixFibre q (bkFibrePerp q f) z x) = 0) := by
  obtain ⟨havg_cd, havg_inv⟩ := bkFibreAvg_smooth_inv hf hfInv
  refine ⟨hf.sub havg_cd, fun k z hz => by unfold bkFibrePerp; rw [hfInv k z hz, havg_inv ⟨k.val, h3Level_le q k.property⟩ z hz],
    fun z hz => ?_⟩
  have hterm (x : BKAppendixQuotient q) : bkAppendixFibre q (bkFibrePerp q f) z x = bkAppendixFibre q f z x - bkFibreAvg q f z := by
    change f (bkH3Act (bkCosetRep q x).val z) - bkFibreAvg q f (bkH3Act (bkCosetRep q x).val z) = _
    rw [havg_inv (bkCosetRep q x) z hz]; rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (BKAppendixQuotient q) : ℝ) ≠ 0 := by positivity
  unfold bkFibreAvg; field_simp [hcard]; ring

private theorem finset_pythagoras_mean {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    let m := (∑ x, v x) / (Fintype.card ι : ℝ)
    (∑ x, v x ^ 2) = (Fintype.card ι : ℝ) * m ^ 2 + ∑ x, (v x - m) ^ 2 := by
  intro m; have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have h1 : (∑ x, (v x - m) ^ 2) = (∑ x, v x ^ 2) - 2 * m * (∑ x, v x) + (Fintype.card ι : ℝ) * m ^ 2 := by
    rw [Finset.sum_congr rfl fun _ _ => show (v _ - m) ^ 2 = v _ ^ 2 - 2 * m * v _ + m ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : (∑ x, v x) = (Fintype.card ι : ℝ) * m := by dsimp [m]; field_simp [hc]
  rw [h1, hsum]; ring

private theorem bkH3GradSq_cont_inv {q : ℕ} {f : BKH3Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f) :
    ContinuousOn (bkH3GradSq f) bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) (bkH3GradSq f) := by
  refine ⟨(continuous_snd.pow 2).continuousOn.mul
      (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j hf).continuousOn).pow 2), fun g z hz => ?_⟩
  rw [← bkH3GradSq_comp_act g.val hz ((hf.differentiableOn (by simp) _
    (bkH3Act_mem g.val hz)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem g.val hz)))]
  have hev : (fun w => f (bkH3Act g.val w)) =ᶠ[𝓝 z] f := Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hz) fun w hw => hfInv g w hw
  unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq]

private theorem bkFibre_split_nonneg (q : ℕ) [NeZero q]
    {D₁ D : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D) {H Ha Hp : BKH3Coordinates → ℝ}
    (hHc : ContinuousOn H bkH3) (hHnn : ∀ z ∈ bkH3, 0 ≤ H z) (hHinv : bkH3Invariant (bkAppendixH3Subgroup q) H)
    (hHac : ContinuousOn Ha bkH3) (hHann : ∀ z ∈ bkH3, 0 ≤ Ha z)
    (hHpc : ContinuousOn Hp bkH3) (hHpnn : ∀ z ∈ bkH3, 0 ≤ Hp z) (hHpinv : bkH3Invariant (bkAppendixH3Subgroup q) Hp)
    (hpyth : ∀ z ∈ bkH3, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) =
      (Fintype.card (BKAppendixQuotient q) : ℝ) * Ha z + ∑ x : BKAppendixQuotient q, bkAppendixFibre q Hp z x)
    (hInt : IntegrableOn (fun z => H z / z.2 ^ 3) D) :
    IntegrableOn (fun z => Ha z / z.2 ^ 3) D₁ ∧ IntegrableOn (fun z => Hp z / z.2 ^ 3) D ∧
      (∫ z in D, H z / z.2 ^ 3) = ((bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) *
        (Fintype.card (BKAppendixQuotient q) : ℝ) / 2) * (∫ z in D₁, Ha z / z.2 ^ 3) + (∫ z in D, Hp z / z.2 ^ 3) := by
  obtain ⟨hIf, hEf⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD hHc hHnn hHinv
  obtain ⟨hIp, hEp⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD hHpc hHpnn hHpinv
  have hS_int := hIf.mp hInt; set N : ℝ := (Fintype.card (BKAppendixQuotient q) : ℝ); have hNpos : 0 < N := by positivity
  have hHa_int : IntegrableOn (fun z => Ha z / z.2 ^ 3) D₁ := by
    have h1 := bkH3_integrableOn_div_mono hD₁.1 hD₁.2.1 (A := fun z => N * Ha z)
      ((continuousOn_const (c := N)).mul hHac) (fun z hz => mul_nonneg hNpos.le (hHann z hz))
      (fun z hz => by
        have hnn : 0 ≤ ∑ x : BKAppendixQuotient q, bkAppendixFibre q Hp z x :=
          Finset.sum_nonneg fun x _ => hHpnn _ (bkH3Act_mem _ hz)
        rw [hpyth z hz]; linarith)
      hS_int
    exact IntegrableOn.congr_fun (h1.const_mul N⁻¹) (fun z _ => by field_simp [hNpos.ne']) hD₁.1
  have hHp_D1 : IntegrableOn (fun z => (∑ x : BKAppendixQuotient q, bkAppendixFibre q Hp z x) / z.2 ^ 3) D₁ :=
    bkH3_integrableOn_div_mono hD₁.1 hD₁.2.1
      (continuousOn_finsetSum _ fun x _ => hHpc.comp (bkH3Act_contDiffOn _).continuousOn fun _ hz => bkH3Act_mem _ hz)
      (fun z hz => Finset.sum_nonneg fun x _ => hHpnn _ (bkH3Act_mem _ hz))
      (fun z hz => by rw [hpyth z hz]; linarith [mul_nonneg hNpos.le (hHann z hz)]) hS_int
  refine ⟨hHa_int, hIp.mpr hHp_D1, ?_⟩
  have hsum : (∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) / z.2 ^ 3) =
      N * (∫ z in D₁, Ha z / z.2 ^ 3) + ∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q Hp z x) / z.2 ^ 3 := by
    rw [setIntegral_congr_fun hD₁.1 fun z hz => by rw [hpyth z (hD₁.2.1 hz), add_div, mul_div_assoc],
      integral_add (hHa_int.const_mul _) hHp_D1, integral_const_mul]
  linear_combination (hEf - hEp + (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * hsum) / 2

private theorem bkFibre_gradSq_pythagoras {q : ℕ} [NeZero q] {f : BKH3Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    (∑ x : BKAppendixQuotient q, bkAppendixFibre q (bkH3GradSq f) z x) =
      (Fintype.card (BKAppendixQuotient q) : ℝ) * bkH3GradSq (bkFibreAvg q f) z +
        ∑ x : BKAppendixQuotient q, bkAppendixFibre q (bkH3GradSq (bkFibrePerp q f)) z x := by
  obtain ⟨havg_cd, havg_inv⟩ := bkFibreAvg_smooth_inv hf hfInv; obtain ⟨hperp_cd, _, _⟩ := bkFibrePerp_props hf hfInv
  have hdiff_x (x : BKAppendixQuotient q) : DifferentiableAt ℝ (fun w => bkAppendixFibre q f w x) z :=
    ((bkFibre_contDiffOn f hf x).differentiableOn (by simp) z hz).differentiableAt (bkH3_isOpen.mem_nhds hz)
  have hdiff_avg : DifferentiableAt ℝ (bkFibreAvg q f) z := (havg_cd.differentiableOn (by simp) z hz).differentiableAt (bkH3_isOpen.mem_nhds hz)
  have hcomp_f (x : BKAppendixQuotient q) : bkAppendixFibre q (bkH3GradSq f) z x = bkH3GradSq (fun w => bkAppendixFibre q f w x) z :=
    (bkH3GradSq_comp_act (bkCosetRep q x).val hz ((hf.differentiableOn (by simp) _ (bkH3Act_mem _ hz)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem _ hz)))).symm
  have hcomp_p (x : BKAppendixQuotient q) :
      bkAppendixFibre q (bkH3GradSq (bkFibrePerp q f)) z x = bkH3GradSq (fun w => bkAppendixFibre q f w x - bkFibreAvg q f w) z := by
    change bkH3GradSq (bkFibrePerp q f) (bkH3Act (bkCosetRep q x).val z) = _
    rw [← bkH3GradSq_comp_act (bkCosetRep q x).val hz ((hperp_cd.differentiableOn (by simp) _ (bkH3Act_mem _ hz)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem _ hz)))]
    have hev : (fun w => bkFibrePerp q f (bkH3Act (bkCosetRep q x).val w)) =ᶠ[𝓝 z] fun w => bkAppendixFibre q f w x - bkFibreAvg q f w :=
      Filter.eventually_of_mem (bkH3_isOpen.mem_nhds hz) fun w hw => by dsimp [bkFibrePerp]; rw [havg_inv (bkCosetRep q x) w hw]; rfl
    unfold bkH3GradSq bkH3Partial; rw [hev.fderiv_eq]
  have hpart_avg (j : Fin 3) : bkH3Partial j (bkFibreAvg q f) z =
      (∑ x : BKAppendixQuotient q, bkH3Partial j (fun w => bkAppendixFibre q f w x) z) / (Fintype.card (BKAppendixQuotient q) : ℝ) := by
    have hd1 : HasFDerivAt (fun w => ∑ x : BKAppendixQuotient q, bkAppendixFibre q f w x)
        (∑ x : BKAppendixQuotient q, fderiv ℝ (fun w => bkAppendixFibre q f w x) z) z := HasFDerivAt.fun_sum fun x _ => (hdiff_x x).hasFDerivAt
    have hd : HasFDerivAt (bkFibreAvg q f) ((Fintype.card (BKAppendixQuotient q) : ℝ)⁻¹ •
        ∑ x : BKAppendixQuotient q, fderiv ℝ (fun w => bkAppendixFibre q f w x) z) z := by
      convert hd1.const_smul (Fintype.card (BKAppendixQuotient q) : ℝ)⁻¹ using 1; funext w; simp [bkFibreAvg, div_eq_inv_mul]
    unfold bkH3Partial; rw [hd.fderiv]; simp [div_eq_inv_mul]
  have hcoord (j : Fin 3) : (∑ x : BKAppendixQuotient q, bkH3Partial j (fun w => bkAppendixFibre q f w x) z ^ 2) =
      (Fintype.card (BKAppendixQuotient q) : ℝ) * bkH3Partial j (bkFibreAvg q f) z ^ 2 +
        ∑ x : BKAppendixQuotient q, bkH3Partial j (fun w => bkAppendixFibre q f w x - bkFibreAvg q f w) z ^ 2 := by
    have hp (x : BKAppendixQuotient q) : bkH3Partial j (fun w => bkAppendixFibre q f w x - bkFibreAvg q f w) z =
        bkH3Partial j (fun w => bkAppendixFibre q f w x) z - bkH3Partial j (bkFibreAvg q f) z := by
      unfold bkH3Partial; rw [fderiv_fun_sub (hdiff_x x) hdiff_avg]; rfl
    simp_rw [hp, hpart_avg]; exact finset_pythagoras_mean fun x => bkH3Partial j (fun w => bkAppendixFibre q f w x) z
  have hsum : (∑ x : BKAppendixQuotient q, ∑ j, bkH3Partial j (fun w => bkAppendixFibre q f w x) z ^ 2) =
      (Fintype.card (BKAppendixQuotient q) : ℝ) * (∑ j, bkH3Partial j (bkFibreAvg q f) z ^ 2) +
        ∑ x : BKAppendixQuotient q, ∑ j, bkH3Partial j (fun w => bkAppendixFibre q f w x - bkFibreAvg q f w) z ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hcoord j, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; exact Finset.sum_comm
  simp_rw [hcomp_f, hcomp_p, bkH3GradSq, ← Finset.mul_sum]; rw [hsum]; ring

theorem bkFibre_L2_energy_split (q : ℕ) [NeZero q]
    {D₁ D : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {f : BKH3Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D) (hfEn : IntegrableOn (bkH3EnergyDensity f) D) :
    let α := (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * (Fintype.card (BKAppendixQuotient q) : ℝ) / 2
    IntegrableOn (fun z => bkFibreAvg q f z * bkFibreAvg q f z / z.2 ^ 3) D₁ ∧
    IntegrableOn (fun z => bkFibrePerp q f z * bkFibrePerp q f z / z.2 ^ 3) D ∧
    bkH3ScalarProduct D f f = α * bkH3ScalarProduct D₁ (bkFibreAvg q f) (bkFibreAvg q f) +
      bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ∧
    IntegrableOn (bkH3EnergyDensity (bkFibreAvg q f)) D₁ ∧ IntegrableOn (bkH3EnergyDensity (bkFibrePerp q f)) D ∧
    (∫ z in D, bkH3EnergyDensity f z) = α * (∫ z in D₁, bkH3EnergyDensity (bkFibreAvg q f) z) +
      (∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z) := by
  obtain ⟨havg_cd, havg_inv⟩ := bkFibreAvg_smooth_inv hf hfInv; obtain ⟨hperp_cd, hperp_inv, _⟩ := bkFibrePerp_props hf hfInv
  obtain ⟨hL2a, hL2p, hL2eq⟩ := bkFibre_split_nonneg q hD₁ hD
    (H := fun z => f z * f z) (Ha := fun z => bkFibreAvg q f z * bkFibreAvg q f z)
    (Hp := fun z => bkFibrePerp q f z * bkFibrePerp q f z)
    (hf.continuousOn.mul hf.continuousOn) (fun _ _ => mul_self_nonneg _) (fun k z hz => by dsimp only; rw [hfInv k z hz])
    (havg_cd.continuousOn.mul havg_cd.continuousOn) (fun _ _ => mul_self_nonneg _)
    (hperp_cd.continuousOn.mul hperp_cd.continuousOn) (fun _ _ => mul_self_nonneg _) (fun k z hz => by dsimp only; rw [hperp_inv k z hz])
    (fun z hz => by
      have hterm (x : BKAppendixQuotient q) : bkAppendixFibre q (fun w => bkFibrePerp q f w * bkFibrePerp q f w) z x =
          (bkAppendixFibre q f z x - bkFibreAvg q f z) ^ 2 := by
        change (f (bkH3Act (bkCosetRep q x).val z) - bkFibreAvg q f (bkH3Act (bkCosetRep q x).val z)) *
          (f (bkH3Act (bkCosetRep q x).val z) - bkFibreAvg q f (bkH3Act (bkCosetRep q x).val z)) = _
        rw [havg_inv (bkCosetRep q x) z hz, sq]; rfl
      have hsq (x : BKAppendixQuotient q) : bkAppendixFibre q (fun w => f w * f w) z x = bkAppendixFibre q f z x ^ 2 := (sq _).symm
      simp_rw [hterm, hsq]; rw [← sq]; exact finset_pythagoras_mean fun x => bkAppendixFibre q f z x) hfL2
  obtain ⟨hGf_c, hGf_inv⟩ := bkH3GradSq_cont_inv hf hfInv; obtain ⟨hGa_c, _⟩ := bkH3GradSq_cont_inv havg_cd havg_inv
  obtain ⟨hGp_c, hGp_inv⟩ := bkH3GradSq_cont_inv hperp_cd hperp_inv
  have heqE (g : BKH3Coordinates → ℝ) (S : Set BKH3Coordinates) (hS : S ⊆ bkH3) :
      EqOn (bkH3EnergyDensity g) (fun z => bkH3GradSq g z / z.2 ^ 3) S := fun z hz => bkH3EnergyDensity_eq_gradSq g (hS hz)
  obtain ⟨hEa, hEp, hEeq⟩ := bkFibre_split_nonneg q hD₁ hD hGf_c (fun _ _ => bkH3GradSq_nonneg f _) hGf_inv
    hGa_c (fun _ _ => bkH3GradSq_nonneg _ _) hGp_c (fun _ _ => bkH3GradSq_nonneg _ _) hGp_inv
    (fun _ hz => bkFibre_gradSq_pythagoras hf hfInv hz) (hfEn.congr_fun (heqE f D hD.2.1) hD.1)
  refine ⟨hL2a, hL2p, hL2eq, hEa.congr_fun (heqE _ D₁ hD₁.2.1).symm hD₁.1, hEp.congr_fun (heqE _ D hD.2.1).symm hD.1, ?_⟩
  rwa [setIntegral_congr_fun hD.1 (heqE f D hD.2.1), setIntegral_congr_fun hD₁.1 (heqE _ D₁ hD₁.2.1), setIntegral_congr_fun hD.1 (heqE _ D hD.2.1)]

theorem bkFibreAvg_orth (q : ℕ) [NeZero q]
    {D₁ D : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    {φ f : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφInt₁ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁)
    (hf : ContDiffOn ℝ ∞ f bkH3) (hfInv : bkH3Invariant (bkAppendixH3Subgroup q) f)
    (hfL2 : IntegrableOn (fun z => f z * f z / z.2 ^ 3) D) (horth : bkH3ScalarProduct D f φ = 0) :
    bkH3ScalarProduct D₁ (bkFibreAvg q f) φ = 0 := by
  have hφ_D : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D := by
    obtain ⟨hIφ, _⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD (H := fun z => φ z * φ z)
      (hφ.continuousOn.mul hφ.continuousOn) (fun _ _ => mul_self_nonneg _)
      (fun k z hz => by dsimp only; rw [hφInv ⟨k.val, h3Level_le q k.property⟩ z hz])
    refine hIφ.mpr (IntegrableOn.congr_fun (hφInt₁.const_mul (Fintype.card (BKAppendixQuotient q) : ℝ)) (fun z hz => ?_) hD₁.1)
    have hterm (x : BKAppendixQuotient q) : bkAppendixFibre q (fun w => φ w * φ w) z x = φ z * φ z := by
      change φ (bkH3Act (bkCosetRep q x).val z) * φ (bkH3Act (bkCosetRep q x).val z) = _; rw [hφInv _ z (hD₁.2.1 hz)]
    simp [hterm, nsmul_eq_mul, mul_div_assoc]
  let P z := max (f z * φ z) 0; let Q z := max (-(f z * φ z)) 0
  have hB_int : IntegrableOn (fun z => ((1 / 2 : ℝ) * (f z * f z + φ z * φ z)) / z.2 ^ 3) D :=
    IntegrableOn.congr_fun ((hfL2.add hφ_D).const_mul (1 / 2)) (fun z _ => by simp only [Pi.add_apply]; ring) hD.1
  have hmk (H : BKH3Coordinates → ℝ) (hHc : ContinuousOn H bkH3) (hle : ∀ z, 0 ≤ H z ∧ H z ≤ |f z * φ z|) :
      IntegrableOn (fun z => H z / z.2 ^ 3) D :=
    bkH3_integrableOn_div_mono hD.1 hD.2.1 hHc (fun z _ => (hle z).1)
      (fun z _ => (hle z).2.trans (abs_le.mpr ⟨by nlinarith only [sq_nonneg (f z + φ z)], by nlinarith only [sq_nonneg (f z - φ z)]⟩)) hB_int
  have hPc : ContinuousOn P bkH3 := (hf.continuousOn.mul hφ.continuousOn).sup continuousOn_const
  have hQc : ContinuousOn Q bkH3 := (hf.continuousOn.mul hφ.continuousOn).neg.sup continuousOn_const
  have hP_int := hmk P hPc fun z => ⟨le_max_right _ _, max_le (le_abs_self _) (abs_nonneg _)⟩
  have hQ_int := hmk Q hQc fun z => ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  obtain ⟨hPI, hPE⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD (H := P) hPc (fun _ _ => le_max_right _ _)
    (fun k z hz => by dsimp [P]; rw [hfInv k z hz, hφInv ⟨k.val, h3Level_le q k.property⟩ z hz])
  obtain ⟨hQI, hQE⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD (H := Q) hQc (fun _ _ => le_max_right _ _)
    (fun k z hz => by dsimp [Q]; rw [hfInv k z hz, hφInv ⟨k.val, h3Level_le q k.property⟩ z hz])
  have hsub z : f z * φ z = P z - Q z := by dsimp [P, Q]; rcases le_total 0 (f z * φ z) with h | h <;> simp [h]
  have hD_eq : bkH3ScalarProduct D f φ = (∫ z in D, P z / z.2 ^ 3) - ∫ z in D, Q z / z.2 ^ 3 := by
    unfold bkH3ScalarProduct; rw [← integral_sub hP_int hQ_int]; exact setIntegral_congr_fun hD.1 fun z _ => by rw [hsub z, sub_div]
  have hD1_eq : (Fintype.card (BKAppendixQuotient q) : ℝ) * bkH3ScalarProduct D₁ (bkFibreAvg q f) φ =
      (∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q P z x) / z.2 ^ 3) -
        ∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q Q z x) / z.2 ^ 3 := by
    unfold bkH3ScalarProduct; rw [← integral_const_mul, ← integral_sub (hPI.mp hP_int) (hQI.mp hQ_int)]
    refine setIntegral_congr_fun hD₁.1 fun z hz => ?_
    have hcard : (Fintype.card (BKAppendixQuotient q) : ℝ) ≠ 0 := by positivity
    rw [← sub_div, ← Finset.sum_sub_distrib, ← mul_div_assoc]; congr 1
    unfold bkFibreAvg; field_simp [hcard]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    change bkAppendixFibre q f z x * φ z = P (bkH3Act (bkCosetRep q x).val z) - Q (bkH3Act (bkCosetRep q x).val z)
    rw [← hsub, hφInv (bkCosetRep q x) z (hD₁.2.1 hz)]; rfl
  have hspos : (0 : ℝ) < (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) := by exact_mod_cast bkH3StabMult_pos _
  have hcard_pos : (0 : ℝ) < (Fintype.card (BKAppendixQuotient q) : ℝ) := by positivity
  have hzero : (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) *
      ((Fintype.card (BKAppendixQuotient q) : ℝ) * bkH3ScalarProduct D₁ (bkFibreAvg q f) φ) = 0 := by
    linear_combination (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * hD1_eq - hPE + hQE - 2 * hD_eq + 2 * horth
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hspos.ne')).resolve_left hcard_pos.ne'

/-! ### Section 3: Cover-uniform generator-tube variance bound -/

def bkHasGenSpeed (K : Set BKH3Coordinates) (L : ℝ) : Prop :=
  ∀ (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
    ∀ z ∈ K, (∑ j, bkH3VelocityCoord (deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s) j ^ 2) ≤
      L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 2

def bkHasTubeOverlap (D₁ K : Set BKH3Coordinates) (M_ov : ℕ) : Prop :=
  ∀ {H : BKH3Coordinates → ℝ}, ContinuousOn H bkH3 → (∀ z ∈ bkH3, 0 ≤ H z) →
    bkH3Invariant (bkAppendixH3Subgroup 1) H → IntegrableOn (fun z => H z / z.2 ^ 3) D₁ →
    (∫ z in bkGeneratorTube K, H z / z.2 ^ 3) ≤ (M_ov : ℝ) * ∫ z in D₁, H z / z.2 ^ 3

private def bkUnitPath (a : bkAppendixGroup) (z : BKH3Coordinates) (s : ℝ) : BKH3Coordinates :=
  @dite _ (a.val ∈ bkAppendixGenerators) (Classical.propDecidable _)
    (fun ha => bkH3Act (bkGeneratorMatrixPath a.val ha s) z) (fun _ => z)

private def bkUnitDisp (q : ℕ) [NeZero q] (u : BKH3Coordinates → ℝ)
    (a : bkAppendixGroup) (z : BKH3Coordinates) (x : BKAppendixQuotient q) (s : ℝ) : ℝ :=
  deriv (fun v => bkAppendixFibre q u (bkUnitPath a z v) x) s

private theorem bkUnitPath_eq {a : bkAppendixGroup} (ha : a.val ∈ bkAppendixGenerators)
    (z : BKH3Coordinates) (s : ℝ) : bkUnitPath a z s = bkH3Act (bkGeneratorMatrixPath a.val ha s) z :=
  dite_eq_left ha

private theorem bkUnitPath_smooth {q : ℕ} [NeZero q] {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) (x : BKAppendixQuotient q) :
    ContDiffOn ℝ ∞ (fun p : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkUnitPath a p.2 p.1) x) (univ ×ˢ bkH3) := by
  rw [show (fun p : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkUnitPath a p.2 p.1) x) =
      fun p => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha p.1) p.2) x by funext p; rw [bkUnitPath_eq ha]]
  exact (bkFibre_contDiffOn u hu x).comp (bkGeneratorPath_contDiffOn a.val ha) fun _ hp => bkH3Act_mem _ hp.2

private theorem bkContinuousOn_slice {F : ℝ × BKH3Coordinates → ℝ} (hF : ContinuousOn F (univ ×ˢ bkH3))
    {z : BKH3Coordinates} (hz : z ∈ bkH3) : ContinuousOn (fun t : ℝ => F (t, z)) (Icc 0 1) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hz⟩

private theorem bkHasDerivAt_slice {F : ℝ × BKH3Coordinates → ℝ} (hF : ContDiffOn ℝ ∞ F (univ ×ˢ bkH3))
    {z : BKH3Coordinates} (hz : z ∈ bkH3) (t : ℝ) :
    HasDerivAt (fun v : ℝ => F (v, z)) (deriv (fun v : ℝ => F (v, z)) t) t := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) := isOpen_univ.prod bkH3_isOpen
  have hdiff : DifferentiableAt ℝ F (t, z) := (hF.differentiableOn (by simp) (t, z) ⟨trivial, hz⟩).differentiableAt (hopen.mem_nhds ⟨trivial, hz⟩)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq t hdiff.hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)) rfl).differentiableAt.hasDerivAt

private theorem bkH3_withDensity_props {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K) ∧ ∀ {f : BKH3Coordinates → ℝ}, ContinuousOn f K → Integrable f μ := by
  intro μ
  have hi : IntegrableOn (fun z : BKH3Coordinates => (1 : ℝ) / z.2 ^ 3) K :=
    ((continuousOn_const : ContinuousOn (fun _ : BKH3Coordinates => (1 : ℝ)) K).div (continuous_snd.continuousOn.pow 3)
      fun z hz => pow_ne_zero 3 (show (0 : ℝ) < z.2 from hKH hz).ne').integrableOn_compact hK
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards [ae_restrict_mem hK.measurableSet] with z hz; exact div_nonneg zero_le_one (pow_nonneg (show 0 < z.2 from hKH hz).le 3))]
    exact ENNReal.ofReal_lt_top⟩
  have hμK : ∀ᵐ z ∂μ, z ∈ K := by
    rw [ae_iff]; change ((volume.restrict K).withDensity fun z => ENNReal.ofReal (1 / z.2 ^ 3)) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl, Measure.restrict_restrict hK.measurableSet.compl, compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  refine ⟨hfin, hμK, fun {f} hf => ?_⟩
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hf.norm
  exact (integrable_const ‖f z₀‖).mono' ((hf.aestronglyMeasurable hK.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)) (hμK.mono fun _ hz => hz₀ hz)

private theorem bkUnitDisp_cont {q : ℕ} [NeZero q] {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) (x : BKAppendixQuotient q) :
    ContinuousOn (fun p : ℝ × BKH3Coordinates => bkUnitDisp q u a p.2 x p.1) (univ ×ˢ bkH3) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) := isOpen_univ.prod bkH3_isOpen
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkUnitPath a p.2 p.1) x) (univ ×ˢ bkH3) := by
    rw [show (fun p : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkUnitPath a p.2 p.1) x) =
        fun p => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha p.1) p.2) x by funext p; rw [bkUnitPath_eq ha]]
    exact (bkFibre_contDiffOn u hu x).comp (bkGeneratorPath_contDiffOn a.val ha) fun _ hp => bkH3Act_mem _ hp.2
  have hc : ContinuousOn (fun p : ℝ × BKH3Coordinates =>
      fderiv ℝ (fun r : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkUnitPath a r.2 r.1) x) p ((1 : ℝ), (0 : BKH3Coordinates)))
      (univ ×ˢ bkH3) := (hF.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  refine hc.congr fun p hp => ?_
  have hdiff := (hF.differentiableOn (by simp) p hp).differentiableAt (hopen.mem_nhds hp)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq p.1 hdiff.hasFDerivAt (HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)) rfl).deriv

private theorem bkUnitDisp_sq_le {q : ℕ} [NeZero q] {K : Set BKH3Coordinates} (hKH : K ⊆ bkH3)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3) {L : ℝ} (hspeed : bkHasGenSpeed K L)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {z : BKH3Coordinates} (hz : z ∈ K) (x : BKAppendixQuotient q) :
    bkUnitDisp q u a z x s ^ 2 ≤
      L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 3 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) (bkH3Act (bkGeneratorMatrixPath a.val ha s) z) := by
  let γ (v : ℝ) := bkH3Act (bkGeneratorMatrixPath a.val ha v) z; let ux (w : BKH3Coordinates) := bkAppendixFibre q u w x
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) := isOpen_univ.prod bkH3_isOpen
  have hγd : HasDerivAt γ (deriv γ s) s :=
    (HasFDerivAt.comp_hasDerivAt_of_eq s
      (((bkGeneratorPath_contDiffOn a.val ha).differentiableOn (by simp) (s, z) ⟨trivial, hKH hz⟩).differentiableAt
        (hopen.mem_nhds ⟨trivial, hKH hz⟩)).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s z)) rfl).differentiableAt.hasDerivAt
  have huxd : DifferentiableAt ℝ ux (γ s) :=
    ((bkFibre_contDiffOn u hu x).differentiableOn (by simp) (γ s) (bkH3Act_mem _ (hKH hz))).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem _ (hKH hz)))
  have hb : (∑ j, bkH3VelocityCoord (deriv γ s) j • bkH3Basis j) = deriv γ s := by
    rw [Fin.sum_univ_three]; apply Prod.ext
    · apply Complex.ext <;> norm_num [bkH3VelocityCoord, bkH3Basis, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    · norm_num [bkH3VelocityCoord, bkH3Basis]
  have hd_eq : bkUnitDisp q u a z x s = ∑ j, bkH3VelocityCoord (deriv γ s) j * bkH3Partial j ux (γ s) := by
    have h1 : bkUnitDisp q u a z x s = deriv (ux ∘ γ) s := by unfold bkUnitDisp; simp_rw [bkUnitPath_eq ha]; rfl
    rw [h1, (HasFDerivAt.comp_hasDerivAt s huxd.hasFDerivAt hγd).deriv]; conv_lhs => rw [← hb]
    simp only [map_sum, map_smul, smul_eq_mul, bkH3Partial]
  have hy : 0 < (γ s).2 := bkH3Act_mem _ (hKH hz)
  rw [hd_eq]
  calc (∑ j, bkH3VelocityCoord (deriv γ s) j * bkH3Partial j ux (γ s)) ^ 2
      ≤ (∑ j, bkH3VelocityCoord (deriv γ s) j ^ 2) * (∑ j, bkH3Partial j ux (γ s) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (L ^ 2 * (γ s).2 ^ 2) * (∑ j, bkH3Partial j ux (γ s) ^ 2) := mul_le_mul_of_nonneg_right (hspeed a ha s hs z hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = L ^ 2 * (γ s).2 ^ 3 * bkH3EnergyDensity ux (γ s) := by unfold bkH3EnergyDensity; field_simp [hy.ne']

private theorem bkUnitTube_single_slice_le {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3) {L : ℝ} (hspeed : bkHasGenSpeed K L)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : BKAppendixQuotient q) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    (∫ z, bkUnitDisp q u a z x s ^ 2 ∂μ) ≤
      L ^ 2 * ∫ p in bkGeneratorTube K, bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p := by
  intro μ
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  obtain ⟨_, hμK, hcont_int⟩ := bkH3_withDensity_props hK hKH hKne
  let g := bkGeneratorMatrixPath a.val ha s; let ux := fun w => bkAppendixFibre q u w x
  have hE_c : ContinuousOn (bkH3EnergyDensity ux) bkH3 :=
    (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j (bkFibre_contDiffOn u hu x)).continuousOn).pow 2).div
      continuous_snd.continuousOn fun z hz => (show 0 < z.2 from hz).ne'
  have hint_tube : IntegrableOn (bkH3EnergyDensity ux) (bkGeneratorTube K) :=
    (hE_c.mono (bkGeneratorTube_subset hKH)).integrableOn_compact (bkGeneratorTube_isCompact hK hKH)
  let Fg (z : BKH3Coordinates) : ℝ := L ^ 2 * (bkH3Act g z).2 ^ 3 * bkH3EnergyDensity ux (bkH3Act g z)
  have hFg_c : ContinuousOn Fg K := ((continuousOn_const.mul ((continuous_snd.comp_continuousOn (bkH3Act_contDiffOn g).continuousOn).pow 3)).mul
    (hE_c.comp (bkH3Act_contDiffOn g).continuousOn fun _ hz => bkH3Act_mem g hz)).mono hKH
  have hd_c : ContinuousOn (fun z => bkUnitDisp q u a z x s ^ 2) K :=
    ((bkUnitDisp_cont hu a ha x).comp (continuous_const.prodMk continuous_id).continuousOn fun _ hz => ⟨trivial, hKH hz⟩).pow 2
  have hle1 : (∫ z, bkUnitDisp q u a z x s ^ 2 ∂μ) ≤ ∫ z, Fg z ∂μ :=
    integral_mono_ae (hcont_int hd_c) (hcont_int hFg_c) (hμK.mono fun z hz => bkUnitDisp_sq_le hKH hu hspeed a ha hs hz x)
  have hm_w : Measurable (fun z : BKH3Coordinates => ENNReal.ofReal (1 / z.2 ^ 3)) := (measurable_const.div (measurable_snd.pow_const 3)).ennreal_ofReal
  have hdens : (∫ z, Fg z ∂μ) = L ^ 2 * ∫ z in K, |(fderiv ℝ (bkH3Act g) z).det| • bkH3EnergyDensity ux (bkH3Act g z) := by
    rw [show μ = (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
    have hyz : 0 < z.2 := hKH hz; have hygz : 0 < (bkH3Act g z).2 := bkH3Act_mem g hyz
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, bkH3Act_abs_det g hyz]; dsimp only [Fg]; field_simp [hyz.ne', hygz.ne']
  have himg : (∫ z in K, |(fderiv ℝ (bkH3Act g) z).det| • bkH3EnergyDensity ux (bkH3Act g z)) = ∫ p in bkH3Act g '' K, bkH3EnergyDensity ux p :=
    (integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet (fun z hz => (bkH3Act_differentiable g (hKH hz)).hasFDerivAt.hasFDerivWithinAt)
      (fun z₁ hz₁ z₂ hz₂ he => by have e := congrArg (bkH3Act g⁻¹) he; rwa [← bkH3Act_mul _ _ (hKH hz₁), ← bkH3Act_mul _ _ (hKH hz₂), inv_mul_cancel, bkH3Act_one (hKH hz₁), bkH3Act_one (hKH hz₂)] at e)
      (bkH3EnergyDensity ux)).symm
  have hmono : (∫ p in bkH3Act g '' K, bkH3EnergyDensity ux p) ≤ ∫ p in bkGeneratorTube K, bkH3EnergyDensity ux p :=
    setIntegral_mono_set hint_tube (by filter_upwards [ae_restrict_mem (bkGeneratorTube_isCompact hK hKH).measurableSet] with p hp; exact bkH3EnergyDensity_nonneg _ (bkGeneratorTube_subset hKH hp))
      (Eventually.of_forall fun p ⟨z, hz, hp⟩ => hp ▸ mem_iUnion.mpr ⟨⟨a.val, ha⟩, (s, z), ⟨hs, hz⟩, rfl⟩)
  exact hle1.trans (hdens.symm ▸ (himg ▸ mul_le_mul_of_nonneg_left hmono (sq_nonneg L)))

private theorem bkUnitTube_slice_le {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {φ u : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    {L m_tube M_ov E : ℝ} (hm_tube : 0 < m_tube) (hm_le : ∀ p ∈ bkGeneratorTube K, m_tube ≤ φ p ^ 2) (hspeed : bkHasGenSpeed K L)
    (hoverlap : (∫ p in bkGeneratorTube K, ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    (∑ x : BKAppendixQuotient q, ∫ z, bkUnitDisp q u a z x s ^ 2 ∂μ) ≤ (L ^ 2 * M_ov / m_tube) * E := by
  intro μ
  have hE_c (x : BKAppendixQuotient q) : ContinuousOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)) bkH3 :=
    (continuousOn_finsetSum _ fun j _ => ((bkH3_contDiffOn_partial j (bkFibre_contDiffOn u hu x)).continuousOn).pow 2).div
      continuous_snd.continuousOn fun z hz => (show 0 < z.2 from hz).ne'
  have hint_tube (x : BKAppendixQuotient q) : IntegrableOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)) (bkGeneratorTube K) :=
    ((hE_c x).mono (bkGeneratorTube_subset hKH)).integrableOn_compact (bkGeneratorTube_isCompact hK hKH)
  have hint_phi : IntegrableOn (fun p => ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) (bkGeneratorTube K) :=
    (continuousOn_finsetSum _ fun x _ => ((hφ.continuousOn.mono (bkGeneratorTube_subset hKH)).pow 2).mul
      ((hE_c x).mono (bkGeneratorTube_subset hKH))).integrableOn_compact (bkGeneratorTube_isCompact hK hKH)
  calc (∑ x, ∫ z, bkUnitDisp q u a z x s ^ 2 ∂μ)
      ≤ ∑ x, L ^ 2 * ∫ p in bkGeneratorTube K, bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p :=
        Finset.sum_le_sum fun x _ => bkUnitTube_single_slice_le hK hKH hKne hu hspeed a ha hs x
    _ = L ^ 2 * ∫ p in bkGeneratorTube K, ∑ x, bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun x _ => hint_tube x]
    _ ≤ L ^ 2 * ((1 / m_tube) * ∫ p in bkGeneratorTube K, ∑ x, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L); rw [← integral_const_mul]
        refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun x _ => hint_tube x) (hint_phi.const_mul _) (bkGeneratorTube_isCompact hK hKH).measurableSet fun p hp => ?_
        rw [one_div, le_inv_mul_iff₀ hm_tube, Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm_le p hp) (bkH3EnergyDensity_nonneg _ (bkGeneratorTube_subset hKH hp))
    _ ≤ L ^ 2 * ((1 / m_tube) * (M_ov * E)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hoverlap (by positivity)) (sq_nonneg L)
    _ = (L ^ 2 * M_ov / m_tube) * E := by ring

private theorem bkUnitTube_prod_integrable {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3) (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) (x : BKAppendixQuotient q) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    Integrable (fun p : ℝ × BKH3Coordinates => bkUnitDisp q u a p.2 x p.1 ^ 2) ((volume.restrict (uIoc (0 : ℝ) 1)).prod μ) := by
  intro μ; obtain ⟨hfin, hμK, _⟩ := bkH3_withDensity_props hK hKH hKne; let _ : IsFiniteMeasure μ := hfin
  let _ : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hcont_p : ContinuousOn (fun p : ℝ × BKH3Coordinates => bkUnitDisp q u a p.2 x p.1 ^ 2) (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((bkUnitDisp_cont hu a ha x).pow 2).mono fun _ hp => ⟨trivial, hKH hp.2⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod hK).exists_isMaxOn ⟨(0, hKne.some), left_mem_Icc.mpr zero_le_one, hKne.some_mem⟩ hcont_p
  have hsub : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine (integrable_const (bkUnitDisp q u a p₀.2 x p₀.1 ^ 2)).mono' ?_ ?_
  · have hm : AEStronglyMeasurable (fun p : ℝ × BKH3Coordinates => bkUnitDisp q u a p.2 x p.1 ^ 2) ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]; exact (hcont_p.mono (prod_mono hsub Subset.rfl)).aestronglyMeasurable (measurableSet_uIoc.prod hK.measurableSet)
    exact hm.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _))
  · have hae : ∀ᵐ p ∂(volume.restrict (uIoc (0 : ℝ) 1)).prod μ, p ∈ uIoc (0 : ℝ) 1 ×ˢ K := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_uIoc.prod hK.measurableSet)]
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with _ ht; filter_upwards [hμK] with _ hz; exact ⟨ht, hz⟩
    filter_upwards [hae] with p hp; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp₀ ⟨hsub hp.1, hp.2⟩

private theorem bkUnitTube_hpath {q : ℕ} [NeZero q] {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3)
    (μ : Measure BKH3Coordinates) (hμH3 : ∀ᵐ z ∂μ, z ∈ bkH3) (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) :
    ∀ᵐ z ∂μ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ ∀ x : BKAppendixQuotient q,
      ContinuousOn (fun t => bkAppendixFibre q u (bkUnitPath a z t) x) (Icc 0 1) ∧
      (∀ t ∈ Ioo 0 1, HasDerivAt (fun v => bkAppendixFibre q u (bkUnitPath a z v) x) (bkUnitDisp q u a z x t) t) ∧
      IntervalIntegrable (bkUnitDisp q u a z x) volume 0 1 ∧ IntervalIntegrable (fun t => bkUnitDisp q u a z x t ^ 2) volume 0 1 := by
  filter_upwards [hμH3] with z hz; refine ⟨zero_le_one, le_rfl, fun x => ?_⟩
  have hF := bkUnitPath_smooth hu a ha x
  have hdc := bkContinuousOn_slice (bkUnitDisp_cont hu a ha x) hz
  exact ⟨bkContinuousOn_slice hF.continuousOn hz, fun t _ => bkHasDerivAt_slice hF hz t,
    hdc.intervalIntegrable_of_Icc zero_le_one, (hdc.pow 2).intervalIntegrable_of_Icc zero_le_one⟩

private theorem bkUnitTube_henergy {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {φ u : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    {L m_tube M_ov E : ℝ} (hm_tube : 0 < m_tube) (hm_le : ∀ p ∈ bkGeneratorTube K, m_tube ≤ φ p ^ 2) (hspeed : bkHasGenSpeed K L)
    (hoverlap : (∫ p in bkGeneratorTube K, ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    Integrable (fun z => ∑ x, ∫ t in (0 : ℝ)..1, bkUnitDisp q u a z x t ^ 2) μ ∧
      (∫ z, ∑ x, (∫ t in (0 : ℝ)..1, bkUnitDisp q u a z x t ^ 2) ∂μ) ≤ (L ^ 2 * M_ov / m_tube) * E := by
  intro μ
  have hp (x : BKAppendixQuotient q) := bkUnitTube_prod_integrable hK hKH hKne hu a ha x
  have hint_t (x : BKAppendixQuotient q) : IntervalIntegrable (fun t => ∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn, ← uIoc_of_le zero_le_one]; exact (hp x).integral_prod_left
  have hint_z (x : BKAppendixQuotient q) : Integrable (fun z => ∫ t in (0 : ℝ)..1, bkUnitDisp q u a z x t ^ 2) μ := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, uIoc_of_le zero_le_one] using (hp x).integral_prod_right
  refine ⟨integrable_finsetSum Finset.univ fun x _ => hint_z x, ?_⟩
  calc (∫ z, ∑ x, (∫ t in (0 : ℝ)..1, bkUnitDisp q u a z x t ^ 2) ∂μ)
      = ∑ x, ∫ z, (∫ t in (0 : ℝ)..1, bkUnitDisp q u a z x t ^ 2) ∂μ := integral_finsetSum _ fun x _ => hint_z x
    _ = ∑ x, ∫ t in (0 : ℝ)..1, (∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ) := Finset.sum_congr rfl fun x _ => (intervalIntegral_integral_swap (hp x)).symm
    _ = ∫ t in (0 : ℝ)..1, ∑ x, ∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ := (intervalIntegral.integral_finsetSum fun x _ => hint_t x).symm
    _ ≤ ∫ _ in (0 : ℝ)..1, (L ^ 2 * M_ov / m_tube) * E := by
        have hsum_int : IntervalIntegrable (fun t => ∑ x, ∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ) volume 0 1 := by
          rw [show (fun t => ∑ x, ∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ) = ∑ x : BKAppendixQuotient q, fun t => ∫ z, bkUnitDisp q u a z x t ^ 2 ∂μ by
            ext t; simp [Finset.sum_apply]]
          exact IntervalIntegrable.sum Finset.univ fun x _ => hint_t x
        exact intervalIntegral.integral_mono_on zero_le_one hsum_int intervalIntegrable_const
          fun t ht => bkUnitTube_slice_le hK hKH hKne hφ hu hm_tube hm_le hspeed hoverlap a ha ht
    _ = (L ^ 2 * M_ov / m_tube) * E := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]

private theorem bkUnitTube_variance_uniform {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {ε L m_tube M_ov E : ℝ} (hgap : HasDirichletGap (bkAppendixGeneratorsAt q) ε) (hm_tube : 0 < m_tube)
    {φ u : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hm_le : ∀ p ∈ bkGeneratorTube K, m_tube ≤ φ p ^ 2)
    (hspeed : bkHasGenSpeed K L) (hu : ContDiffOn ℝ ∞ u bkH3) (huInv : bkH3Invariant (bkAppendixH3Subgroup q) u)
    (hoverlap : (∫ p in bkGeneratorTube K, ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    ε * (∫ z, bkAppendixFibreVariance q u z ∂μ) ≤ ((L ^ 2 * M_ov / m_tube) * E) / 2 := by
  intro μ; obtain ⟨_, hμK, hcont_int⟩ := bkH3_withDensity_props hK hKH hKne
  have hμH3 : ∀ᵐ z ∂μ, z ∈ bkH3 := hμK.mono fun _ hz => hKH hz
  have hvar_int : Integrable (bkAppendixFibreVariance q u) μ := hcont_int (continuousOn_finsetSum _ fun x _ =>
    ((bkFibre_contDiffOn u hu x).continuousOn.mono hKH |>.sub ((continuousOn_finsetSum _ fun y _ => (bkFibre_contDiffOn u hu y).continuousOn.mono hKH).div_const _)).pow 2)
  have hdisp_int (a : bkAppendixGroup) (_ : a.val ∈ bkAppendixGenerators) : Integrable (bkAppendixFibreDisplacement q u a) μ :=
    hcont_int (continuousOn_finsetSum _ fun x _ => (((bkFibre_contDiffOn u hu x).continuousOn.comp (bkH3Act_contDiffOn _).continuousOn
      fun _ hz => bkH3Act_mem _ hz).mono hKH |>.sub ((bkFibre_contDiffOn u hu x).continuousOn.mono hKH)).pow 2)
  have htub := bkAppendixFibre_variance_le_of_tubes (L := 1) (C := L ^ 2 * M_ov / m_tube) (E := E)
    zero_le_one hgap u huInv μ hμH3 hvar_int bkUnitPath (fun _ _ => 1) (bkUnitDisp q u)
    (fun a ha => hμH3.mono fun z hz => ⟨by rw [bkUnitPath_eq ha, bkGeneratorMatrixPath_zero, bkH3Act_one hz],
      by rw [bkUnitPath_eq ha, bkGeneratorMatrixPath_one_act]⟩)
    (fun a ha => bkUnitTube_hpath hu μ hμH3 a ha) hdisp_int
    (fun a ha => bkUnitTube_henergy hK hKH hKne hφ hu hm_tube hm_le hspeed hoverlap a ha)
  simpa only [one_mul] using htub

/-! ### Section 4: Core mass comparison, tube energy overlap, and fibre-mean-zero gap -/

private def bkCoreOrbit (K_core : Set BKH3Coordinates) : Set BKH3Coordinates :=
  bkH3 ∩ ⋃ γ : bkAppendixH3Subgroup 1, bkH3Act γ.val ⁻¹' K_core

private theorem bkCoreOrbit_inv {K_core : Set BKH3Coordinates} (γ : bkAppendixH3Subgroup 1)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) : bkH3Act γ.val z ∈ bkCoreOrbit K_core ↔ z ∈ bkCoreOrbit K_core := by
  simp only [bkCoreOrbit, mem_inter_iff, mem_iUnion, mem_preimage, bkH3Act_mem γ.val hz, hz, true_and]
  exact ⟨fun ⟨k, hk⟩ => ⟨k * γ, by change bkH3Act (k.val * γ.val) z ∈ K_core; rwa [bkH3Act_mul _ _ hz]⟩,
    fun ⟨k, hk⟩ => ⟨k * γ⁻¹, by change bkH3Act (k.val * γ.val⁻¹) (bkH3Act γ.val z) ∈ K_core; rwa [← bkH3Act_mul _ _ hz, inv_mul_cancel_right]⟩⟩

private theorem bkH3_core_orbit_lintegral_le (q : ℕ) [NeZero q]
    {D₁ K_core : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hKc : IsCompact K_core) (hKsub : K_core ⊆ bkH3)
    {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3) (hgInv : bkH3Invariant (bkAppendixH3Subgroup q) g) :
    let G : BKH3Coordinates → ℝ≥0∞ := (bkCoreOrbit K_core).indicator fun z => ENNReal.ofReal (g z * g z)
    (∫⁻ z in D₁, (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) * ENNReal.ofReal (1 / z.2 ^ 3)) ≤
      (2 : ℝ≥0∞) * ∫⁻ w in K_core, ENNReal.ofReal ((∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) / w.2 ^ 3) := by
  intro G; let _ := h3Level_countable 1
  let F (z : BKH3Coordinates) : ℝ≥0∞ := bkH3.indicator (fun w => ∑ x : BKAppendixQuotient q, ENNReal.ofReal (bkAppendixFibre q g w x ^ 2)) z
  have hF_m : Measurable F := by
    have heq : F = bkH3.indicator fun w => ENNReal.ofReal (∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) := by
      funext w; by_cases hw : w ∈ bkH3
      · simp [F, indicator_of_mem hw, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      · simp [F, indicator_of_notMem hw]
    rw [heq]; exact bkH3_measurable_indicator_of_contOn (continuousOn_finsetSum _ fun x _ => (bkFibre_contDiffOn g hg x).continuousOn.pow 2)
  have hF_inv (γ : bkAppendixH3Subgroup 1) {z : BKH3Coordinates} (hz : z ∈ bkH3) : F (bkH3Act γ.val z) = F z := by
    dsimp only [F]; rw [indicator_of_mem (bkH3Act_mem γ.val hz), indicator_of_mem hz]
    exact bkCosetRep_translate_ennreal (G := fun w => ENNReal.ofReal (g w ^ 2)) (fun k w hw => by rw [hgInv k w hw]) γ hz
  have hunf1 := bkH3_unfold_lintegral hD₁ (hF_m.indicator hKc.measurableSet); rw [bkH3StabMult_level_one, Nat.cast_ofNat] at hunf1
  have hRHS1 : (∫⁻ w in bkH3, K_core.indicator F w * ENNReal.ofReal (1 / w.2 ^ 3)) = ∫⁻ w in K_core, F w * ENNReal.ofReal (1 / w.2 ^ 3) := by
    rw [← Measure.restrict_restrict_of_subset hKsub, ← lintegral_indicator hKc.measurableSet]
    exact setLIntegral_congr_fun bkH3_isOpen.measurableSet fun w _ => by by_cases hw : w ∈ K_core <;> simp [hw]
  have hRHS2 : (∫⁻ w in K_core, F w * ENNReal.ofReal (1 / w.2 ^ 3)) =
      ∫⁻ w in K_core, ENNReal.ofReal ((∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) / w.2 ^ 3) :=
    setLIntegral_congr_fun hKc.measurableSet fun w hw => by
      dsimp only [F]; rw [indicator_of_mem (hKsub hw), ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_one_div]
  rw [← hRHS2, ← hRHS1, ← hunf1]
  refine setLIntegral_mono_ae' hD₁.1 (Eventually.of_forall fun z hz => ?_)
  have hzb := hD₁.2.1 hz; gcongr
  by_cases hzk : z ∈ bkCoreOrbit K_core
  · obtain ⟨γ₀, hγ₀⟩ := mem_iUnion.mp hzk.2
    have hγ₀' : bkH3Act γ₀.val z ∈ K_core := hγ₀
    have heq_sum : (∑ x : BKAppendixQuotient q, G (bkH3Act (bkCosetRep q x).val z)) = F z := by
      dsimp only [F]; rw [indicator_of_mem hzb]
      exact Finset.sum_congr rfl fun x _ => by dsimp only [G]; rw [indicator_of_mem ((bkCoreOrbit_inv (bkCosetRep q x) hzb).mpr hzk), ← sq]; rfl
    rw [heq_sum, ← hF_inv γ₀ hzb, ← indicator_of_mem hγ₀' F]
    exact le_tsum (f := fun g : bkAppendixH3Subgroup 1 => K_core.indicator F (bkH3Act g.val z)) γ₀
  · rw [Finset.sum_eq_zero fun x _ => indicator_of_notMem (mt (bkCoreOrbit_inv (bkCosetRep q x) hzb).mp hzk) _]; exact zero_le

private theorem bkH3_core_mass_le_fibre_sum (q : ℕ) [NeZero q]
    {D₁ D K_core : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D) (hKc : IsCompact K_core) (hKsub : K_core ⊆ bkH3)
    {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3) (hgInv : bkH3Invariant (bkAppendixH3Subgroup q) g)
    (hgL2 : IntegrableOn (fun z => g z * g z / z.2 ^ 3) D) :
    let K_q := {z ∈ D | ∃ γ : bkAppendixH3Subgroup 1, bkH3Act γ.val z ∈ K_core}
    (∫ z in K_q, g z * g z / z.2 ^ 3) ≤ 2 * ∫ z in K_core, (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x ^ 2) / z.2 ^ 3 := by
  intro K_q; let _ := h3Level_countable 1
  have hK_orb_m : MeasurableSet (bkCoreOrbit K_core) :=
    bkH3_isOpen.measurableSet.inter (MeasurableSet.iUnion fun γ => hKc.measurableSet.preimage (measurable_bkH3Act γ.val))
  have hKq_eq : K_q = D ∩ bkCoreOrbit K_core := by
    ext z; simp only [K_q, bkCoreOrbit, mem_inter_iff, mem_iUnion, mem_preimage, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hD.2.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  have hKqm : MeasurableSet K_q := hKq_eq ▸ hD.1.inter hK_orb_m
  let G : BKH3Coordinates → ℝ≥0∞ := (bkCoreOrbit K_core).indicator fun z => ENNReal.ofReal (g z * g z)
  have hGm : Measurable G := by
    have heq : G = (bkCoreOrbit K_core).indicator (bkH3.indicator fun z => ENNReal.ofReal (g z * g z)) := by
      funext z; by_cases hz : z ∈ bkCoreOrbit K_core
      · simp [G, indicator_of_mem hz, indicator_of_mem hz.1]
      · simp [G, indicator_of_notMem hz]
    rw [heq]; exact (bkH3_measurable_indicator_of_contOn (hg.continuousOn.mul hg.continuousOn)).indicator hK_orb_m
  have hunf := bkH3_level_q_unfold_D1_lintegral q hD₁ hD hGm (fun k z hz => by
    have h1 := bkCoreOrbit_inv (K_core := K_core) ⟨k.val, h3Level_le q k.property⟩ hz
    by_cases hzk : z ∈ bkCoreOrbit K_core
    · dsimp only [G]; rw [indicator_of_mem (h1.mpr hzk), indicator_of_mem hzk, hgInv k z hz]
    · dsimp only [G]; rw [indicator_of_notMem (mt h1.mp hzk), indicator_of_notMem hzk])
  have hLHS_Kq : (∫⁻ z in K_q, ENNReal.ofReal (g z * g z / z.2 ^ 3)) = ∫⁻ z in D, G z * ENNReal.ofReal (1 / z.2 ^ 3) := by
    rw [hKq_eq, inter_comm, ← Measure.restrict_restrict hK_orb_m, ← lintegral_indicator hK_orb_m]
    exact setLIntegral_congr_fun hD.1 fun z _ => by
      by_cases hzk : z ∈ bkCoreOrbit K_core
      · dsimp only [G]; rw [indicator_of_mem hzk, indicator_of_mem hzk, ← ENNReal.ofReal_mul (mul_self_nonneg _), mul_one_div]
      · dsimp only [G]; rw [indicator_of_notMem hzk, indicator_of_notMem hzk, zero_mul]
  have h2le : (2 : ℝ≥0∞) * (∫⁻ z in K_q, ENNReal.ofReal (g z * g z / z.2 ^ 3)) ≤
      (4 : ℝ≥0∞) * ∫⁻ w in K_core, ENNReal.ofReal ((∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) / w.2 ^ 3) := by
    rw [hLHS_Kq, hunf]
    calc (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ≥0∞) * _
        ≤ (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) * ∫⁻ w in K_core, ENNReal.ofReal ((∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) / w.2 ^ 3)) := by
          gcongr
          · exact_mod_cast bkH3StabMult_le_two _
          · exact bkH3_core_orbit_lintegral_le q hD₁ hKc hKsub hg hgInv
      _ = (4 : ℝ≥0∞) * _ := by rw [← mul_assoc]; norm_num
  have hInt_Kc : IntegrableOn (fun w => (∑ x : BKAppendixQuotient q, bkAppendixFibre q g w x ^ 2) / w.2 ^ 3) K_core :=
    (((continuousOn_finsetSum _ fun x _ => (bkFibre_contDiffOn g hg x).continuousOn.pow 2).div
      (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hKsub).integrableOn_compact hKc
  have hInt_Kq : IntegrableOn (fun z => g z * g z / z.2 ^ 3) K_q := hgL2.mono_set (hKq_eq ▸ inter_subset_left)
  have hKc_lt := bkH3_lintegral_lt_top_of_integrable hKc.measurableSet (fun _ hw => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_pos (hKsub hw) 3).le) hInt_Kc
  have htr := (ENNReal.toReal_le_toReal (lt_of_le_of_lt h2le (ENNReal.mul_lt_top (by norm_num) hKc_lt)).ne (ENNReal.mul_lt_top (by norm_num) hKc_lt).ne).mpr h2le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hKqm] with z hz; exact div_nonneg (mul_self_nonneg _) (pow_pos (hD.2.1 hz.1) 3).le) hInt_Kq.1,
      integral_eq_lintegral_of_nonneg_ae (by filter_upwards [ae_restrict_mem hKc.measurableSet] with w hw; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_pos (hKsub hw) 3).le) hInt_Kc.1]
  linarith

private theorem bkH3_tube_energy_overlap (q : ℕ) [NeZero q]
    {D₁ D K_core : Set BKH3Coordinates} (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D) (hKc : IsCompact K_core) (hKsub : K_core ⊆ bkH3)
    {M_ov : ℕ} (hMov : bkHasTubeOverlap D₁ K_core M_ov)
    {φ g : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z) (hg : ContDiffOn ℝ ∞ g bkH3) (hgInv : bkH3Invariant (bkAppendixH3Subgroup q) g)
    (hInt_u : IntegrableOn (fun z => φ z ^ 2 * bkH3EnergyDensity (fun w => g w / φ w) z) D) :
    let u := fun w => g w / φ w
    (∫ p in bkGeneratorTube K_core, ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤
      (2 * (M_ov : ℝ)) * ∫ z in D, φ z ^ 2 * bkH3EnergyDensity u z := by
  intro u; have hu : ContDiffOn ℝ ∞ u bkH3 := hg.div hφ fun z hz => (hφPos z hz).ne'
  have huInv : bkH3Invariant (bkAppendixH3Subgroup q) u := fun k z hz => by dsimp [u]; rw [hgInv k z hz, hφInv ⟨k.val, h3Level_le q k.property⟩ z hz]
  obtain ⟨hGu_c, hGu_inv⟩ := bkH3GradSq_cont_inv hu huInv
  let H (z : BKH3Coordinates) : ℝ := φ z ^ 2 * bkH3GradSq u z
  have hHc : ContinuousOn H bkH3 := (hφ.continuousOn.pow 2).mul hGu_c
  have hHnn : ∀ z ∈ bkH3, 0 ≤ H z := fun _ _ => mul_nonneg (sq_nonneg _) (bkH3GradSq_nonneg u _)
  have hHinv : bkH3Invariant (bkAppendixH3Subgroup q) H := fun k z hz => by dsimp [H]; rw [hφInv ⟨k.val, h3Level_le q k.property⟩ z hz, hGu_inv k z hz]
  have hHeq_D : EqOn (fun z => φ z ^ 2 * bkH3EnergyDensity u z) (fun z => H z / z.2 ^ 3) D := fun z hz => by
    dsimp [H]; rw [bkH3EnergyDensity_eq_gradSq u (hD.2.1 hz), ← mul_div_assoc]
  obtain ⟨hI, hE⟩ := bkH3_level_q_unfold_D1_nonneg q hD₁ hD hHc hHnn hHinv
  have hS_eq : EqOn (fun p => ∑ x : BKAppendixQuotient q, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p)
      (fun p => (∑ x : BKAppendixQuotient q, bkAppendixFibre q H p x) / p.2 ^ 3) (bkGeneratorTube K_core) := fun p hp => by
    have hpb := bkGeneratorTube_subset hKsub hp; dsimp only; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [bkH3EnergyDensity_eq_gradSq _ hpb, ← mul_div_assoc]; congr 1; dsimp [H]
    rw [show φ p = φ (bkH3Act (bkCosetRep q x).val p) from (hφInv (bkCosetRep q x) p hpb).symm]
    change φ (bkH3Act (bkCosetRep q x).val p) ^ 2 * bkH3GradSq (fun w => u (bkH3Act (bkCosetRep q x).val w)) p =
      φ (bkH3Act (bkCosetRep q x).val p) ^ 2 * bkH3GradSq u (bkH3Act (bkCosetRep q x).val p)
    rw [bkH3GradSq_comp_act (bkCosetRep q x).val hpb ((hu.differentiableOn (by simp) _ (bkH3Act_mem _ hpb)).differentiableAt (bkH3_isOpen.mem_nhds (bkH3Act_mem _ hpb)))]
  have hov := hMov (continuousOn_finsetSum _ fun x _ => hHc.comp (bkH3Act_contDiffOn _).continuousOn fun _ hz => bkH3Act_mem _ hz)
    (fun p hp => Finset.sum_nonneg fun x _ => hHnn _ (bkH3Act_mem _ hp)) (bkAppendixFibre_sum_invariant hHinv) (hI.mp (hInt_u.congr_fun hHeq_D hD.1))
  have hs1 : (1 : ℝ) ≤ (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) := by exact_mod_cast bkH3StabMult_pos _
  have hS_nn : 0 ≤ ∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) / z.2 ^ 3 :=
    setIntegral_nonneg hD₁.1 fun z hz => div_nonneg (Finset.sum_nonneg fun x _ => hHnn _ (bkH3Act_mem _ (hD₁.2.1 hz))) (pow_pos (hD₁.2.1 hz) 3).le
  rw [setIntegral_congr_fun (bkGeneratorTube_isCompact hKc hKsub).measurableSet hS_eq, setIntegral_congr_fun hD.1 hHeq_D]
  calc (∫ p in bkGeneratorTube K_core, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H p x) / p.2 ^ 3)
      ≤ (M_ov : ℝ) * ∫ z in D₁, (∑ x : BKAppendixQuotient q, bkAppendixFibre q H z x) / z.2 ^ 3 := hov
    _ ≤ (M_ov : ℝ) * (2 * ∫ z in D, H z / z.2 ^ 3) := mul_le_mul_of_nonneg_left (by nlinarith [hE, hs1, hS_nn]) (Nat.cast_nonneg _)
    _ = (2 * (M_ov : ℝ)) * ∫ z in D, H z / z.2 ^ 3 := by ring

theorem bkH3_fibre_mean_zero_core_energy (q : ℕ) [NeZero q]
    {δ ε L m_tube M_K : ℝ} {M_ov : ℕ} {D₁ D K_core : Set BKH3Coordinates}
    (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup q) D)
    (hKc : IsCompact K_core) (hKsub : K_core ⊆ bkH3) (hKne : K_core.Nonempty)
    (hε : 0 < ε) (hm_tube : 0 < m_tube) (hMK : 0 < M_K) (hgap : HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z) (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z)
    (hm_le : ∀ p ∈ bkGeneratorTube K_core, m_tube ≤ φ p ^ 2) (hMK_ge : ∀ z ∈ K_core, φ z ^ 2 ≤ M_K)
    (hspeed : bkHasGenSpeed K_core L) (hMov : bkHasTubeOverlap D₁ K_core M_ov)
    {g : BKH3Coordinates → ℝ} (hg : ContDiffOn ℝ ∞ g bkH3) (hgInv : bkH3Invariant (bkAppendixH3Subgroup q) g)
    (hgL2 : IntegrableOn (fun z => g z * g z / z.2 ^ 3) D) (hgEn : IntegrableOn (bkH3EnergyDensity g) D)
    (hgMean : ∀ z ∈ bkH3, (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x) = 0) :
    let K_q := {z ∈ D | ∃ γ : bkAppendixH3Subgroup 1, bkH3Act γ.val z ∈ K_core}
    (∫ z in K_q, g z * g z / z.2 ^ 3) ≤
      (2 * M_K * L ^ 2 * (M_ov : ℝ) / (ε * m_tube)) * ((∫ z in D, bkH3EnergyDensity g z) - δ * (2 - δ) * bkH3ScalarProduct D g g) := by
  intro K_q; let u (w : BKH3Coordinates) : ℝ := g w / φ w
  have hu : ContDiffOn ℝ ∞ u bkH3 := hg.div hφ fun z hz => (hφPos z hz).ne'
  have huInv : bkH3Invariant (bkAppendixH3Subgroup q) u := fun k z hz => by dsimp [u]; rw [hgInv k z hz, hφInv ⟨k.val, h3Level_le q k.property⟩ z hz]
  obtain ⟨hInt_u, hgs_le⟩ := bkH3_ground_energy_quotient_eigen q δ hD hφ hφInv hφPos hφEigen hg hgInv hgL2 hgEn
  set E_exc := (∫ z in D, bkH3EnergyDensity g z) - δ * (2 - δ) * bkH3ScalarProduct D g g
  let μ := (volume.restrict K_core).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
  have hvar := bkUnitTube_variance_uniform hKc hKsub hKne hgap hm_tube hφ hm_le hspeed hu huInv
    ((bkH3_tube_energy_overlap q hD₁ hD hKc hKsub hMov hφ hφInv hφPos hg hgInv hInt_u).trans (mul_le_mul_of_nonneg_left hgs_le (by positivity)))
  have hvar_eq (z : BKH3Coordinates) (hz : z ∈ K_core) : (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x ^ 2) = φ z ^ 2 * bkAppendixFibreVariance q u z := by
    have hzb := hKsub hz; have hφne : φ z ≠ 0 := (hφPos z hzb).ne'
    have hux (x : BKAppendixQuotient q) : bkAppendixFibre q u z x = bkAppendixFibre q g z x / φ z := by
      change g (bkH3Act (bkCosetRep q x).val z) / φ (bkH3Act (bkCosetRep q x).val z) = _; rw [hφInv (bkCosetRep q x) z hzb]; rfl
    have husum : (∑ x : BKAppendixQuotient q, bkAppendixFibre q u z x) = 0 := by simp_rw [hux, ← Finset.sum_div, hgMean z hzb, zero_div]
    unfold bkAppendixFibreVariance; simp_rw [husum, zero_div, sub_zero, hux, div_pow, ← Finset.sum_div]; field_simp [hφne]
  have hm_w : Measurable (fun z : BKH3Coordinates => ENNReal.ofReal (1 / z.2 ^ 3)) := (measurable_const.div (measurable_snd.pow_const 3)).ennreal_ofReal
  have hdens : (∫ z, bkAppendixFibreVariance q u z ∂μ) = ∫ z in K_core, bkAppendixFibreVariance q u z / z.2 ^ 3 := by
    rw [show μ = (volume.restrict K_core).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun hKc.measurableSet fun z hz => by have hzpos : 0 < z.2 := hKsub hz; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
  have hKc_le : (∫ z in K_core, (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x ^ 2) / z.2 ^ 3) ≤ M_K * ∫ z, bkAppendixFibreVariance q u z ∂μ := by
    rw [hdens, ← integral_const_mul]
    have hInt1 : IntegrableOn (fun z => (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x ^ 2) / z.2 ^ 3) K_core :=
      (((continuousOn_finsetSum _ fun x _ => (bkFibre_contDiffOn g hg x).continuousOn.pow 2).div
        (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hKsub).integrableOn_compact hKc
    have hInt2 : IntegrableOn (fun z => bkAppendixFibreVariance q u z / z.2 ^ 3) K_core :=
      (((continuousOn_finsetSum _ fun x _ => ((bkFibre_contDiffOn u hu x).continuousOn.sub
        ((continuousOn_finsetSum _ fun y _ => (bkFibre_contDiffOn u hu y).continuousOn).div_const _)).pow 2).div
        (continuous_snd.pow 3).continuousOn fun _ hz => pow_ne_zero 3 (ne_of_gt hz)).mono hKsub).integrableOn_compact hKc
    refine setIntegral_mono_on hInt1 (hInt2.const_mul M_K) hKc.measurableSet fun z hz => ?_
    rw [hvar_eq z hz, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hMK_ge z hz) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_pos (hKsub hz) 3).le)
  have hvar_div : (∫ z, bkAppendixFibreVariance q u z ∂μ) ≤ (L ^ 2 * (M_ov : ℝ) / (ε * m_tube)) * E_exc := by
    rw [show (L ^ 2 * (M_ov : ℝ) / (ε * m_tube)) * E_exc = ((L ^ 2 * (M_ov : ℝ) / m_tube) * E_exc) / ε by field_simp [hε.ne', hm_tube.ne']]
    exact (le_div_iff₀' hε).mpr (hvar.trans_eq (by ring))
  calc (∫ z in K_q, g z * g z / z.2 ^ 3)
      ≤ 2 * ∫ z in K_core, (∑ x : BKAppendixQuotient q, bkAppendixFibre q g z x ^ 2) / z.2 ^ 3 := bkH3_core_mass_le_fibre_sum q hD₁ hD hKc hKsub hg hgInv hgL2
    _ ≤ 2 * (M_K * ∫ z, bkAppendixFibreVariance q u z ∂μ) := mul_le_mul_of_nonneg_left hKc_le (by norm_num)
    _ ≤ 2 * (M_K * ((L ^ 2 * (M_ov : ℝ) / (ε * m_tube)) * E_exc)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_div hMK.le) (by norm_num)
    _ = (2 * M_K * L ^ 2 * (M_ov : ℝ) / (ε * m_tube)) * E_exc := by ring

/-! ### Section 5: Main combinatorial-to-geometric spectral gap transfer -/

/-- A uniform Dirichlet gap for the finite images and a positive normalized
ground state at level one give a uniform Rayleigh gap on the orthogonal
complement of the lifted ground state at every level. -/
theorem bk_scalar_gap_of_expansion
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q],
      HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    (δ : ℝ) (hδ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁)
    (φ : BKH3Coordinates → ℝ) (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφInv : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    (hφNorm : bkH3ScalarProduct D₁ φ φ = 1)
    (hφEigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) :
    ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates),
      bkH3FundamentalDomain (bkAppendixH3Subgroup q) D →
      ∀ f : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ f bkH3 →
        bkH3Invariant (bkAppendixH3Subgroup q) f →
        IntegrableOn (fun z => f z * f z / z.2^3) D →
        IntegrableOn (bkH3EnergyDensity f) D →
        bkH3ScalarProduct D f φ = 0 →
        (δ*(2-δ)+η) * bkH3ScalarProduct D f f ≤ ∫ z in D, bkH3EnergyDensity f z := by
  obtain ⟨ε, hε, hgap_q⟩ := hgap
  have hφInt₁ : IntegrableOn (fun z => φ z * φ z / z.2 ^ 3) D₁ := by
    by_contra hni; unfold bkH3ScalarProduct at hφNorm; rw [integral_undef hni] at hφNorm; norm_num at hφNorm
  obtain ⟨η₁, hη₁, hbase⟩ := bkH3_level_one_base_gap δ hδ hδ₂ D₁ hD₁ φ hφ hφInv hφPos hφNorm hφEigen
  obtain ⟨T₀, η₀, θ₀, _, hη₀, hθ₀, hKc, hKne, hKsub, hcore⟩ := bkH3_level_q_core_concentration δ hδ hδ₂ φ hφ hφInv hφPos hφEigen
  let K_core : Set BKH3Coordinates := {z | z ∈ bkH3 ∧ h3Height z ≤ T₀}
  obtain ⟨z_max, hz_max, hMK_max⟩ := hKc.exists_isMaxOn hKne ((hφ.continuousOn.pow 2).mono hKsub)
  let M_K := φ z_max ^ 2; have hMK : 0 < M_K := sq_pos_of_pos (hφPos z_max (hKsub hz_max))
  obtain ⟨L, hL1, hspeed⟩ := bkGeneratorPath_speed_bound hKc hKsub hKne; have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have htube_ne : (bkGeneratorTube K_core).Nonempty := by
    obtain ⟨z, hz⟩ := hKne; obtain ⟨a, ha⟩ := (Finset.univ_nonempty.image _ : bkAppendixGenerators.Nonempty)
    exact ⟨bkH3Act (bkGeneratorMatrixPath a ha 0) z, mem_iUnion.mpr ⟨⟨a, ha⟩, (0, z), ⟨left_mem_Icc.mpr zero_le_one, hz⟩, rfl⟩⟩
  obtain ⟨m_tube, hm_tube, hm_le⟩ := bkH3_compact_ground_weight_min (bkGeneratorTube_isCompact hKc hKsub) htube_ne
    (hφ.continuousOn.mono (bkGeneratorTube_subset hKsub)) (fun z hz => hφPos z (bkGeneratorTube_subset hKsub hz))
  obtain ⟨M_ov, hMov_pos, hMov_all⟩ := bkH3_compact_integral_le_overlap (bkGeneratorTube_isCompact hKc hKsub) (bkGeneratorTube_subset hKsub)
  let C_perp := 2 * M_K * L ^ 2 * (M_ov : ℝ) / (ε * m_tube)
  have hC_perp : 0 < C_perp := by have hMov_r : (0 : ℝ) < (M_ov : ℝ) := Nat.cast_pos.mpr hMov_pos; positivity
  let η_perp := min η₀ (θ₀ / C_perp); have hη_perp : 0 < η_perp := lt_min hη₀ (div_pos hθ₀ hC_perp)
  refine ⟨min η₁ η_perp, lt_min hη₁ hη_perp, fun q _ D hD f hf hfInv hfL2 hfEn horth => ?_⟩
  obtain ⟨havg_cd, havg_inv⟩ := bkFibreAvg_smooth_inv hf hfInv
  obtain ⟨hperp_cd, hperp_inv, hperp_mean⟩ := bkFibrePerp_props hf hfInv
  obtain ⟨havg_L2, hperp_L2, hL2_split, havg_En, hperp_En, hEn_split⟩ := bkFibre_L2_energy_split q hD₁ hD hf hfInv hfL2 hfEn
  have hgap_avg := hbase (bkFibreAvg q f) havg_cd havg_inv havg_L2 havg_En (bkFibreAvg_orth q hD₁ hD hφ hφInv hφInt₁ hf hfInv hfL2 horth)
  have havg_nn : 0 ≤ bkH3ScalarProduct D₁ (bkFibreAvg q f) (bkFibreAvg q f) :=
    setIntegral_nonneg hD₁.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD₁.2.1 hz) 3).le
  have hp_nn : 0 ≤ bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) :=
    setIntegral_nonneg hD.1 fun _ hz => div_nonneg (mul_self_nonneg _) (pow_pos (hD.2.1 hz) 3).le
  have hgap_perp : (δ * (2 - δ) + η_perp) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
      ∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z := by
    by_cases hray : (∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z) ≤ (δ * (2 - δ) + η₀) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f)
    · have h1 := (hcore q D hD).2.2 (bkFibrePerp q f) hperp_cd hperp_inv hperp_L2 hperp_En hray
      have h2 := bkH3_fibre_mean_zero_core_energy q hD₁ hD hKc hKsub hKne hε hm_tube hMK (hgap_q q)
        hφ hφInv hφPos hφEigen hm_le (fun z hz => hMK_max hz) hspeed (fun h1 h2 h3 h4 => hMov_all hD₁ h1 h2 h3 h4)
        hperp_cd hperp_inv hperp_L2 hperp_En hperp_mean
      have h3 : (θ₀ / C_perp) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
          (∫ z in D, bkH3EnergyDensity (bkFibrePerp q f) z) - δ * (2 - δ) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC_perp]; exact (h1.trans h2).trans_eq (by ring)
      have h4 : (δ * (2 - δ) + η_perp) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) ≤
          (δ * (2 - δ) + θ₀ / C_perp) * bkH3ScalarProduct D (bkFibrePerp q f) (bkFibrePerp q f) :=
        mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right _ _)) hp_nn
      linarith
    · exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left _ _)) hp_nn).trans (le_of_not_ge hray)
  have h1 := (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_left η₁ η_perp)) havg_nn).trans hgap_avg
  have h2 := (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right η₁ η_perp)) hp_nn).trans hgap_perp
  rw [hL2_split, hEn_split, mul_add]
  have hα_nn : 0 ≤ (bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * (Fintype.card (BKAppendixQuotient q) : ℝ) / 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hα_nn
  linarith [show (δ * (2 - δ) + min η₁ η_perp) * (((bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) *
      (Fintype.card (BKAppendixQuotient q) : ℝ) / 2) * bkH3ScalarProduct D₁ (bkFibreAvg q f) (bkFibreAvg q f)) =
    ((bkH3StabMult (bkAppendixH3Subgroup q) : ℝ) * (Fintype.card (BKAppendixQuotient q) : ℝ) / 2) *
      ((δ * (2 - δ) + min η₁ η_perp) * bkH3ScalarProduct D₁ (bkFibreAvg q f) (bkFibreAvg q f)) by ring]

end Kontorovich.ApollonianLocalGlobal
