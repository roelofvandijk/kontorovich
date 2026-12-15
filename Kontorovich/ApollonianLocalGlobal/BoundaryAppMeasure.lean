module

public import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
public import Kontorovich.ApollonianLocalGlobal.BoundaryAppPatterson
public import Kontorovich.ApollonianLocalGlobal.BoundaryAppConical
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.ChamberMoves
import Kontorovich.ApollonianLocalGlobal.H3Normalizer
import Kontorovich.ApollonianLocalGlobal.H3Proper
import Kontorovich.ApollonianLocalGlobal.SpinPoleCusp
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sullivan uniqueness on the conical limit set, unweighted Patterson–Sullivan
weak limit, and the Stratmann–Velani global measure formula (thick + rank-1 cusp)
for `Γ = bkAppendixH3Subgroup 1`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology BoundedContinuousFunction

/-! ### Section 1: Sullivan Uniqueness on the Conical Limit Set -/

private lemma conicalLimitSet_measurableSet (A : BisectorCartan) :
    MeasurableSet (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) := by
  have heq : conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst =
      ⋂ n : ℕ, ⋃ g : bkAppendixH3Subgroup 1,
        if (n : ℝ) ≤ A.radial g.val then
          bisectorCap (A.left g.val) (apollonianConicalConst * Real.exp (-A.radial g.val))
        else ∅ := by
    ext z; simp only [conicalLimitSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h n; obtain ⟨g, hg1, hg2⟩ := h n
      exact ⟨g, by simpa [hg1, bisectorCap, dist_comm] using hg2⟩
    · intro h R; obtain ⟨n, hn⟩ := exists_nat_ge R; obtain ⟨g, hg⟩ := h n
      by_cases hng : (n : ℝ) ≤ A.radial g.val
      · simp only [hng, ite_true, bisectorCap] at hg
        exact ⟨g, hn.trans hng, by simpa [dist_comm] using hg⟩
      · simp [hng] at hg
  rw [heq]
  have : Countable (bkAppendixH3Subgroup 1) :=
    boundary_orbit_countable _ A (spin_height_finite 1)
  refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => ?_
  split_ifs <;> [exact Metric.isOpen_ball.measurableSet; exact MeasurableSet.empty]

private lemma measure_compl_eq_zero_of_eq_one {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    {S : Set BisectorSphere} (hS : MeasurableSet S) (h1 : ν S = 1) : ν Sᶜ = 0 := by
  have htot := measure_union (μ := ν) disjoint_compl_right hS.compl
  rw [Set.union_compl_self, measure_univ, h1] at htot
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (htot.symm.trans (add_zero 1).symm)

private lemma shadow_closedBall_compare (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    (ν₁ ν₂ : Measure BisectorSphere) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₁)
    (h₂ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₂) :
    ∃ K : ℝ, 0 < K ∧
      ∀ z ∈ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst,
        ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ρ < η ∧
          ν₂ (Metric.closedBall z (5 * ρ)) ≤ ENNReal.ofReal K * ν₁ (Metric.closedBall z ρ) := by
  obtain ⟨_, ε₀, c₀, hε₀, hc₀, hcompl⟩ := conformal_not_dirac_complement_pos ν₁ h₁
  let C₀ := apollonianConicalConst
  have hC₀ : 0 < C₀ := by norm_num [C₀, apollonianConicalConst, apollonianThickHeight]
  let R₀ : ℝ := max C₀ (4 / ε₀ + 1) + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [le_max_left C₀ (4 / ε₀ + 1)]
  have hC₀_le : C₀ ≤ R₀ := by dsimp [R₀]; linarith [le_max_left C₀ (4 / ε₀ + 1)]
  have hε_le : 4 / ε₀ + 1 ≤ R₀ := by dsimp [R₀]; linarith [le_max_right C₀ (4 / ε₀ + 1)]
  let Klo : ℝ := (2 : ℝ) ^ (-δ) * c₀
  let Khi : ℝ := (1 + (13 * R₀) ^ 2 / 4) ^ δ
  have hKlo : 0 < Klo := by dsimp [Klo]; positivity
  have hKhi : 0 < Khi := by dsimp [Khi]; positivity
  refine ⟨Khi / Klo, div_pos hKhi hKlo, fun z hz η hη => ?_⟩
  obtain ⟨g, hR, hdist⟩ := hz (Real.log (2 * R₀ / η) + 1)
  let e := Real.exp (-A.radial g.val)
  have he : 0 < e := Real.exp_pos _
  refine ⟨2 * R₀ * e, by positivity, ?_, ?_⟩
  · have hexp : e < η / (2 * R₀) :=
      calc e < Real.exp (-Real.log (2 * R₀ / η)) := Real.exp_lt_exp.mpr (by linarith)
        _ = η / (2 * R₀) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    simpa [mul_div_cancel₀ _ (by positivity : (2 * R₀) ≠ 0)] using
      mul_lt_mul_of_pos_left hexp (by positivity : 0 < 2 * R₀)
  · have hsub1 : bisectorCap (A.left g.val) ((4 / ε₀ + 1) * e) ⊆ Metric.closedBall z (2 * R₀ * e) := fun y hy => by
      have htr := dist_triangle y (A.left g.val) z; rw [dist_comm (A.left g.val) z] at htr
      change dist y (A.left g.val) < _ at hy; change dist y z ≤ _; nlinarith
    have hsub2 : Metric.closedBall z (5 * (2 * R₀ * e)) ⊆ bisectorCap (A.left g.val) (13 * R₀ * e) := fun y hy => by
      have htr := dist_triangle y z (A.left g.val)
      change dist y z ≤ _ at hy; change dist y (A.left g.val) < _; nlinarith
    have hlow1 : Klo * Real.exp (-δ * A.radial g.val) ≤ (ν₁ (Metric.closedBall z (2 * R₀ * e))).toReal :=
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcompl _) (by positivity))
        (Real.exp_pos _).le).trans (conformal_cartan_shadow_ge A hδ h₁ g hε₀)).trans
        (ENNReal.toReal_mono (measure_ne_top ν₁ _) (measure_mono hsub1))
    have hhi2 : (ν₂ (Metric.closedBall z (5 * (2 * R₀ * e)))).toReal ≤ Khi * Real.exp (-δ * A.radial g.val) :=
      (ENNReal.toReal_mono (measure_ne_top ν₂ _) (measure_mono hsub2)).trans
        (conformal_cartan_shadow_le A hδ h₂ g (by positivity))
    have hreal : (ν₂ (Metric.closedBall z (5 * (2 * R₀ * e)))).toReal ≤
        (Khi / Klo) * (ν₁ (Metric.closedBall z (2 * R₀ * e))).toReal := by
      have hm := mul_le_mul_of_nonneg_left hlow1 (div_nonneg hKhi.le hKlo.le)
      have heq : (Khi / Klo) * (Klo * Real.exp (-δ * A.radial g.val)) = Khi * Real.exp (-δ * A.radial g.val) := by
        field_simp [hKlo.ne']
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν₂ _), ← ENNReal.ofReal_toReal (measure_ne_top ν₁ _),
      ← ENNReal.ofReal_mul (div_nonneg hKhi.le hKlo.le)]
    exact ENNReal.ofReal_le_ofReal hreal

private lemma conformal_le_const_mul_open (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    (ν₁ ν₂ : Measure BisectorSphere) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₁)
    (h₂ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₂)
    (hc₂ : ν₂ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ U : Set BisectorSphere, IsOpen U → ν₂ U ≤ ENNReal.ofReal K * ν₁ U := by
  obtain ⟨K, hK, hball⟩ := shadow_closedBall_compare A hδ ν₁ ν₂ h₁ h₂
  refine ⟨K, hK, fun U hU => ?_⟩
  let S := U ∩ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst
  have hchoice : ∀ z : BisectorSphere, ∃ ρ : ℝ,
      z ∈ S → 0 < ρ ∧ ρ ≤ 1 ∧ Metric.closedBall z ρ ⊆ U ∧
        ν₂ (Metric.closedBall z (5 * ρ)) ≤ ENNReal.ofReal K * ν₁ (Metric.closedBall z ρ) := fun z => by
    by_cases hz : z ∈ S
    · obtain ⟨rU, hrU, hsubU⟩ := Metric.isOpen_iff.mp hU z hz.1
      obtain ⟨ρ, hρ0, hρlt, hcomp⟩ := hball z hz.2 (min (rU / 2) 1) (lt_min (half_pos hrU) zero_lt_one)
      exact ⟨ρ, fun _ => ⟨hρ0, (hρlt.trans_le (min_le_right _ _)).le,
        (Metric.closedBall_subset_ball (by linarith [hρlt.trans_le (min_le_left _ _)])).trans hsubU, hcomp⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose ρ hρ using hchoice
  obtain ⟨u, huS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S id ρ 1 (fun z hz => (hρ z hz).2.1) 5 (by norm_num)
  have : Countable u := ((hdisj.mono fun z => Metric.ball_subset_closedBall).countable_of_isOpen
    (fun _ _ => Metric.isOpen_ball) (fun z hz => ⟨z, Metric.mem_ball_self (hρ z (huS hz)).1⟩)).to_subtype
  have hS_sub : S ⊆ ⋃ w : u, Metric.closedBall w.1 (5 * ρ w.1) := fun z hz => by
    obtain ⟨w, hwu, hzw⟩ := hcov z hz
    exact Set.mem_iUnion.mpr ⟨⟨w, hwu⟩, hzw (Metric.mem_closedBall_self (hρ z hz).1.le)⟩
  have hU_eq : ν₂ U = ν₂ S := le_antisymm (by
    have hcompl0 := measure_compl_eq_zero_of_eq_one (conicalLimitSet_measurableSet A) hc₂
    calc ν₂ U ≤ ν₂ (S ∪ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst)ᶜ) :=
          measure_mono fun z hz => by
            by_cases hc : z ∈ conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst <;>
              simp [S, hz, hc]
      _ ≤ ν₂ S + ν₂ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst)ᶜ := measure_union_le _ _
      _ = ν₂ S := by rw [hcompl0, add_zero]) (measure_mono Set.inter_subset_left)
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun w : u => Metric.closedBall w.1 (ρ w.1)) :=
    fun a b hab => hdisj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
  calc ν₂ U = ν₂ S := hU_eq
    _ ≤ ν₂ (⋃ w : u, Metric.closedBall w.1 (5 * ρ w.1)) := measure_mono hS_sub
    _ ≤ ∑' w : u, ν₂ (Metric.closedBall w.1 (5 * ρ w.1)) := measure_iUnion_le _
    _ ≤ ∑' w : u, ENNReal.ofReal K * ν₁ (Metric.closedBall w.1 (ρ w.1)) :=
        Summable.tsum_le_tsum (fun w => (hρ w.1 (huS w.2)).2.2.2)
          CompleteLattice.summable CompleteLattice.summable
    _ = ENNReal.ofReal K * ∑' w : u, ν₁ (Metric.closedBall w.1 (ρ w.1)) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal K * ν₁ (⋃ w : u, Metric.closedBall w.1 (ρ w.1)) := by
        rw [measure_iUnion hdisj_sub (fun _ => Metric.isClosed_closedBall.measurableSet)]
    _ ≤ ENNReal.ofReal K * ν₁ U := by
        gcongr; exact Set.iUnion_subset fun w => (hρ w.1 (huS w.2)).2.2.1

private lemma conformal_absolutelyContinuous (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    (ν₁ ν₂ : Measure BisectorSphere) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₁)
    (h₂ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₂)
    (hc₂ : ν₂ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1) :
    ν₂ ≪ ν₁ := by
  obtain ⟨K, hK, hopen⟩ := conformal_le_const_mul_open A hδ ν₁ ν₂ h₁ h₂ hc₂
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK).ne'
  have hle : ∀ s : Set BisectorSphere, ν₂ s ≤ ENNReal.ofReal K * ν₁ s := fun s => by
    rw [s.measure_eq_iInf_isOpen ν₁]
    have hinf : (ENNReal.ofReal K)⁻¹ * ν₂ s ≤ ⨅ (U) (_ : s ⊆ U) (_ : IsOpen U), ν₁ U :=
      le_iInf fun U => le_iInf fun hsU => le_iInf fun hU => by
        calc (ENNReal.ofReal K)⁻¹ * ν₂ s
            ≤ (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * ν₁ U) := by
              gcongr; exact (measure_mono hsU).trans (hopen U hU)
          _ = ν₁ U := by rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 ENNReal.ofReal_ne_top, one_mul]
    calc ν₂ s = ENNReal.ofReal K * ((ENNReal.ofReal K)⁻¹ * ν₂ s) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ ENNReal.ofReal K * ⨅ (U) (_ : s ⊆ U) (_ : IsOpen U), ν₁ U := by gcongr
  exact Measure.AbsolutelyContinuous.mk fun s _ hs => by
    have h0 := hle s; rw [hs, mul_zero] at h0; exact le_antisymm h0 zero_le

private lemma conformal_restrict_invariant {δ : ℝ} {ν : Measure BisectorSphere}
    [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    {E : Set BisectorSphere} (hE : MeasurableSet E) (hE0 : ν E ≠ 0)
    (hinv : ∀ u : bkAppendixH3Subgroup 1, boundarySphereAction u.val ⁻¹' E = E) :
    let μ : Measure BisectorSphere := (ν E)⁻¹ • ν.restrict E
    IsProbabilityMeasure μ ∧ boundaryAngularConformal (bkAppendixH3Subgroup 1) δ μ := by
  intro μ
  refine ⟨⟨by simp [μ, ENNReal.inv_mul_cancel hE0 (measure_ne_top ν E)]⟩, fun u f => ?_⟩
  let K : BisectorSphere → ℝ := fun z => psKernel δ (boundaryShiftPoint u.val) z.val
  have hp : boundaryShiftPoint u.val ∈ bkH3 :=
    bkH3Act_mem u.val (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  have hKc : Continuous K := boundary_poisson_continuous δ _ hp
  have hmap : Measure.map (boundarySphereAction u.val) (ν.restrict E) =
      (ν.restrict E).withDensity (fun z => ENNReal.ofReal (K z)) := by
    ext A hA
    rw [Measure.map_apply (boundarySphereAction_continuous u.val).measurable hA,
      Measure.restrict_apply ((boundarySphereAction_continuous u.val).measurable hA),
      ← hinv u, ← Set.preimage_inter,
      ← Measure.map_apply (boundarySphereAction_continuous u.val).measurable (hA.inter hE),
      boundary_conformal_map_sphere hν u, withDensity_apply _ (hA.inter hE),
      withDensity_apply _ hA, Measure.restrict_restrict hA, hinv u]
  have hEq : (∫ z, f (boundaryProjectorAction u.val (spinLine z)) ∂(ν.restrict E)) =
      ∫ z, K z * f (spinLine z) ∂(ν.restrict E) := by
    have hrew : (fun z => f (boundaryProjectorAction u.val (spinLine z))) =
        fun z => (f ∘ spinLine) (boundarySphereAction u.val z) :=
      funext fun z => by simp [spinLine_boundarySphereAction]
    rw [hrew, ← integral_map (boundarySphereAction_continuous u.val).measurable.aemeasurable
        (f.continuous.comp boundary_spinLine_continuous).aestronglyMeasurable,
      hmap, integral_withDensity_eq_integral_toReal_smul hKc.measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only; rw [ENNReal.toReal_ofReal (show 0 ≤ K z from (Real.exp_pos _).le), smul_eq_mul]; rfl)
  change ∫ z, f (boundaryProjectorAction u.val (spinLine z)) ∂((ν E)⁻¹ • ν.restrict E) =
    ∫ z, K z * f (spinLine z) ∂((ν E)⁻¹ • ν.restrict E)
  rw [integral_smul_measure, integral_smul_measure, hEq]

private lemma conformal_ergodic (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (hcon : ν (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1)
    {E : Set BisectorSphere} (hE : MeasurableSet E)
    (hinv : ∀ u : bkAppendixH3Subgroup 1, boundarySphereAction u.val ⁻¹' E = E) :
    ν E = 0 ∨ ν E = 1 := by
  by_contra h; push Not at h; obtain ⟨hE0, hE1⟩ := h
  have hEc0 : ν Eᶜ ≠ 0 := fun hc => by
    have hsum := measure_union (μ := ν) disjoint_compl_right hE.compl
    rw [Set.union_compl_self, measure_univ, hc, add_zero] at hsum; exact hE1 hsum.symm
  obtain ⟨hP1, hC1⟩ := conformal_restrict_invariant hν hE hE0 hinv
  obtain ⟨hP2, hC2⟩ := conformal_restrict_invariant hν hE.compl hEc0 (fun u => by rw [Set.preimage_compl, hinv u])
  let μ₁ : Measure BisectorSphere := (ν E)⁻¹ • ν.restrict E
  let μ₂ : Measure BisectorSphere := (ν Eᶜ)⁻¹ • ν.restrict Eᶜ
  have : IsProbabilityMeasure μ₁ := hP1
  have : IsProbabilityMeasure μ₂ := hP2
  let Cset := conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst
  have hcon1 : μ₁ Cset = 1 := by
    have hcompl0 := measure_compl_eq_zero_of_eq_one (conicalLimitSet_measurableSet A) hcon
    have hE_eq : ν (Cset ∩ E) = ν E :=
      le_antisymm (measure_mono Set.inter_subset_right) (by
        calc ν E ≤ ν ((Cset ∩ E) ∪ Csetᶜ) :=
              measure_mono fun x hx => by by_cases hc : x ∈ Cset <;> simp [hx, hc]
          _ ≤ ν (Cset ∩ E) + ν Csetᶜ := measure_union_le _ _
          _ = ν (Cset ∩ E) := by rw [hcompl0, add_zero])
    change (ν E)⁻¹ * ν.restrict E Cset = 1
    rw [Measure.restrict_apply' hE, hE_eq, ENNReal.inv_mul_cancel hE0 (measure_ne_top ν E)]
  have hac : μ₁ ≪ μ₂ := conformal_absolutelyContinuous A hδ μ₂ μ₁ hC2 hC1 hcon1
  have h2E : μ₂ E = 0 := by
    change (ν Eᶜ)⁻¹ * ν.restrict Eᶜ E = 0
    rw [Measure.restrict_apply hE, Set.inter_compl_self, measure_empty, mul_zero]
  have h1E : μ₁ E = 1 := by
    change (ν E)⁻¹ * ν.restrict E E = 1
    rw [Measure.restrict_apply hE, Set.inter_self, ENNReal.inv_mul_cancel hE0 (measure_ne_top ν E)]
  exact one_ne_zero (h1E ▸ hac h2E)

private lemma conformal_rnDeriv_invariant {δ : ℝ}
    {ν₁ ν₂ : Measure BisectorSphere} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₁)
    (h₂ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₂)
    (hac : ν₂ ≪ ν₁) (u : bkAppendixH3Subgroup 1) :
    (fun z => ν₂.rnDeriv ν₁ (boundarySphereAction u.val z)) =ᵐ[ν₁] ν₂.rnDeriv ν₁ := by
  let ρ := ν₂.rnDeriv ν₁
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ν₂ ν₁
  let v := u⁻¹; let T := boundarySphereAction v.val; let Tinv := boundarySphereAction u.val
  have hTTinv (z : BisectorSphere) : Tinv (T z) = z := by
    dsimp [T, Tinv, v]; rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]
  let K : BisectorSphere → ℝ≥0∞ := fun z => ENNReal.ofReal (psKernel δ (boundaryShiftPoint v.val) z.val)
  have hp : boundaryShiftPoint v.val ∈ bkH3 :=
    bkH3Act_mem v.val (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  have hKm : Measurable K := (boundary_poisson_continuous δ _ hp).measurable.ennreal_ofReal
  have hway1 : Measure.map T ν₂ = ν₁.withDensity (fun z => ρ z * K z) := by
    rw [boundary_conformal_map_sphere h₂ v, ← Measure.withDensity_rnDeriv_eq ν₂ ν₁ hac]
    exact (withDensity_mul ν₁ hρm hKm).symm
  have hway2 : Measure.map T ν₂ = ν₁.withDensity (fun z => K z * ρ (Tinv z)) := by
    ext A hA
    rw [Measure.map_apply (boundarySphereAction_continuous v.val).measurable hA,
      ← Measure.withDensity_rnDeriv_eq ν₂ ν₁ hac,
      withDensity_apply _ ((boundarySphereAction_continuous v.val).measurable hA),
      withDensity_apply _ hA]
    have hl : (∫⁻ z in T ⁻¹' A, ρ z ∂ν₁) = ∫⁻ z, (A.indicator (ρ ∘ Tinv)) (T z) ∂ν₁ := by
      rw [← lintegral_indicator ((boundarySphereAction_continuous v.val).measurable hA)]
      exact lintegral_congr fun z => by by_cases hz : T z ∈ A <;> simp [T, Set.indicator, hz, hTTinv z]
    rw [hl, ← lintegral_map (hρm.comp (boundarySphereAction_continuous u.val).measurable |>.indicator hA)
        (boundarySphereAction_continuous v.val).measurable,
      boundary_conformal_map_sphere h₁ v,
      lintegral_withDensity_eq_lintegral_mul ν₁ hKm
        (hρm.comp (boundarySphereAction_continuous u.val).measurable |>.indicator hA),
      ← lintegral_indicator hA]
    exact lintegral_congr fun w => by by_cases hw : w ∈ A <;> simp [Tinv, Set.indicator, hw]
  have hae := (withDensity_eq_iff_of_sigmaFinite (hρm.mul hKm).aemeasurable
    (hKm.mul (hρm.comp (boundarySphereAction_continuous u.val).measurable)).aemeasurable).mp
    (hway1.symm.trans hway2)
  filter_upwards [hae] with z hz
  dsimp only [Pi.mul_apply, Function.comp_apply] at hz
  rw [mul_comm (ρ z)] at hz
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).mp hz).symm

private lemma conformal_ae_inv_zero_or_one (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (hcon : ν (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1)
    {S : Set BisectorSphere} (hS : MeasurableSet S)
    (hS_inv : ∀ u : bkAppendixH3Subgroup 1, ∀ᵐ z ∂ν, boundarySphereAction u.val z ∈ S ↔ z ∈ S) :
    ν S = 0 ∨ ν S = 1 := by
  have : Countable (bkAppendixH3Subgroup 1) :=
    boundary_orbit_countable _ A (spin_height_finite 1)
  let S' : Set BisectorSphere := ⋂ u : bkAppendixH3Subgroup 1, boundarySphereAction u.val ⁻¹' S
  have hS'm : MeasurableSet S' :=
    MeasurableSet.iInter fun u => (boundarySphereAction_continuous u.val).measurable hS
  have hS'inv : ∀ v : bkAppendixH3Subgroup 1, boundarySphereAction v.val ⁻¹' S' = S' := fun v => by
    ext z; simp only [S', Set.mem_preimage, Set.mem_iInter]
    exact ⟨fun h u => by
        have hu := h (u * v⁻¹)
        rw [← boundarySphereAction_mul] at hu
        simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hu,
      fun h u => by rw [← boundarySphereAction_mul]; exact h (u * v)⟩
  have hEq : (S' : Set BisectorSphere) =ᵐ[ν] S := by
    filter_upwards [ae_all_iff.mpr hS_inv] with z hz
    simp only [S', Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h => (hz 1).mp (h 1), fun h u => (hz u).mpr h⟩
  rw [← measure_congr hEq]
  exact conformal_ergodic A hδ hν hcon hS'm hS'inv

private lemma conformal_conical_unique (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    (ν₁ ν₂ : Measure BisectorSphere) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₁)
    (h₂ : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν₂)
    (hc₁ : ν₁ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1)
    (hc₂ : ν₂ (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1) :
    ν₁ = ν₂ := by
  have hac : ν₂ ≪ ν₁ := conformal_absolutelyContinuous A hδ ν₁ ν₂ h₁ h₂ hc₂
  let ρ := ν₂.rnDeriv ν₁
  have hρm : Measurable ρ := Measure.measurable_rnDeriv ν₂ ν₁
  have hInt : ∫⁻ z, ρ z ∂ν₁ = 1 := by
    have h := congrArg (fun μ : Measure BisectorSphere => μ Set.univ)
      (Measure.withDensity_rnDeriv_eq ν₂ ν₁ hac)
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
  have hno_strict (f g : BisectorSphere → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
      (hIf : ∫⁻ z, f z ∂ν₁ = 1) (hIg : ∫⁻ z, g z ∂ν₁ = 1)
      (hlt : ν₁ {z | f z < g z} = 1) : False := by
    have hSm : MeasurableSet {z | f z < g z} := measurableSet_lt hf hg
    have hae : ∀ᵐ z ∂ν₁, f z < g z := by
      rw [ae_iff]; exact measure_compl_eq_zero_of_eq_one hSm hlt
    have hpos : 0 < ∫⁻ z, (g z - f z) ∂ν₁ := by
      change 0 < ∫⁻ z, (g - f) z ∂ν₁
      rw [lintegral_pos_iff_support (hg.sub hf)]
      have h1 : (0 : ℝ≥0∞) < ν₁ {z | f z < g z} := by rw [hlt]; exact zero_lt_one
      exact lt_of_lt_of_le h1 (measure_mono fun z hz => (tsub_pos_of_lt hz).ne')
    have hadd : (∫⁻ z, f z ∂ν₁) + ∫⁻ z, (g z - f z) ∂ν₁ = ∫⁻ z, g z ∂ν₁ := by
      rw [← lintegral_add_left hf]
      exact lintegral_congr_ae (hae.mono fun z hz => add_tsub_cancel_of_le hz.le)
    rw [hIf, hIg] at hadd
    have hlt1 : (1 : ℝ≥0∞) < 1 + ∫⁻ z, (g z - f z) ∂ν₁ :=
      ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'
    rw [hadd] at hlt1; exact lt_irrefl _ hlt1
  have hle1 : ∀ᵐ z ∂ν₁, ρ z ≤ 1 := by
    have h01 := conformal_ae_inv_zero_or_one A hδ h₁ hc₁ (measurableSet_lt measurable_const hρm) fun u => by
      filter_upwards [conformal_rnDeriv_invariant h₁ h₂ hac u] with z hz
      change (1 : ℝ≥0∞) < ρ (boundarySphereAction u.val z) ↔ (1 : ℝ≥0∞) < ρ z
      dsimp only [ρ]; rw [hz]
    rcases h01 with h0 | h1
    · rw [ae_iff]; simpa using h0
    · exact (hno_strict (fun _ => 1) ρ measurable_const hρm (by simp) hInt h1).elim
  have hge1 : ∀ᵐ z ∂ν₁, 1 ≤ ρ z := by
    have h01 := conformal_ae_inv_zero_or_one A hδ h₁ hc₁ (measurableSet_lt hρm measurable_const) fun u => by
      filter_upwards [conformal_rnDeriv_invariant h₁ h₂ hac u] with z hz
      change ρ (boundarySphereAction u.val z) < (1 : ℝ≥0∞) ↔ ρ z < (1 : ℝ≥0∞)
      dsimp only [ρ]; rw [hz]
    rcases h01 with h0 | h1
    · rw [ae_iff]; simpa using h0
    · exact (hno_strict ρ (fun _ => 1) hρm measurable_const hInt (by simp) h1).elim
  have h1ae : ρ =ᵐ[ν₁] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [hle1, hge1] with z h1 h2 using le_antisymm h1 h2
  calc ν₁ = ν₁.withDensity (fun _ => (1 : ℝ≥0∞)) := (withDensity_one (μ := ν₁)).symm
    _ = ν₁.withDensity ρ := withDensity_congr_ae h1ae.symm
    _ = ν₂ := Measure.withDensity_rnDeriv_eq ν₂ ν₁ hac

/-! ### Section 2: Unweighted Patterson Cluster & Full Weak Limit -/

private def pattersonData_of_unweighted_cluster (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (μ : ProbabilityMeasure BisectorSphere)
    (hclust : MapClusterPt μ (𝓝[>] (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A))
      (boundaryAngularProbability (bkAppendixH3Subgroup 1) A hδ)) :
    { P : PattersonData (bkAppendixH3Subgroup 1) A // P.ν₀ = μ } := by
  letI : Countable (bkAppendixH3Subgroup 1) :=
    boundary_orbit_countable _ A (spin_height_finite 1)
  have hU_ex := mapClusterPt_iff_ultrafilter.mp hclust
  let U : Ultrafilter ℝ := Classical.choose hU_ex
  have hU_spec := Classical.choose_spec hU_ex
  have hU_le : (U : Filter ℝ) ≤ 𝓝[>] (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) := hU_spec.1
  have hlim := (boundary_angular_tendsto_iff (bkAppendixH3Subgroup 1) A hδ μ U hU_le).mp hU_spec.2
  refine ⟨⟨fun _ => 1, (U : Filter ℝ), μ, inferInstance, hU_le,
    fun _ => zero_lt_one, fun _ _ _ => le_rfl, fun _ => le_rfl,
    fun _ => by simp,
    fun ε hε => ⟨1, le_rfl, fun x y _ hxy => by
      simpa using Real.one_le_exp (mul_nonneg hε.le (sub_nonneg.mpr hxy))⟩,
    fun s hs => by simpa using boundary_series_summable (bkAppendixH3Subgroup 1) A hδ hs,
    by simpa using apollonian_critical_diverges A,
    fun φ => (hlim φ.toContinuousMap).congr fun s => by simp [div_eq_inv_mul],
    boundary_mapClusterPt_conformal _ A (spin_height_finite 1) hδ
      (apollonian_critical_diverges A) μ hclust,
    boundary_mapClusterPt_supported _ A (spin_height_finite 1) hδ
      (apollonian_critical_diverges A) μ hclust⟩, rfl⟩

private lemma exists_apollonian_patterson_sullivan (A : BisectorCartan)
    (hd₁ : 1 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) :
    ∃ ν : ProbabilityMeasure BisectorSphere,
      bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A
        (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) ν ∧
      boundaryAngularConformal (bkAppendixH3Subgroup 1)
        (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) ν ∧
      (ν : Measure BisectorSphere).support ⊆
        boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A ∧
      (ν : Measure BisectorSphere) (parabolicFixedSet (bkAppendixH3Subgroup 1)) = 0 := by
  have hδ : 0 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A := zero_lt_one.trans hd₁
  obtain ⟨ν₀, _, hclust₀⟩ := isCompact_univ.exists_mapClusterPt
    (f := 𝓝[>] (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A))
    (u := boundaryAngularProbability (bkAppendixH3Subgroup 1) A hδ) (by simp)
  obtain ⟨P₀, hP₀⟩ := pattersonData_of_unweighted_cluster A hδ ν₀ hclust₀
  have hcon₀ : (ν₀ : Measure BisectorSphere)
      (conicalLimitSet (bkAppendixH3Subgroup 1) A apollonianConicalConst) = 1 :=
    hP₀ ▸ apollonian_conical_full_measure A P₀
  have hconf₀ : boundaryAngularConformal (bkAppendixH3Subgroup 1)
      (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) ν₀ := hP₀ ▸ P₀.h_conf
  have hps : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A
      (bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) ν₀ := by
    apply boundary_ps_of_conformal_cluster_uniqueness _ A (spin_height_finite 1) hδ
      (apollonian_critical_diverges A) ν₀
    intro μ hclust hconf
    obtain ⟨P, hP⟩ := pattersonData_of_unweighted_cluster A hδ μ hclust
    exact Subtype.ext (conformal_conical_unique A hδ μ ν₀ hconf hconf₀
      (hP ▸ apollonian_conical_full_measure A P) hcon₀)
  exact ⟨ν₀, hps, hconf₀, hP₀ ▸ P₀.h_supp, hP₀ ▸ apollonian_parabolic_measure_zero A P₀⟩

/-! ### Section 3: Thick-Part & Rank-1 Cusp Global Measure Formula -/

private lemma thick_ray_cap_bound (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (z : BisectorSphere) {t : ℝ} (ht : 0 < t) (g : bkAppendixH3Subgroup 1)
    (hg : h3Height (bkH3Act g.val⁻¹ (boundaryRayPoint z t)) ≤ apollonianThickHeight) :
    let H := apollonianThickHeight
    let R := 2 * H * (3 * H + 1)
    (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
      ((1 + R ^ 2 / 4) ^ δ * (2 * H) ^ δ) * (Real.exp (-t * δ) * Real.exp (-0 * (δ - 0))) := by
  intro H R
  have hH : 0 < H := by norm_num [H, apollonianThickHeight]
  have hcmp := height_return_cartan_compare A ht.le (by norm_num [H, apollonianThickHeight]) g.val hg
  have hexp_neg : Real.exp (-t) ≤ 2 * H * Real.exp (-A.radial g.val) := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcmp.1 (Real.exp_pos (-t)).le) (Real.exp_pos (-A.radial g.val)).le
    have hc1 : Real.exp (-t) * Real.exp (A.radial g.val) * Real.exp (-A.radial g.val) = Real.exp (-t) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hc2 : Real.exp (-t) * (2 * H * Real.exp t) * Real.exp (-A.radial g.val) =
        2 * H * Real.exp (-A.radial g.val) := by
      calc _ = 2 * H * (Real.exp (-t) * Real.exp t) * Real.exp (-A.radial g.val) := by ring
        _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    linarith
  have hsub : bisectorCap z (Real.exp (-t)) ⊆
      bisectorCap (A.left g.val) (R * Real.exp (-A.radial g.val)) := fun y hy => by
    have htr := dist_triangle y z (A.left g.val)
    change dist y z < _ at hy; change dist y (A.left g.val) < _
    calc dist y (A.left g.val) < (3 * H + 1) * Real.exp (-t) := by linarith [hcmp.2.2]
      _ ≤ (3 * H + 1) * (2 * H * Real.exp (-A.radial g.val)) := mul_le_mul_of_nonneg_left hexp_neg (by positivity)
      _ = R * Real.exp (-A.radial g.val) := by dsimp [R]; ring
  have hrad_exp : Real.exp (-δ * A.radial g.val) ≤ (2 * H) ^ δ * Real.exp (-t * δ) := by
    have h1 : Real.exp t * (2 * H)⁻¹ ≤ Real.exp (A.radial g.val) := by
      have hm := mul_le_mul_of_nonneg_right hcmp.2.1 (by positivity : 0 ≤ (2 * H)⁻¹)
      rwa [mul_comm (2 * H), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at hm
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hδ.le)
    rw [Real.mul_rpow (Real.exp_pos t).le (by positivity), ← Real.exp_mul, ← Real.exp_mul,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv] at hr
    simpa [mul_comm t (-δ), mul_comm δ t, neg_mul, mul_comm (A.radial g.val) (-δ),
      mul_comm ((2 * H) ^ δ)] using hr
  have hcap := (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)).trans
    (conformal_cartan_shadow_le A hδ hν g (by positivity))
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  calc (ν (bisectorCap z (Real.exp (-t)))).toReal
      ≤ (1 + R ^ 2 / 4) ^ δ * Real.exp (-δ * A.radial g.val) := hcap
    _ ≤ (1 + R ^ 2 / 4) ^ δ * ((2 * H) ^ δ * Real.exp (-t * δ)) :=
        mul_le_mul_of_nonneg_left hrad_exp (by positivity)
    _ = (1 + R ^ 2 / 4) ^ δ * (2 * H) ^ δ * Real.exp (-t * δ) := by ring

private lemma hyperbolicAction_spinLine_trace (h : BisectorSL2) (v : BisectorSphere) :
    let X := bisectorHyperbolicAction h (spinLine v)
    X.trace.re = orbitalPair (bkH3Act h⁻¹ (0, 1)) (spinLine v) ∧
      0 < X.trace.re ∧ spinLine (boundarySphereAction h v) = ((X.trace.re⁻¹ : ℝ) : ℂ) • X := by
  intro X
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hcov : orbitalPair (bkH3Act h (bkH3Act h⁻¹ (0, 1))) X =
      orbitalPair (bkH3Act h⁻¹ (0, 1)) (spinLine v) := by
    have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction h Y).det = Y.det := by
      simp [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose, h.det_coe]
    have hadd : bisectorHyperbolicAction h (h3Chart (bkH3Act h⁻¹ (0, 1))) + X =
        bisectorHyperbolicAction h (h3Chart (bkH3Act h⁻¹ (0, 1)) + spinLine v) := by
      simp [X, bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
    rw [orbitalPair, h3Chart_action h (bkH3Act_mem _ ho), hadd, hd, hd, hd, orbitalPair]
  rw [← bkH3Act_mul _ _ ho, mul_inv_cancel, bkH3Act_one ho, orbitalPair_origin_eq_trace] at hcov
  have hpos : 0 < X.trace.re := by
    rw [hcov, orbitalPair_line _ (bkH3Act_mem _ ho)]
    exact div_pos (ps_q_pos _ (bkH3Act_mem _ ho)) (bkH3Act_mem _ ho)
  have hHerm : Xᴴ = X := by
    simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian v]
  have hIm : X.trace.im = 0 := by
    have h0 : (X 0 0).im = 0 := by
      have := congrArg (fun M : BisectorMatrix => (M 0 0).im) hHerm; simp at this; linarith
    have h1 : (X 1 1).im = 0 := by
      have := congrArg (fun M : BisectorMatrix => (M 1 1).im) hHerm; simp at this; linarith
    simp [Matrix.trace_fin_two, h0, h1]
  refine ⟨hcov, hpos, ?_⟩
  rw [spinLine_boundarySphereAction, boundaryProjectorAction,
    show X.trace = (X.trace.re : ℂ) from Complex.ext rfl hIm, Complex.ofReal_inv]
  simp [X]

private lemma psKernel_covariant_general (δ : ℝ) {u : BKH3Coordinates} (hu : u ∈ bkH3)
    (h : BisectorSL2) (v : BisectorSphere) :
    psKernel δ (bkH3Act h⁻¹ u) v.val =
      psKernel δ (bkH3Act h⁻¹ (0, 1)) v.val *
        psKernel δ u (boundarySphereAction h v).val := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  obtain ⟨hc, hc_pos, hline⟩ := hyperbolicAction_spinLine_trace h v
  have hpair : orbitalPair (bkH3Act h⁻¹ u) (spinLine v) =
      orbitalPair (bkH3Act h⁻¹ (0, 1)) (spinLine v) *
        orbitalPair u (spinLine (boundarySphereAction h v)) := by
    have hcov : orbitalPair (bkH3Act h (bkH3Act h⁻¹ u)) (bisectorHyperbolicAction h (spinLine v)) =
        orbitalPair (bkH3Act h⁻¹ u) (spinLine v) := by
      have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction h Y).det = Y.det := by
        simp [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose, h.det_coe]
      have hadd : bisectorHyperbolicAction h (h3Chart (bkH3Act h⁻¹ u)) +
          bisectorHyperbolicAction h (spinLine v) =
          bisectorHyperbolicAction h (h3Chart (bkH3Act h⁻¹ u) + spinLine v) := by
        simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
      rw [orbitalPair, h3Chart_action h (bkH3Act_mem _ hu), hadd, hd, hd, hd, orbitalPair]
    rw [← bkH3Act_mul _ _ hu, mul_inv_cancel, bkH3Act_one hu] at hcov
    rw [hline, orbitalPair_scale, hcov, ← hc, mul_inv_cancel_left₀ hc_pos.ne']
  have h1 : 0 < orbitalPair (bkH3Act h⁻¹ (0, 1)) (spinLine v) := hc ▸ hc_pos
  have h2 : 0 < orbitalPair u (spinLine (boundarySphereAction h v)) := by
    rw [orbitalPair_line _ hu]; exact div_pos (ps_q_pos _ hu) hu
  have h3 : 0 < orbitalPair (bkH3Act h⁻¹ u) (spinLine v) := by
    rw [orbitalPair_line _ (bkH3Act_mem _ hu)]
    exact div_pos (ps_q_pos _ (bkH3Act_mem _ hu)) (bkH3Act_mem _ hu)
  rw [← orbitalPair_ratio _ (bkH3Act_mem _ hu), ← orbitalPair_ratio _ (bkH3Act_mem _ ho),
    ← orbitalPair_ratio _ hu, abs_of_pos h1, abs_of_pos h2, abs_of_pos h3,
    hpair, Real.mul_rpow h1.le h2.le]

private def cuspSym (s : Fin 6) (b : Bool) : BisectorSL2 :=
  apollonianCuspBase s * (if b then bkH3HalfTranslation else 1)

private def cuspPushMeasure (δ : ℝ) (ν : Measure BisectorSphere) (h : BisectorSL2) :
    Measure BisectorSphere :=
  Measure.map (boundarySphereAction h)
    (ν.withDensity (fun v => ENNReal.ofReal (psKernel δ (bkH3Act h⁻¹ (0, 1)) v.val)))

private lemma cuspPushMeasure_isFinite (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (h : BisectorSL2) : IsFiniteMeasure (cuspPushMeasure δ ν h) := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hc := boundary_poisson_continuous δ (bkH3Act h⁻¹ (0, 1)) (bkH3Act_mem _ ho)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have : IsFiniteMeasure (ν.withDensity (fun v => ENNReal.ofReal (psKernel δ (bkH3Act h⁻¹ (0, 1)) v.val))) :=
    isFiniteMeasure_withDensity (((lintegral_mono fun v => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB v (Set.mem_univ _)))).trans_lt (by
        rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _))).ne)
  exact Measure.isFiniteMeasure_map _ _

private lemma cuspPushMeasure_integral (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (h : BisectorSL2) {φ : BisectorSphere → ℝ} (hφ : Continuous φ) :
    (∫ w, φ w ∂cuspPushMeasure δ ν h) =
      ∫ v, psKernel δ (bkH3Act h⁻¹ (0, 1)) v.val * φ (boundarySphereAction h v) ∂ν := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hKc := boundary_poisson_continuous δ (bkH3Act h⁻¹ (0, 1)) (bkH3Act_mem _ ho)
  rw [cuspPushMeasure, integral_map (boundarySphereAction_continuous h).measurable.aemeasurable
      hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hKc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun v => by
    dsimp only; rw [ENNReal.toReal_ofReal (show 0 ≤ psKernel δ _ _ from (Real.exp_pos _).le), smul_eq_mul])

private lemma cuspPushMeasure_poisson (δ : ℝ) (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (h : BisectorSL2) {u : BKH3Coordinates} (hu : u ∈ bkH3) :
    psPoissonIntegral δ ν (bkH3Act h⁻¹ u) = psPoissonIntegral δ (cuspPushMeasure δ ν h) u := by
  rw [psPoissonIntegral, psPoissonIntegral,
    cuspPushMeasure_integral δ ν h (boundary_poisson_continuous δ u hu)]
  exact integral_congr_ae (.of_forall fun v => psKernel_covariant_general δ hu h v)

private def northShiftSL2 : BisectorSL2 :=
  ⟨!![1, 4; 0, 1], by norm_num [Matrix.det_fin_two]⟩

private lemma northShiftSL2_mem : northShiftSL2 ∈ bkAppendixH3Subgroup 1 := by
  rw [spin_level_one]
  refine ⟨bkAppendixGenerator 0,
    Subgroup.subset_closure (Finset.mem_image.mpr ⟨(0, false, false), Finset.mem_univ _, rfl⟩), ?_⟩
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [northShiftSL2, bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map,
      bkAppendixGenerator, bkAppendixMatrix, RingHom.mapMatrix_apply]
  exact map_natCast GaussianInt.toComplex 4

private lemma northShiftSL2_zpow (n : ℤ) :
    ((northShiftSL2 ^ n : BisectorSL2) : BisectorMatrix) = !![1, (4 * n : ℂ); 0, 1] := by
  have hnat (m : ℕ) : ((northShiftSL2 ^ m : BisectorSL2) : BisectorMatrix) = !![1, (4 * m : ℂ); 0, 1] := by
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [northShiftSL2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    have hmul : ((northShiftSL2 ^ (m + 1) : BisectorSL2) : BisectorMatrix) *
        !![1, -(4 * ((m + 1 : ℕ) : ℂ)); 0, 1] = 1 := by
      rw [hnat (m + 1)]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hL : (((northShiftSL2 ^ (m + 1) : BisectorSL2)⁻¹ : BisectorSL2) : BisectorMatrix) *
        ((northShiftSL2 ^ (m + 1) : BisectorSL2) : BisectorMatrix) = 1 := by
      change (((northShiftSL2 ^ (m + 1))⁻¹ * northShiftSL2 ^ (m + 1) : BisectorSL2) : BisectorMatrix) = 1
      simp
    have hinv : (((northShiftSL2 ^ (m + 1) : BisectorSL2)⁻¹ : BisectorSL2) : BisectorMatrix) =
        !![1, -(4 * ((m + 1 : ℕ) : ℂ)); 0, 1] := by
      calc _ = _ * (((northShiftSL2 ^ (m + 1) : BisectorSL2) : BisectorMatrix) *
              !![1, -(4 * ((m + 1 : ℕ) : ℂ)); 0, 1]) := by rw [hmul, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
    rw [zpow_negSucc, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.cast_negSucc]; ring

private lemma cuspSym_inv_conj_mem_level_one (s : Fin 6) (b : Bool) {a : BisectorSL2}
    (ha : a ∈ bkAppendixH3Subgroup 1) :
    (cuspSym s b)⁻¹ * a * cuspSym s b ∈ bkAppendixH3Subgroup 1 := by
  have h1 := apollonianCuspBase_inv_conj_mem s ha
  cases b
  · simpa [cuspSym] using h1
  · have h2 : bkH3HalfTranslation⁻¹ * ((apollonianCuspBase s)⁻¹ * a * apollonianCuspBase s) *
        bkH3HalfTranslation ∈ bkAppendixH3Subgroup 1 := by
      apply (bkH3HalfTranslation_conj_mem_iff _).mp; convert h1 using 1; group
    simpa [cuspSym, mul_assoc] using (by convert h2 using 1; group)

private lemma cuspPushMeasure_conformal_zpowers {δ : ℝ} {ν : Measure BisectorSphere}
    [IsFiniteMeasure ν] (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (s : Fin 6) (b : Bool) :
    boundaryAngularConformal (Subgroup.zpowers northShiftSL2) δ
      (cuspPushMeasure δ ν (cuspSym s b)) := by
  let h := cuspSym s b
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hKc := boundary_poisson_continuous δ (bkH3Act h⁻¹ (0, 1)) (bkH3Act_mem _ ho)
  intro k f
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp k.property
  let γ : bkAppendixH3Subgroup 1 := ⟨h⁻¹ * k.val * h, by
    rw [← hn]; exact cuspSym_inv_conj_mem_level_one s b (Subgroup.zpow_mem _ northShiftSL2_mem n)⟩
  have hkh : k.val * h = h * γ.val := by dsimp [γ]; group
  have hf1 : Continuous (fun w : BisectorSphere => f (boundaryProjectorAction k.val (spinLine w))) := by
    rw [show (fun w : BisectorSphere => f (boundaryProjectorAction k.val (spinLine w))) =
        fun w => f (spinLine (boundarySphereAction k.val w)) from
        funext fun w => by rw [spinLine_boundarySphereAction]]
    exact f.continuous.comp (boundary_spinLine_continuous.comp (boundarySphereAction_continuous k.val))
  have hf2 : Continuous (fun w : BisectorSphere =>
      psKernel δ (boundaryShiftPoint k.val) w.val * f (spinLine w)) :=
    (boundary_poisson_continuous δ _ (bkH3Act_mem k.val ho)).mul (f.continuous.comp boundary_spinLine_continuous)
  rw [cuspPushMeasure_integral δ ν h hf1, cuspPushMeasure_integral δ ν h hf2]
  let G : BisectorSphere → ℝ := fun x =>
    psKernel δ (bkH3Act h⁻¹ (0, 1)) (boundarySphereAction γ.val⁻¹ x).val *
      f (spinLine (boundarySphereAction h x))
  have hGc : Continuous G :=
    (hKc.comp (boundarySphereAction_continuous γ.val⁻¹)).mul
      (f.continuous.comp (boundary_spinLine_continuous.comp (boundarySphereAction_continuous h)))
  have hG_map : (∫ v, G (boundarySphereAction γ.val v) ∂ν) =
      ∫ v, psKernel δ (boundaryShiftPoint γ.val) v.val * G v ∂ν := by
    rw [← integral_map (boundarySphereAction_continuous γ.val).measurable.aemeasurable hGc.aestronglyMeasurable,
      boundary_conformal_map_sphere hν γ,
      integral_withDensity_eq_integral_toReal_smul
        (boundary_poisson_continuous δ (boundaryShiftPoint γ.val) (bkH3Act_mem γ.val ho)).measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun v => by
      dsimp only; rw [ENNReal.toReal_ofReal (show 0 ≤ psKernel δ _ _ from (Real.exp_pos _).le), smul_eq_mul])
  refine (integral_congr_ae (.of_forall fun v => ?_)).trans (hG_map.trans (integral_congr_ae (.of_forall fun v => ?_)))
  · dsimp [G]
    rw [← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one,
      ← spinLine_boundarySphereAction, ← boundarySphereAction_mul, hkh, boundarySphereAction_mul]
  · dsimp [G]
    have hc1 := psKernel_covariant_general δ (bkH3Act_mem k.val ho) h v
    have hc2 := psKernel_covariant_general δ (bkH3Act_mem h⁻¹ ho) γ.val⁻¹ v
    rw [inv_inv] at hc2
    have hact_eq : bkH3Act h⁻¹ (bkH3Act k.val (0, 1)) = bkH3Act γ.val (bkH3Act h⁻¹ (0, 1)) := by
      rw [← bkH3Act_mul _ _ ho, ← bkH3Act_mul _ _ ho]; congr 1; dsimp [γ]; group
    rw [hact_eq] at hc1
    change psKernel δ (bkH3Act γ.val (0, 1)) v.val *
        (psKernel δ (bkH3Act h⁻¹ (0, 1)) (boundarySphereAction γ.val⁻¹ v).val *
          f (spinLine (boundarySphereAction h v))) =
      psKernel δ (bkH3Act h⁻¹ (0, 1)) v.val *
        (psKernel δ (bkH3Act k.val (0, 1)) (boundarySphereAction h v).val *
          f (spinLine (boundarySphereAction h v)))
    rw [← mul_assoc, ← hc2, hc1, mul_assoc]

private lemma cuspPushMeasure_no_north {δ : ℝ} {ν : Measure BisectorSphere}
    (hpar : ν (parabolicFixedSet (bkAppendixH3Subgroup 1)) = 0) (s : Fin 6) (b : Bool) :
    ∀ᵐ w ∂(cuspPushMeasure δ ν (cuspSym s b)), w.val 2 < 1 := by
  let h := cuspSym s b
  have hq_par : boundarySphereAction h⁻¹ spinNorth ∈ parabolicFixedSet (bkAppendixH3Subgroup 1) := by
    obtain ⟨u, hu, hun, hu2, hup⟩ := exists_spin_pole_cusp spinNorth (Or.inl rfl)
    let v : BisectorSL2 := h⁻¹ * u * h
    have hL : (h : BisectorMatrix) * ((h⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
      change ((h * h⁻¹ : BisectorSL2) : BisectorMatrix) = 1; simp
    have hR : ((h⁻¹ : BisectorSL2) : BisectorMatrix) * (h : BisectorMatrix) = 1 := by
      change ((h⁻¹ * h : BisectorSL2) : BisectorMatrix) = 1; simp
    refine ⟨v, cuspSym_inv_conj_mem_level_one s b hu, fun heq => hun ?_, ?_, ?_⟩
    · have h2 : ((h * v * h⁻¹ : BisectorSL2) : BisectorMatrix) = 1 := by
        rw [show v = 1 from Subtype.ext heq, mul_one, mul_inv_cancel]; rfl
      exact (congrArg Subtype.val (show h * v * h⁻¹ = u by dsimp [v]; group)).symm.trans h2
    · have hsub : v.val - 1 = ((h⁻¹ : BisectorSL2) : BisectorMatrix) * (u.val - 1) * (h : BisectorMatrix) := by
        change ((h⁻¹ : BisectorSL2) : BisectorMatrix) * u.val * (h : BisectorMatrix) - 1 = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR]
      rw [hsub, pow_two]
      calc _ = ((h⁻¹ : BisectorSL2) : BisectorMatrix) * ((u.val - 1) * ((h : BisectorMatrix) *
                ((h⁻¹ : BisectorSL2) : BisectorMatrix)) * (u.val - 1)) * (h : BisectorMatrix) := by
              simp only [Matrix.mul_assoc]
        _ = ((h⁻¹ : BisectorSL2) : BisectorMatrix) * (u.val - 1) ^ 2 * (h : BisectorMatrix) := by
            rw [hL, Matrix.mul_one, ← pow_two]
        _ = 0 := by rw [hu2, Matrix.mul_zero, Matrix.zero_mul]
    · rw [spinLine_boundarySphereAction, boundaryProjectorAction, bisectorHyperbolicAction, Matrix.mul_smul]
      congr 1
      change (((h⁻¹ : BisectorSL2) : BisectorMatrix) * u.val * (h : BisectorMatrix)) *
          (((h⁻¹ : BisectorSL2) : BisectorMatrix) * spinLine spinNorth * ((h⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ) = _
      calc _ = ((h⁻¹ : BisectorSL2) : BisectorMatrix) * (u.val * ((h : BisectorMatrix) *
                ((h⁻¹ : BisectorSL2) : BisectorMatrix)) * spinLine spinNorth) *
                ((h⁻¹ : BisectorSL2) : BisectorMatrix)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL, Matrix.mul_one, hup]
  have hsing0 : cuspPushMeasure δ ν h {spinNorth} = 0 := by
    rw [cuspPushMeasure, Measure.map_apply (boundarySphereAction_continuous h).measurable (MeasurableSet.singleton _)]
    have hpre : boundarySphereAction h ⁻¹' {spinNorth} = {boundarySphereAction h⁻¹ spinNorth} := by
      ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hv => by rw [← hv, ← boundarySphereAction_mul, inv_mul_cancel, boundarySphereAction_one],
        by rintro rfl; rw [← boundarySphereAction_mul, mul_inv_cancel, boundarySphereAction_one]⟩
    rw [hpre, withDensity_apply _ (MeasurableSet.singleton _),
      Measure.restrict_eq_zero.mpr (measure_mono_null (Set.singleton_subset_iff.mpr hq_par) hpar),
      lintegral_zero_measure]
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hsing0
  have hge : 1 ≤ w.val 2 := not_lt.mp hw
  have hsq : w.val 0 ^ 2 + w.val 1 ^ 2 + w.val 2 ^ 2 = 1 := by
    have hn : ‖w.val‖ = 1 := (dist_zero_right _).symm.trans w.property
    have hs := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w.val
    rw [hn, Fin.sum_univ_three] at hs; simpa only [one_pow, Real.norm_eq_abs, sq_abs] using hs.symm
  have hw2 : w.val 2 = 1 := by nlinarith [sq_nonneg (w.val 0), sq_nonneg (w.val 1)]
  have hw0 : w.val 0 = 0 := by nlinarith [sq_nonneg (w.val 1)]
  have hw1 : w.val 1 = 0 := by nlinarith
  exact Set.mem_singleton_iff.mpr (Subtype.ext (by ext i; fin_cases i <;> simp [spinNorth, hw0, hw1, hw2]))

private lemma cuspSym_limit_decode_nonneg (A : BisectorCartan) (s : Fin 6) (b : Bool)
    {z : BisectorSphere} (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) (i : Fin 4) :
    0 ≤ decodeSpin (bisectorHyperbolicAction (cuspSym s b) (spinLine z)) i := by
  let τ : BisectorSL2 := if b then bkH3HalfTranslation else 1
  have hone (g : bkAppendixH3Subgroup 1) (j : Fin 4) :
      0 ≤ decodeSpin (bisectorHyperbolicAction (τ * g.val) 1) j := by
    rcases g with ⟨a, ha⟩
    have hγ' : τ * a * τ⁻¹ ∈ bkAppendixH3Subgroup 1 := by
      cases b
      · simp [τ, ha]
      · simp only [τ, ↓reduceIte]; exact (bkH3HalfTranslation_conj_mem_iff a).mpr ha
    rw [spin_level_one] at hγ'; obtain ⟨k, hk, hk_eq⟩ := hγ'
    have hH : (bisectorHyperbolicAction τ 1)ᴴ = bisectorHyperbolicAction τ 1 := by
      simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul]
    rw [show τ * a = bkAppendixSpinEmbedding k * τ by rw [hk_eq]; group,
      bisectorHyperbolicAction_mul, decodeSpin_action ⟨k, hk⟩ _ hH]
    have hM : bisectorHyperbolicAction bkH3HalfTranslation 1 = !![5, 2; 2, 1] := by
      simp only [bisectorHyperbolicAction, Matrix.mul_one, bkH3HalfTranslation_matrix]
      ext p q; fin_cases p <;> fin_cases q <;>
        norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
    apply h3_reflection_cone <;> intro r <;> cases b
    · fin_cases r <;> norm_num [τ, bisectorHyperbolicAction, decodeSpin, Matrix.one_apply]
    · change 0 ≤ decodeSpin (bisectorHyperbolicAction bkH3HalfTranslation 1) r
      rw [hM]; fin_cases r <;> norm_num [decodeSpin]
    · fin_cases r <;> norm_num [τ, bisectorHyperbolicAction, realFace, realHeight, decodeSpin, Matrix.one_apply]
    · change 0 ≤ realFace (decodeSpin (bisectorHyperbolicAction bkH3HalfTranslation 1)) r
      rw [hM]; fin_cases r <;> norm_num [realFace, realHeight, decodeSpin]
  have hlim (j : Fin 4) : 0 ≤ decodeSpin (bisectorHyperbolicAction τ (spinLine z)) j := by
    obtain ⟨U, hU, h⟩ := mapClusterPt_iff_ultrafilter.mp hz
    have H : Tendsto (fun g : bkAppendixH3Subgroup 1 => orbitalDirection A g.val)
        (U : Filter (bkAppendixH3Subgroup 1)) (𝓝 (spinLine z)) := by
      simpa only [Function.comp_def, sub_add_cancel, zero_add] using
        ((orbitalDirection_limit _ A (spin_height_finite 1)).mono_left hU).add
          ((boundary_spinLine_continuous.tendsto z).comp h)
    have hcont : Continuous (fun X : BisectorMatrix => decodeSpin (bisectorHyperbolicAction τ X) j) :=
      (by fin_cases j <;> simp only [decodeSpin] <;> fun_prop : Continuous (fun X => decodeSpin X j)).comp
        (by unfold bisectorHyperbolicAction; fun_prop)
    refine ge_of_tendsto ((hcont.tendsto (spinLine z)).comp H) (Eventually.of_forall fun g => ?_)
    have hsmul : bisectorHyperbolicAction τ (orbitalDirection A g.val) =
        (Real.exp (-A.radial g.val) : ℂ) • bisectorHyperbolicAction (τ * g.val) 1 := by
      simp only [orbitalDirection, bisectorHyperbolicAction, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_one]
    have hs (c : ℝ) (X : BisectorMatrix) : decodeSpin ((c : ℂ) • X) j = c * decodeSpin X j := by
      fin_cases j <;> simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring
    rw [Function.comp_apply, hsmul, hs]
    exact mul_nonneg (Real.exp_pos _).le (hone g j)
  have hH : (bisectorHyperbolicAction τ (spinLine z))ᴴ = bisectorHyperbolicAction τ (spinLine z) := by
    simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, spinLine_hermitian z]
  rw [cuspSym, bisectorHyperbolicAction_mul, ← encodeSpin_decodeSpin _ hH,
    apollonianCuspBase_action, decodeSpin_encodeSpin]
  exact hlim (apollonianCuspPerm s i)

private lemma cuspSym_action_imag_mem (A : BisectorCartan) (s : Fin 6) (b : Bool)
    {z : BisectorSphere} (hz : z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A)
    (hw2 : (boundarySphereAction (cuspSym s b) z).val 2 < 1) :
    0 ≤ (psL2BoundaryPlane (boundarySphereAction (cuspSym s b) z)).2 ∧
      (psL2BoundaryPlane (boundarySphereAction (cuspSym s b) z)).2 ≤ 2 := by
  let h := cuspSym s b
  let w := boundarySphereAction h z
  obtain ⟨_, htr_pos, hspin⟩ := hyperbolicAction_spinLine_trace h z
  have hdec (i : Fin 4) : decodeSpin (spinLine w) i =
      (bisectorHyperbolicAction h (spinLine z)).trace.re⁻¹ *
        decodeSpin (bisectorHyperbolicAction h (spinLine z)) i := by
    rw [hspin]
    fin_cases i <;> simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring
  have hd2 : 0 ≤ decodeSpin (spinLine w) 2 := by
    rw [hdec 2]; exact mul_nonneg (inv_nonneg.mpr htr_pos.le) (cuspSym_limit_decode_nonneg A s b hz 2)
  have hd3 : 0 ≤ decodeSpin (spinLine w) 3 := by
    rw [hdec 3]; exact mul_nonneg (inv_nonneg.mpr htr_pos.le) (cuspSym_limit_decode_nonneg A s b hz 3)
  have h3_eq : decodeSpin (spinLine w) 3 = w.val 1 / 4 := by
    norm_num [decodeSpin, spinLine, Complex.div_im, Complex.add_im, Complex.mul_im]; ring
  have h2_eq : decodeSpin (spinLine w) 2 = (1 - w.val 2) / 2 - w.val 1 / 4 := by
    norm_num [decodeSpin, spinLine, Complex.div_re, Complex.div_im, Complex.sub_re,
      Complex.add_im, Complex.mul_im]; ring
  rw [h3_eq] at hd3; rw [h2_eq] at hd2
  have hpos : 0 < 1 - w.val 2 := sub_pos.mpr hw2
  exact ⟨div_nonneg (by linarith) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩

private lemma cuspPushMeasure_strip_finite (A : BisectorCartan) {δ : ℝ} (hδ : 0 < δ)
    {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hsupp : ν.support ⊆ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A)
    (hpar : ν (parabolicFixedSet (bkAppendixH3Subgroup 1)) = 0)
    (s : Fin 6) (b : Bool) :
    psL2CuspMeasure δ (cuspPushMeasure δ ν (cuspSym s b))
      (Set.Ico (0 : ℝ) 4 ×ˢ Set.univ) < ⊤ := by
  let h := cuspSym s b
  let ν' := cuspPushMeasure δ ν h
  have : IsFiniteMeasure ν' := cuspPushMeasure_isFinite δ ν h
  have hplane : Measurable psL2BoundaryPlane := by unfold psL2BoundaryPlane; fun_prop
  have hS : MeasurableSet (Set.Ico (0 : ℝ) 4 ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ico.prod MeasurableSet.univ
  have hK_closed : IsClosed (boundarySphereAction h '' ν.support) :=
    ((Measure.isClosed_support (μ := ν)).isCompact.image (boundarySphereAction_continuous h)).isClosed
  have hae_supp : ∀ᵐ w ∂ν', w ∈ boundarySphereAction h '' ν.support := by
    rw [ae_iff]; dsimp only [ν', cuspPushMeasure]
    change (Measure.map (boundarySphereAction h) _) (boundarySphereAction h '' ν.support)ᶜ = 0
    have hsub : boundarySphereAction h ⁻¹' (boundarySphereAction h '' ν.support)ᶜ ⊆ ν.supportᶜ :=
      fun z hz hzs => hz ⟨z, hzs, rfl⟩
    have h0 : ν (boundarySphereAction h ⁻¹' (boundarySphereAction h '' ν.support)ᶜ) = 0 :=
      measure_mono_null hsub (ae_iff.mp (Measure.support_mem_ae (μ := ν)))
    rw [Measure.map_apply (boundarySphereAction_continuous h).measurable
      hK_closed.isOpen_compl.measurableSet,
      withDensity_apply _ ((boundarySphereAction_continuous h).measurable hK_closed.isOpen_compl.measurableSet),
      Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  have hae_im : ∀ᵐ w ∂ν', w.val 2 < 1 ∧ 0 ≤ (psL2BoundaryPlane w).2 ∧ (psL2BoundaryPlane w).2 ≤ 2 := by
    filter_upwards [cuspPushMeasure_no_north (δ := δ) hpar s b, hae_supp] with w hw2 hwS
    rcases hwS with ⟨z, hzs, rfl⟩
    exact ⟨hw2, cuspSym_action_imag_mem A s b (hsupp hzs) hw2⟩
  rw [psL2CuspMeasure, Measure.map_apply hplane hS, withDensity_apply _ (hplane hS)]
  have hbd : ∀ᵐ w ∂(ν'.restrict (psL2BoundaryPlane ⁻¹' (Set.Ico 0 4 ×ˢ Set.univ))),
      ENNReal.ofReal (psL2CuspWeight δ w) ≤ ENNReal.ofReal ((21 : ℝ) ^ δ) := by
    filter_upwards [ae_restrict_of_ae hae_im, ae_restrict_mem (hplane hS)] with w ⟨hw2, him0, him2⟩ hwS
    have hx0 : 0 ≤ (psL2BoundaryPlane w).1 := hwS.1.1
    have hx4 : (psL2BoundaryPlane w).1 < 4 := hwS.1.2
    have hn : ‖w.val‖ = 1 := (dist_zero_right _).symm.trans w.property
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) w.val
    rw [hn, Fin.sum_univ_three] at hsq; simp only [one_pow, Real.norm_eq_abs, sq_abs] at hsq
    have hdenom : 2 / (1 - w.val 2) = (psL2BoundaryPlane w).1 ^ 2 + (psL2BoundaryPlane w).2 ^ 2 + 1 := by
      have hne : 1 - w.val 2 ≠ 0 := (sub_pos.mpr hw2).ne'
      simp only [psL2BoundaryPlane]; field_simp [hne]; linarith
    have hle21 : 2 / (1 - w.val 2) ≤ 21 := by rw [hdenom]; nlinarith
    apply ENNReal.ofReal_le_ofReal
    rw [psL2CuspWeight, mul_comm δ, ← Real.rpow_def_of_pos (div_pos two_pos (sub_pos.mpr hw2))]
    exact Real.rpow_le_rpow (div_pos two_pos (sub_pos.mpr hw2)).le hle21 hδ.le
  calc ∫⁻ w in psL2BoundaryPlane ⁻¹' (Set.Ico 0 4 ×ˢ Set.univ), ENNReal.ofReal (psL2CuspWeight δ w) ∂ν'
      ≤ ∫⁻ _ in psL2BoundaryPlane ⁻¹' (Set.Ico 0 4 ×ˢ Set.univ), ENNReal.ofReal ((21 : ℝ) ^ δ) ∂ν' :=
        lintegral_mono_ae hbd
    _ = ENNReal.ofReal ((21 : ℝ) ^ δ) * ν' (psL2BoundaryPlane ⁻¹' (Set.Ico 0 4 ×ˢ Set.univ)) :=
        setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν' _)

private lemma cusp_rank_one_tsum_le {δ B : ℝ} (hB_series : ∀ {y a d : ℝ}, 1 ≤ y → a ∈ Set.Icc 0 1 →
      Summable (fun n : ℤ => psL2CuspTerm δ y (((n : ℝ) + a) ^ 2 + d ^ 2)) ∧
      (∑' n : ℤ, psL2CuspTerm δ y (((n : ℝ) + a) ^ 2 + d ^ 2)) ≤ B * y ^ (1 - δ))
    {u : BKH3Coordinates} (_hu : u ∈ bkH3) (hu2 : 10 < u.2) (x : ℝ × ℝ) :
    (∑' n : ℤ, ENNReal.ofReal (psL2CuspTerm δ u.2
        ((u.1.re - (x.1 + 4 * (n : ℝ))) ^ 2 + (u.1.im - x.2) ^ 2))) ≤
      ENNReal.ofReal (4 ^ (-δ) * B * (u.2 / 4) ^ (1 - δ)) := by
  let α : ℝ := (x.1 - u.1.re) / 4
  let m : ℤ := ⌊α⌋; let a : ℝ := α - m
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le α), by linarith [Int.lt_floor_add_one α]⟩
  obtain ⟨hsum_s, hbd_s⟩ := hB_series (y := u.2 / 4) (by linarith) ha (d := (u.1.im - x.2) / 4)
  have hscale (n : ℤ) : psL2CuspTerm δ u.2 ((u.1.re - (x.1 + 4 * (n : ℝ))) ^ 2 + (u.1.im - x.2) ^ 2) =
      4 ^ (-δ) * psL2CuspTerm δ (u.2 / 4) ((((n + m : ℤ) : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2) := by
    dsimp only [psL2CuspTerm]
    have hnum : u.2 / ((u.1.re - (x.1 + 4 * (n : ℝ))) ^ 2 + (u.1.im - x.2) ^ 2 + u.2 ^ 2) =
        (4 : ℝ)⁻¹ * ((u.2 / 4) / ((((n + m : ℤ) : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2 + (u.2 / 4) ^ 2)) := by
      have h1 : (((n + m : ℤ) : ℝ) + a) = (x.1 + 4 * (n : ℝ) - u.1.re) / 4 := by
        dsimp [a, α]; push_cast; ring
      rw [h1]
      have hd1 : 0 < (u.1.re - (x.1 + 4 * (n : ℝ))) ^ 2 + (u.1.im - x.2) ^ 2 + u.2 ^ 2 := by positivity
      have hd2 : 0 < ((x.1 + 4 * (n : ℝ) - u.1.re) / 4) ^ 2 + ((u.1.im - x.2) / 4) ^ 2 + (u.2 / 4) ^ 2 := by
        positivity
      field_simp [hd1.ne', hd2.ne']; ring
    rw [hnum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_eq_inv_rpow]
  have hsum_F : Summable (fun n : ℤ => psL2CuspTerm δ u.2
      ((u.1.re - (x.1 + 4 * (n : ℝ))) ^ 2 + (u.1.im - x.2) ^ 2)) := by
    simp_rw [hscale]; exact (hsum_s.comp_injective (Equiv.addRight m).injective).mul_left (4 ^ (-δ))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp [psL2CuspTerm]; positivity) hsum_F]
  apply ENNReal.ofReal_le_ofReal
  have hshift : (∑' n : ℤ, psL2CuspTerm δ (u.2 / 4) ((((n + m : ℤ) : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2)) =
      ∑' k : ℤ, psL2CuspTerm δ (u.2 / 4) (((k : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2) :=
    Equiv.tsum_eq (Equiv.addRight m) (fun k : ℤ =>
      psL2CuspTerm δ (u.2 / 4) (((k : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2))
  simp_rw [hscale]
  rw [tsum_mul_left, hshift]
  calc 4 ^ (-δ) * ∑' k : ℤ, psL2CuspTerm δ (u.2 / 4) (((k : ℝ) + a) ^ 2 + ((u.1.im - x.2) / 4) ^ 2)
      ≤ 4 ^ (-δ) * (B * (u.2 / 4) ^ (1 - δ)) := mul_le_mul_of_nonneg_left hbd_s (by positivity)
    _ = 4 ^ (-δ) * B * (u.2 / 4) ^ (1 - δ) := by ring

private lemma lintegral_strip_sum_le (μ : Measure (ℝ × ℝ))
    (htrans : ∀ n : ℤ, Measure.map (fun x : ℝ × ℝ => x + (4 * (n : ℝ), 0)) μ = μ)
    {F : ℝ × ℝ → ℝ} (hFc : Continuous F) {M : ℝ}
    (hpw : ∀ x : ℝ × ℝ, (∑' n : ℤ, ENNReal.ofReal (F (x + (4 * (n : ℝ), 0)))) ≤ ENNReal.ofReal M) :
    (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ ENNReal.ofReal M * μ (Set.Ico (0 : ℝ) 4 ×ˢ Set.univ) := by
  let S₀ : Set (ℝ × ℝ) := Set.Ico 0 4 ×ˢ Set.univ
  have hS₀ : MeasurableSet S₀ := measurableSet_Ico.prod MeasurableSet.univ
  have hpart : (Set.univ : Set (ℝ × ℝ)) = ⋃ n : ℤ, Set.Ico (4 * (n : ℝ)) (4 * ((n : ℝ) + 1)) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_prod, Set.mem_Ico, and_true, true_iff]
    exact ⟨⌊x / 4⌋, by linarith [Int.floor_le (x / 4)], by linarith [Int.lt_floor_add_one (x / 4)]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℤ =>
      Set.Ico (4 * (n : ℝ)) (4 * ((n : ℝ) + 1)) ×ˢ (Set.univ : Set ℝ)) := by
    intro m n hmn; change Disjoint _ _; rw [Set.disjoint_left]
    rintro ⟨x, _⟩ ⟨⟨hm1, hm2⟩, _⟩ ⟨⟨hn1, hn2⟩, _⟩
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith
  have hterm (n : ℤ) : (∫⁻ x in Set.Ico (4 * (n : ℝ)) (4 * ((n : ℝ) + 1)) ×ˢ Set.univ,
      ENNReal.ofReal (F x) ∂μ) = ∫⁻ x in S₀, ENNReal.ofReal (F (x + (4 * (n : ℝ), 0))) ∂μ := by
    have hTm : Measurable (fun x : ℝ × ℝ => x + (4 * (n : ℝ), 0)) := by fun_prop
    have hpre : (fun x : ℝ × ℝ => x + (4 * (n : ℝ), 0)) ⁻¹'
        (Set.Ico (4 * (n : ℝ)) (4 * ((n : ℝ) + 1)) ×ˢ Set.univ) = S₀ := by
      ext ⟨x, y⟩; simp only [S₀, Set.mem_preimage, Set.mem_prod, Set.mem_Ico, Set.mem_univ,
        Prod.fst_add, Prod.snd_add, and_true]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    conv_lhs => rw [← htrans n]
    rw [setLIntegral_map (measurableSet_Ico.prod MeasurableSet.univ) hFc.measurable.ennreal_ofReal hTm, hpre]
  rw [← setLIntegral_univ, hpart, lintegral_iUnion (fun _ => measurableSet_Ico.prod MeasurableSet.univ) hdisj]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun (n : ℤ) (x : ℝ × ℝ) => ENNReal.ofReal (F (x + (4 * (n : ℝ), 0))))
    (fun n => (hFc.measurable.comp (by fun_prop :
      Measurable fun x : ℝ × ℝ => x + (4 * (n : ℝ), 0))).ennreal_ofReal.aemeasurable)]
  calc ∫⁻ x in S₀, ∑' n : ℤ, ENNReal.ofReal (F (x + (4 * (n : ℝ), 0))) ∂μ
      ≤ ∫⁻ _ in S₀, ENNReal.ofReal M ∂μ := setLIntegral_mono' hS₀ fun x _ => hpw x
    _ = ENNReal.ofReal M * μ S₀ := setLIntegral_const _ _

private lemma cusp_poisson_bound (A : BisectorCartan) {δ : ℝ} (hd₁ : 1 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (hsupp : ν.support ⊆ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A)
    (hpar : ν (parabolicFixedSet (bkAppendixH3Subgroup 1)) = 0)
    (s : Fin 6) (b : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BKH3Coordinates, u ∈ bkH3 → 10 < u.2 →
      psPoissonIntegral δ (cuspPushMeasure δ ν (cuspSym s b)) u ≤ C * (u.2 / 4) ^ (1 - δ) := by
  have hδ : 0 < δ := zero_lt_one.trans hd₁
  let ν' := cuspPushMeasure δ ν (cuspSym s b)
  have : IsFiniteMeasure ν' := cuspPushMeasure_isFinite δ ν (cuspSym s b)
  let μ := psL2CuspMeasure δ ν'
  have hno := cuspPushMeasure_no_north (δ := δ) hpar s b
  have hconf' := cuspPushMeasure_conformal_zpowers hν s b
  have hstrip := cuspPushMeasure_strip_finite A hδ hsupp hpar s b
  obtain ⟨B, hB, hseries⟩ := ps_l2_rank_one_poisson_series (s := δ) (by linarith)
  have htrans (n : ℤ) : Measure.map (fun x : ℝ × ℝ => x + (4 * (n : ℝ), 0)) μ = μ :=
    ps_cusp_measure_translate hconf' hno ⟨northShiftSL2 ^ n, Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩
      (4 * (n : ℝ)) 0 (by simpa using northShiftSL2_zpow n)
  refine ⟨4 ^ (-δ) * B * (μ (Set.Ico (0 : ℝ) 4 ×ˢ Set.univ)).toReal + 1, by positivity, fun u hu hu2 => ?_⟩
  have hu_pos : 0 < u.2 := hu
  let F (x : ℝ × ℝ) : ℝ := psL2CuspTerm δ u.2 ((u.1.re - x.1) ^ 2 + (u.1.im - x.2) ^ 2)
  have hFc : Continuous F := by
    have hbase : Continuous (fun x : ℝ × ℝ =>
        u.2 / ((u.1.re - x.1) ^ 2 + (u.1.im - x.2) ^ 2 + u.2 ^ 2)) :=
      continuous_const.div (by fun_prop) (fun x => ne_of_gt (by positivity))
    exact hbase.rpow_const fun x => Or.inl (ne_of_gt (by positivity))
  have hlint_le := lintegral_strip_sum_le μ htrans hFc (M := 4 ^ (-δ) * B * (u.2 / 4) ^ (1 - δ))
    (fun x => by simpa [F] using cusp_rank_one_tsum_le hseries hu hu2 x)
  rw [ps_l2_cusp_poisson_representation δ ν' hno hu]
  change (∫ x, F x ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by dsimp [F, psL2CuspTerm]; positivity)
      hFc.aestronglyMeasurable]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hstrip).ne hlint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpos_pow : 0 < (u.2 / 4) ^ (1 - δ) := by positivity
  nlinarith

/-! ### The boundary measure for `bkAppendixH3Subgroup 1` -/

/-- For 1 < δ < 2 the angular probabilities at level one converge weakly.
The limiting measure is positive on caps about fixed points of nonidentity
unipotents and satisfies the upper cap bound for almost every center. -/
theorem apollonian_spin_boundary_measure (A : BisectorCartan)
    (δ : ℝ) (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hd₁ : 1 < δ) (hd₂ : δ < 2) :
    ∃ (M : ℝ) (ν : Measure BisectorSphere), IsProbabilityMeasure ν ∧
      bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν ∧ 0 < M ∧
      (∀ᵐ z ∂ν, ∀ t : ℝ, 0 < t → ∃ depth rank : ℝ, 0 ≤ depth ∧ depth ≤ t ∧
        rank ≤ 2 ∧ (ν (bisectorCap z (Real.exp (-t)))).toReal ≤
          M * (Real.exp (-t * δ) * Real.exp (-depth * (δ - rank)))) ∧
      ∀ z : BisectorSphere,
        (∃ g ∈ bkAppendixH3Subgroup 1, g.val ≠ 1 ∧ (g.val - 1) ^ 2 = 0 ∧
          g.val * spinLine z = spinLine z) →
        ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal := by
  let _ := hd₂
  subst hd
  have hδ : 0 < bisectorCriticalExponent (bkAppendixH3Subgroup 1) A := zero_lt_one.trans hd₁
  let δ := bisectorCriticalExponent (bkAppendixH3Subgroup 1) A
  obtain ⟨ν₀, hps, hconf, hsupp, hpar⟩ := exists_apollonian_patterson_sullivan A hd₁
  let ν : Measure BisectorSphere := ν₀
  have hcusp_all : ∀ p : Fin 6 × Bool, ∃ C : ℝ, 0 < C ∧
      ∀ u : BKH3Coordinates, u ∈ bkH3 → 10 < u.2 →
        psPoissonIntegral δ (cuspPushMeasure δ ν (cuspSym p.1 p.2)) u ≤ C * (u.2 / 4) ^ (1 - δ) :=
    fun p => cusp_poisson_bound A hd₁ hconf hsupp hpar p.1 p.2
  choose Cfun hCpos hCbd using hcusp_all
  let H := apollonianThickHeight
  have hH : 0 < H := by norm_num [H, apollonianThickHeight]
  let R := 2 * H * (3 * H + 1)
  let M_thick : ℝ := (1 + R ^ 2 / 4) ^ δ * (2 * H) ^ δ
  let C_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Cfun
  let M : ℝ := max M_thick ((5 / 4 : ℝ) ^ δ * C_max)
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (hCpos (0, false)) (Finset.le_sup' Cfun (Finset.mem_univ _))
  have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [M_thick]; positivity) (le_max_left _ _)
  refine ⟨M, ν, ν₀.prop, hps, hM_pos, ?_, fun z hz r hr => conformal_parabolic_cap_pos hconf z hz hr⟩
  have hae_lim : ∀ᵐ z ∂ν, z ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with z hz using hsupp hz
  filter_upwards [hae_lim] with z hz t ht
  rcases apollonian_ray_return_or_cusp A hz ht.le with ⟨g, hg⟩ | ⟨g, s, b, _, _, _, _, hu2_gt, hu2_le⟩
  · refine ⟨0, 0, le_rfl, ht.le, by norm_num, ?_⟩
    exact (thick_ray_cap_bound A hδ hconf z ht g hg).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · let u := bkH3Act (cuspSym s b * g.val⁻¹) (boundaryRayPoint z t)
    have hu_mem : u ∈ bkH3 := bkH3Act_mem _ (boundaryRayPoint_mem z t)
    have hu2_gt' : 10 < u.2 := hu2_gt
    have hu2_le' : u.2 ≤ 4 * Real.exp t := hu2_le
    have hu_div : 1 < u.2 / 4 := by linarith
    let d : ℝ := Real.log (u.2 / 4)
    have hd_nn : 0 ≤ d := Real.log_nonneg hu_div.le
    have hd_le : d ≤ t :=
      (Real.log_le_log (by positivity) (by linarith)).trans_eq (Real.log_exp t)
    refine ⟨d, 1, hd_nn, hd_le, by norm_num, ?_⟩
    have hray := conformal_ray_cap_le hδ hconf z ht g
    have hact : bkH3Act g.val⁻¹ (boundaryRayPoint z t) = bkH3Act (cuspSym s b)⁻¹ u := by
      dsimp [u]
      rw [← bkH3Act_mul _ _ (boundaryRayPoint_mem z t), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hact, cuspPushMeasure_poisson δ ν (cuspSym s b) hu_mem] at hray
    have hpb := hCbd (s, b) u hu_mem hu2_gt
    have hexp_eq : Real.exp (-d * (δ - 1)) = (u.2 / 4) ^ (1 - δ) := by
      rw [Real.rpow_def_of_pos (by positivity)]; congr 1; dsimp [d]; ring
    have hC_le : Cfun (s, b) ≤ C_max := Finset.le_sup' Cfun (Finset.mem_univ (s, b))
    calc (ν (bisectorCap z (Real.exp (-t)))).toReal
        ≤ (5 / 4 : ℝ) ^ δ * Real.exp (-t * δ) * (Cfun (s, b) * (u.2 / 4) ^ (1 - δ)) :=
          hray.trans (mul_le_mul_of_nonneg_left hpb (by positivity))
      _ ≤ (5 / 4 : ℝ) ^ δ * C_max * (Real.exp (-t * δ) * Real.exp (-d * (δ - 1))) := by
          rw [hexp_eq]
          have h1 : Cfun (s, b) * (u.2 / 4) ^ (1 - δ) ≤ C_max * (u.2 / 4) ^ (1 - δ) :=
            mul_le_mul_of_nonneg_right hC_le (by positivity)
          nlinarith [mul_nonneg (show 0 ≤ (5 / 4 : ℝ) ^ δ by positivity) (Real.exp_pos (-t * δ)).le]
      _ ≤ M * (Real.exp (-t * δ) * Real.exp (-d * (δ - 1))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Kontorovich.ApollonianLocalGlobal
