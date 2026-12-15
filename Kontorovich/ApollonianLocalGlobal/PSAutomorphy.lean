module
import Kontorovich.ApollonianLocalGlobal.PSGround
public import Kontorovich.ApollonianLocalGlobal.PSIntegral
public import Kontorovich.ApollonianLocalGlobal.OrbitalPair
public import Kontorovich.ApollonianLocalGlobal.BoundaryProbability
import Kontorovich.ApollonianLocalGlobal.H3Chart
import Kontorovich.ApollonianLocalGlobal.OrbitAverage
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Mathlib.Topology.Ultrafilter
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! BK (4.3). The base point change for the normalized Poincaré
series. The orbital kernels converge to the boundary Poisson kernel.
Finite exceptions have vanishing weight by divergence at the exponent. -/
noncomputable section
public section
open scoped ContDiff
namespace Kontorovich.ApollonianLocalGlobal
open Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology

private theorem angular_continuous : Continuous spinLine := by
  apply LipschitzWith.continuous (K := 4)
  exact LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm]
    simpa using spinLine_sub_norm_le x y

private theorem test_continuous (δ : ℝ) (z : BKH3Coordinates) (hz : z ∈ bkH3) :
    Continuous (fun v : BisectorSphere ↦ psKernel δ z v.val) := by
  simp_rw [← orbitalPair_ratio z hz]
  apply ((orbitalPair_continuous z).comp angular_continuous).abs.rpow_const
  intro v
  left
  change |orbitalPair z (spinLine v)| ≠ 0
  rw [orbitalPair_line z hz]
  exact (abs_pos.mpr (div_pos (ps_q_pos v hz) hz).ne').ne'

private theorem test_error (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (δ : ℝ) (z : BKH3Coordinates) (hz : z ∈ bkH3) :
    Tendsto (fun p : ℝ × Γ ↦ |orbitalPair z (orbitalDirection A p.2.val)| ^ (-p.1) -
      psKernel δ z (A.left p.2.val).val) (𝓝[>] δ ×ˢ cofinite) (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U hU
  let v : ℝ × Γ → BisectorSphere := fun p ↦ A.left p.2.val
  let a := (U.map v).lim
  have hv : Tendsto v (U : Filter (ℝ × Γ)) (𝓝 a) := (U.map v).le_nhds_lim
  have hs : Tendsto Prod.fst (U : Filter (ℝ × Γ)) (𝓝 δ) :=
    (tendsto_fst.mono_left hU).mono_right nhdsWithin_le_nhds
  have hg : Tendsto Prod.snd (U : Filter (ℝ × Γ)) cofinite := tendsto_snd.mono_left hU
  have hdir : Tendsto (fun p : ℝ × Γ ↦ orbitalDirection A p.2.val)
      (U : Filter (ℝ × Γ)) (𝓝 (spinLine a)) := by
    have H := ((orbitalDirection_limit Γ A hfin).comp hg).add
      (angular_continuous.continuousAt.tendsto.comp hv)
    simpa only [Function.comp_def, v, sub_add_cancel, zero_add] using H
  have hpos : 0 < orbitalPair z (spinLine a) := by
    rw [orbitalPair_line z hz]
    exact div_pos (ps_q_pos _ hz) hz
  have H := (((orbitalPair_continuous z).continuousAt.tendsto.comp hdir).abs.rpow
    hs.neg (Or.inl (abs_pos.mpr hpos.ne').ne')).sub
      ((test_continuous δ z hz).continuousAt.tendsto.comp hv)
  simpa only [Function.comp_def, v, orbitalPair_ratio z hz, sub_self] using H

theorem orbital_average_poisson (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val)))
    {L : Filter ℝ} (hl : L ≤ 𝓝[>] δ)
    {ν : Measure BisectorSphere}
    (hμ : ∀ f : C(BisectorSphere, ℝ), Tendsto
      (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val))) L (𝓝 (∫ x, f x ∂ν)))
    (z : BKH3Coordinates) (hz : z ∈ bkH3) :
    Tendsto (fun s : ℝ =>
      (∑' g : Γ, |orbitalPair z (bisectorHyperbolicAction g.val 1)| ^ (-s)) /
      (∑' g : Γ, Real.exp (-s * A.radial g.val))) L (𝓝 (psPoissonIntegral δ ν z)) := by
  subst δ
  let d := bisectorCriticalExponent Γ A
  let w := fun (s : ℝ) (g : Γ) ↦ Real.exp (-s * A.radial g.val)
  let F : C(BisectorSphere, ℝ) := ⟨_,test_continuous d z hz⟩
  let f := fun (s : ℝ) (g : Γ) ↦
    |orbitalPair z (orbitalDirection A g.val)| ^ (-s) - F (A.left g.val)
  have he : Tendsto (Function.uncurry f) (L ×ˢ cofinite) (𝓝 0) :=
    (test_error Γ A hfin d z hz).mono_left (Filter.prod_mono hl le_rfl)
  have hs : ∀ᶠ s in L, d < s := hl self_mem_nhdsWithin
  have hw : ∀ᶠ s in L, Summable (w s) :=
    hs.mono fun _ h ↦ boundary_series_summable Γ A hp h
  have hw' : ∀ᶠ s in L, ∀ i, 0 ≤ w s i ∧ w s i ≤ 1 := by
    filter_upwards [hs] with s h i
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hp.trans h).le) (A.radial_nonneg _))⟩
  have hf (i : Γ) : ∃ B : ℝ, ∀ᶠ s in L, |f s i| ≤ B := by
    let x := |orbitalPair z (orbitalDirection A i.val)|
    by_cases h : x = 0
    · refine ⟨|F (A.left i.val)|, ?_⟩
      filter_upwards [hs] with s h'
      change |x^(-s) - _| ≤ _
      simp [h, Real.zero_rpow (neg_ne_zero.mpr (hp.trans h').ne')]
    have ht : Tendsto (fun s : ℝ ↦ |f s i|) L (𝓝 |f d i|) :=
      (((tendsto_const_nhds (x := x)).rpow
        (tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)).neg
        (Or.inl h)).sub_const (F (A.left i.val))).abs
    exact ⟨_, (ht.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h' ↦ le_of_lt h'⟩
  have hlim := orbital_average_error w f hw hw'
    ((boundary_series_tendsto_atTop Γ A hp hdiv).mono_left hl) hf he
  have ht := hlim.add (hμ F)
  rw [zero_add] at ht
  refine ht.congr' ?_
  obtain ⟨p,hp',q,hq,hsmall⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp he 1 zero_lt_one)
  filter_upwards [hw,hp'] with s hws hps
  have h₁ : Summable (fun g : Γ ↦ w s g * f s g) := by
    apply hws.of_norm_bounded_eventually
    filter_upwards [hq] with g hg
    have hu := hsmall hps hg
    simp only [Function.uncurry_apply_pair, Real.dist_eq, sub_zero] at hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hu.le
  have h₂ : Summable (fun g : Γ ↦ w s g * F (A.left g.val)) := by
    apply (hws.mul_right ‖F‖).of_norm_bounded
    intro g
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (Real.exp_pos _).le
  change (∑' g, w s g * f s g) / (∑' g, w s g) +
    (∑' g, w s g * F (A.left g.val)) / (∑' g, w s g) = _
  rw [← add_div, ← h₁.tsum_add h₂]
  congr 1
  apply tsum_congr
  intro g
  dsimp only [f,w,orbitalDirection]
  rw [← mul_add, sub_add_cancel, orbitalPair_scale, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul, ← mul_assoc,
    ← Real.exp_add, show -s * A.radial g.val + -A.radial g.val * -s = 0 by ring,
    Real.exp_zero, one_mul]

/-- Automorphy of the Poisson integral for any limit of the angular
orbital probabilities in (4.3), assuming divergence at the exponent. -/
theorem ps_invariant_of_orbital_limit (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val)))
    {L : Filter ℝ} [L.NeBot] (hl : L ≤ 𝓝[>] δ)
    {ν : Measure BisectorSphere}
    (hμ : ∀ f : C(BisectorSphere, ℝ), Tendsto
      (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val))) L (𝓝 (∫ x, f x ∂ν))) :
    bkH3Invariant Γ (psPoissonIntegral δ ν) := by
  intro g z hz
  have H := orbital_average_poisson Γ A hfin hd hp hdiv hl hμ
  refine tendsto_nhds_unique (H _ (bkH3Act_mem g.val hz)) ((H z hz).congr ?_)
  intro s
  congr 1
  let f := fun k : Γ ↦ |orbitalPair (bkH3Act g.val z) (bisectorHyperbolicAction k.val 1)| ^ (-s)
  refine Eq.trans ?_ ((Equiv.mulLeft g).tsum_eq f)
  apply tsum_congr
  intro k
  change _ = |orbitalPair (bkH3Act g.val z) (bisectorHyperbolicAction (g.val*k.val) 1)| ^ (-s)
  rw [orbitalPair_shift z hz]

/-- The probability and the automorphy statement use the same subnet.
This does not require uniqueness of the weak limit. -/
theorem ps_invariant_probability (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val))) :
    ∃ ν : ProbabilityMeasure BisectorSphere,
      bkH3Invariant Γ (psPoissonIntegral δ (ν : Measure BisectorSphere)) := by
  subst δ
  let _ := boundary_orbit_countable Γ A hfin
  obtain ⟨L,ν,hL,hl,hμ⟩ := boundary_angular_finer_filter Γ A hp
  exact ⟨ν, ps_invariant_of_orbital_limit Γ A hfin rfl hp hdiv hl hμ⟩

/-- Normalize the transform of the same orbital limit once square integrability is available. -/
theorem ps_ground_of_orbital_limit (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-δ * A.radial g.val)))
    {L : Filter ℝ} [L.NeBot] (hl : L ≤ 𝓝[>] δ)
    {ν : Measure BisectorSphere}
    (hμ : ∀ f : C(BisectorSphere, ℝ), Tendsto
      (fun s : ℝ => (∑' g : Γ, Real.exp (-s * A.radial g.val) * f (A.left g.val)) /
        (∑' g : Γ, Real.exp (-s * A.radial g.val))) L (𝓝 (∫ x, f x ∂ν))) 
    [IsFiniteMeasure ν] (hν : ν ≠ 0)
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    (hL : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2^3) D) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧ bkH3Invariant Γ φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D φ φ = 1 ∧
      ∀ z ∈ bkH3, bkH3Laplace φ z = δ * (2 - δ) * φ z := by
  exact ps_ground_of_invariant_integrable hfin hD δ ν hν
    (ps_invariant_of_orbital_limit Γ A hfin hd hp hdiv hl hμ) hL

end Kontorovich.ApollonianLocalGlobal
