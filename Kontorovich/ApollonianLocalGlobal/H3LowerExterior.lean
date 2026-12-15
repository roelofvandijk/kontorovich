module
public import Kontorovich.ApollonianLocalGlobal.H3Vertical
import Kontorovich.ApollonianLocalGlobal.BoundaryPlane
public import Kontorovich.ApollonianLocalGlobal.H3LowerChamber
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sullivan §5 in the lower half of the vertical strip. The square of
the transverse majorant is integrable even for unbounded imaginary part. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_height_one_bound (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    ∃ B : ℝ, ∀ w : ℂ, psPoissonIntegral δ ν (w,1) ≤ B / max 1 (|w.im|/4) := by
  have hpos := zero_lt_one.trans hp
  obtain ⟨hc,hn⟩ := ps_conformal_of_cap _ A (spin_height_finite 1) hd hpos hμ hk hcap
  have hdiv := ps_divergence_of_cap _ A hd hpos hμ hk hcap
  have hb := h3_north_support A hd hpos ν hμ hdiv hn
  obtain ⟨u,hu⟩ := h3_north_generator
  have ht := ps_cusp_measure_translate hc hn u 4 0 (by norm_num; exact hu)
  let _ := h3_north_finite hpos.le ν hn hb
  obtain ⟨B,hB,hg⟩ := ps_l2_rank_one_from_period_slice (δ := δ) (by linarith) 4
    (by norm_num) ν hn _ (h3_north_split _ (h3_north_period _ ht))
  let M := (psL2CuspMeasure δ ν).restrict {x | ⌊x.1 / 4⌋ = 0}
  let D := M.real univ * B
  have hD : 0 ≤ D := mul_nonneg ENNReal.toReal_nonneg hB.le
  refine ⟨(2:ℝ)^δ * D, fun w => ?_⟩
  let c := max 1 (|w.im|/4)
  have hc' : 1 ≤ c := le_max_left _ _
  have h := h3_north_tail (t := w.im) hp (le_refl 1) ν hn hb w (one_mul _).symm
  simp only [one_mul] at h
  rw [le_div_iff₀ (zero_lt_one.trans_le hc'), mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_left ((hg (w,c) hc').trans ?_) (by positivity))
  exact mul_le_of_le_one_right hD (Real.rpow_le_one_of_one_le_of_nonpos hc' (by linarith))

theorem ps_lower_exterior (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      {z : BKH3Coordinates | |z.1.re| ≤ 2 ∧ 3 ≤ |z.1.im| ∧ z.2 ∈ Ioc (0:ℝ) 1} := by
  obtain ⟨B,hB⟩ := h3_height_one_bound A hd hp ν hμ hk hcap
  have hn := ps_ae_finite_boundary (ps_singleton_null_of_cap hk hcap spinNorth)
  have hdiv := ps_divergence_of_cap _ A hd (zero_lt_one.trans hp) hμ hk hcap
  have hb := h3_north_support A hd (zero_lt_one.trans hp) ν hμ hdiv hn
  refine h3_vertical_l2 hp ν (h3_north_section_integrable ((2:ℝ)^δ * B))
    ?_ (fun z hz => ⟨hz.1,hz.2.2⟩) ?_
  · simp only [Set.ofPred_and]
    apply MeasurableSet.inter (measurableSet_le (Complex.continuous_re.comp continuous_fst).abs.measurable measurable_const)
    exact (measurableSet_le measurable_const (Complex.continuous_im.comp continuous_fst).abs.measurable).inter
      (measurable_snd measurableSet_Ioc)
  intro z hz
  have hy : 0 < z.2 := hz.2.2.1
  have hs : ∀ᵐ x ∂psL2CuspMeasure δ ν,
      let r := (z.1.re - x.1)^2 + (z.1.im - x.2)^2
      r + 1 ≤ 2 * (r + z.2^2) := by
    filter_upwards [hb] with x hx
    have h : 1 ≤ |z.1.im - x.2| := by
      have hh := abs_sub_abs_le_abs_sub z.1.im x.2
      linarith [hz.2.1]
    have hsq := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs] at hsq
    dsimp
    nlinarith [sq_nonneg (z.1.re - x.1), sq_nonneg z.2]
  refine (h3_vertical_poisson_bound hp ν hn z.1 hy (by norm_num : (0:ℝ)<2) hs).trans ?_
  refine (mul_le_mul_of_nonneg_left (hB z.1) (by positivity : 0 ≤ ((2:ℝ)*z.2)^δ)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
  ring

/-- The noncompact tails outside the bounded box have already been
integrated. The remaining set still meets the boundary at height zero. -/
theorem ps_l2_of_chamber_box (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (hbox : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      {z : BKH3Coordinates | z ∈ bkH3 ∧ z.2 ≤ 1 ∧ |z.1.im| ≤ 3 ∧
        ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0})
    {D : Set BKH3Coordinates} (hD : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) D := by
  refine ps_l2_of_lower_chamber A hd hp ν hμ hk hcap ?_ hD
  apply (hbox.union (ps_lower_exterior A hd hp ν hμ hk hcap)).mono_set
  intro z hz
  rcases le_total |z.1.im| 3 with h | h
  · exact Or.inl ⟨hz.1,hz.2.1,h,hz.2.2⟩
  · exact Or.inr ⟨h3_north_walls hz.1 hz.2.2,h,hz.1,hz.2.1⟩

end Kontorovich.ApollonianLocalGlobal
