module
public import Kontorovich.ApollonianLocalGlobal.H3NorthTail
public import Kontorovich.ApollonianLocalGlobal.H3NorthSection
import Kontorovich.ApollonianLocalGlobal.BoundaryPlane
import Kontorovich.ApollonianLocalGlobal.H3Sullivan
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Sullivan §5 on the north cusp of the signed group. The fundamental
period is taken to be four. The transverse section is the entire line. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal Matrix

theorem h3_north_chart_bound {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (hb : ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ 2)
    {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ z : BKH3Coordinates, 1 ≤ z.2 → psPoissonIntegral δ ν z ≤ B * z.2 ^ (1 - δ))
    (x : ℂ) {t : ℝ} (ht : 0 < t) :
    |psPoissonIntegral δ ν (h3CuspPoint 1 (x,t))| ≤
      |((2:ℝ)^δ * B) / max 1 (|x.im| / 4)| * Real.exp ((1 - δ) * t) := by
  let c := max 1 (|x.im| / 4)
  let w := (h3CuspPoint 1 (x,t)).1
  let y := Real.exp t
  have hc : 1 ≤ c := le_max_left _ _
  have hc' := zero_lt_one.trans_le hc
  have hy : 1 ≤ y := Real.one_le_exp_iff.mpr ht.le
  have hy' := zero_lt_one.trans_le hy
  have hcy : y ≤ y*c := le_mul_of_one_le_right hy'.le hc
  have hw : w.im = y * x.im := by
    simp only [w, h3CuspPoint, Complex.add_im, Complex.smul_im, Complex.one_im, Complex.I_im,
      smul_eq_mul, mul_zero, zero_add, mul_one, show (2:ℝ)-1 = 1 by norm_num, one_mul, y]
  have h := h3_north_tail hd hy ν hn hb w hw
  change |psPoissonIntegral δ ν (w,y)| ≤ |((2:ℝ)^δ * B) / c| * _
  rw [abs_of_pos (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) (z := (w,y)) hy'),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^δ * B / c), div_mul_eq_mul_div, le_div_iff₀ hc', mul_comm _ c]
  refine h.trans ((mul_le_mul_of_nonneg_left (hg (w,y*c) (hy.trans hcy)) (by positivity)).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hB) (by positivity)
  have he : y ^ (1-δ) = Real.exp ((1-δ)*t) := by
    unfold y
    rw [← Real.exp_mul, mul_comm t]
  exact (Real.rpow_le_rpow_of_nonpos hy' hcy (by linarith : 1-δ ≤ 0)).trans_eq he

theorem h3_north_full_section (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint 1 '' ({x : ℂ | |x.re| ≤ 2} ×ˢ Ioi (0 : ℝ))) := by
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
  have hs : MeasurableSet {x : ℂ | |x.re| ≤ 2} :=
    measurableSet_le Complex.continuous_re.abs.measurable measurable_const
  refine ps_l2_cusp_chart (h3CuspChart 1 _ hs) hp (by norm_num : (1:ℝ) ≤ 2) ν
    (fun x : ℂ => ((2:ℝ)^δ * D) / max 1 (|x.im| / 4))
    (h3_north_section_integrable _) zero_le_one ?_ ?_
  · have ht' : ∀ᵐ z ∂(volume.restrict {x : ℂ | |x.re| ≤ 2}).prod (volume.restrict (Ioi (0 : ℝ))), 0 < z.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ht'] with z hz
    exact h3_north_chart_bound hp ν hn hb hD hg z.1 hz
  · filter_upwards with z
    change ((Real.exp (-1 * z.2)).toNNReal : ℝ) ≤ 1 * Real.exp (-1 * z.2)
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, one_mul]

end Kontorovich.ApollonianLocalGlobal
