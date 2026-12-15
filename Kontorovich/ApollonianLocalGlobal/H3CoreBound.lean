module
public import Kontorovich.ApollonianLocalGlobal.H3ChamberSets
import Kontorovich.ApollonianLocalGlobal.H3SupportCone
import Kontorovich.ApollonianLocalGlobal.H3ConeIntegral
import Kontorovich.ApollonianLocalGlobal.H3ConeSeparation
import Kontorovich.ApollonianLocalGlobal.H3ConePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_core_separation {x y : RealQuad} (hx : 0 < realHeight x) (hy : 0 < realHeight y)
    (hf : ∀ i, 0 ≤ realFace x i)
    (hp : ∀ i j, i ≠ j → realHeight x / 100 ≤ x i + x j)
    (hn : ∀ i, 0 ≤ y i) (hq : 2 * (∑ i, y i ^ 2) = realHeight y ^ 2) :
    realHeight x * realHeight y / 400 ≤ realHeight x * realHeight y - 2 * ∑ i, x i * y i := by
  let X := fun i => x i / realHeight x
  let Y := fun i => y i / realHeight y
  have hh (a : RealQuad) (ha : 0 < realHeight a) :
      realHeight (fun i => a i / realHeight a) = 1 := by
    rw [← h3Cone_sum_height, ← Finset.sum_div, h3Cone_sum_height, div_self ha.ne']
  have hx' : realHeight X = 1 := hh x hx
  have hf' (i) : 0 ≤ realFace X i := by
    rw [realFace, hx']
    change 0 ≤ 1 - 2 * (x i / realHeight x)
    rw [← mul_div_assoc, sub_nonneg, div_le_iff₀ hx, one_mul]
    exact sub_nonneg.mp (hf i)
  have hp' (i j) (h : i ≠ j) : 1/100 ≤ X i + X j := by
    unfold X
    rw [← add_div, le_div_iff₀ hx]
    linarith [hp i j h]
  have hq' : 2 * ∑ i, (Y i)^2 = 1 := by
    simp only [Y, div_pow, ← Finset.sum_div, ← mul_div_assoc, hq, div_self (pow_ne_zero 2 hy.ne')]
  apply h3_cone_unscale x y hx hy
  have he := h3Cone_separation_bound (1/100) (by norm_num) X Y hx' hf' hp' (hh y hy)
    (fun i => div_nonneg (hn i) hy.le) hq'
  exact (show (1:ℝ)/400 = 1/100/4 by norm_num).trans_le he

theorem h3_core_l2 (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      h3SimpleCore := by
  refine h3_cone_box_l2 hp ν h3_simple_core_measurable
    (fun z hz => ⟨h3_simple_chamber_abs_re_le hz.1.1,hz.1.2.2,hz.1.1.1,hz.1.2.1⟩)
    (c := 1/20000) (by norm_num) ?_
  intro z hz
  have hx := h3_simple_chamber_realHeight_pos hz.1.1
  filter_upwards [h3_support_cone A hd (zero_lt_one.trans hp) ν hμ hk hcap] with v hv
  obtain ⟨hn,hy,hq,hl⟩ := hv
  have he := h3_core_separation hx hy hz.1.1.2 hz.2 hn hq
  rw [h3_cone_pair z hz.1.1.1 v]
  linarith only [he, mul_le_mul_of_nonneg_left hl hx.le, h3_simple_chamber_height_le hz.1.1]

end Kontorovich.ApollonianLocalGlobal
