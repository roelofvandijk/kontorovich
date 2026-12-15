module
public import Kontorovich.ApollonianLocalGlobal.H3PSCompare
public import Kontorovich.ApollonianLocalGlobal.H3CuspPullback
import Kontorovich.ApollonianLocalGlobal.H3HeightScale
import Kontorovich.ApollonianLocalGlobal.H3Order
import Kontorovich.ApollonianLocalGlobal.SpinGeometry
import Kontorovich.ApollonianLocalGlobal.PSDivergence

/-! Transport a cusp estimate through a normalizer of the signed group.
Only the orbital limit and the cap bound already used in BK are needed. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_normalizer_l2 (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ) (hu : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (g : BKH3Spin) (e : bkAppendixH3Subgroup 1 ≃* bkAppendixH3Subgroup 1)
    (he : ∀ a, (e a).val = g * a.val * g⁻¹)
    {S : Set BKH3Coordinates} (hS : MeasurableSet S)
    (hI : IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3) S) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (bkH3 ∩ bkH3Act g ⁻¹' S) := by
  obtain ⟨B,hB,hs⟩ := h3_height_scale g
  have hm := ps_open_h3.measurableSet.inter (measurable_bkH3Act g hS)
  have hpos := zero_lt_one.trans hp
  have hdiv := ps_divergence_of_cap _ A hd hpos hμ hk hcap
  refine bkH3_integrableOn_sq_div_height_pullback g hm inter_subset_left
    (ps_poisson_integral_smooth δ ν).continuousOn (B := B^3) ?_
    (hI.mono_set (by rintro _ ⟨z,hz,rfl⟩; exact hz.2))
  intro z hz
  have hψ {x : BKH3Coordinates} (h : x ∈ bkH3) := ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) h
  rw [abs_of_pos (hψ hz.1), abs_of_pos (hψ (bkH3Act_mem g hz.1))]
  exact h3_ps_compare _ g e he hB hs A (spin_height_finite 1) hd hpos hu hdiv hμ hz.1

end Kontorovich.ApollonianLocalGlobal
