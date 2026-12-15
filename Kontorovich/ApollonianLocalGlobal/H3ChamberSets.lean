module

public import Kontorovich.ApollonianLocalGlobal.H3ConeGeometry
import Kontorovich.ApollonianLocalGlobal.H3LowerExterior
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FinCases

/-! The truncated simple chamber and its complement away from the finite cusps. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Set MeasureTheory
open scoped Matrix

@[expose] def h3SimpleBox : Set BKH3Coordinates :=
  {z | z ∈ h3SimpleChamber ∧ z.2 ≤ 1 ∧ |z.1.im| ≤ 3}

@[expose] def h3SimpleCore : Set BKH3Coordinates :=
  {z | z ∈ h3SimpleBox ∧ ∀ i j : Fin 4, i ≠ j →
    realHeight (decodeSpin (h3Chart z)) / 100 ≤ decodeSpin (h3Chart z) i + decodeSpin (h3Chart z) j}

theorem h3_simple_box_measurable : MeasurableSet h3SimpleBox := by
  simp only [h3SimpleBox, Set.ofPred_and]
  exact h3_simple_chamber_measurable.inter
    ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le (Complex.continuous_im.comp continuous_fst).abs.measurable measurable_const))

theorem h3_simple_core_measurable : MeasurableSet h3SimpleCore := by
  have hdecode (i : Fin 4) :
      Measurable (fun z : BKH3Coordinates => decodeSpin (h3Chart z) i) := by
    fin_cases i <;> simp [decodeSpin, h3Chart] <;> fun_prop
  have htotal : Measurable (fun z : BKH3Coordinates => realHeight (decodeSpin (h3Chart z))) :=
    (((hdecode 0).add (hdecode 1)).add (hdecode 2)).add (hdecode 3)
  simp only [h3SimpleCore, Set.ofPred_and, Set.ofPred_forall]
  refine h3_simple_box_measurable.inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun (_ : i ≠ j) => ?_)
  exact measurableSet_le (htotal.div_const 100) ((hdecode i).add (hdecode j))

theorem h3_simple_tail_integral (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3SimpleChamber \ h3SimpleBox) := by
  apply ((h3_north_full_section A hd hp ν hμ hk hcap).union
    (ps_lower_exterior A hd hp ν hμ hk hcap)).mono_set
  intro z hz
  have hc : z ∈ h3SimpleChamber := hz.1
  have hre := h3_simple_chamber_abs_re_le hc
  by_cases hy : 1 < z.2
  · exact Or.inl (h3_north_region hy hre)
  · have hy' : z.2 ≤ 1 := le_of_not_gt hy
    have him : 3 < |z.1.im| := lt_of_not_ge (fun h => hz.2 ⟨hc, hy', h⟩)
    exact Or.inr ⟨hre, him.le, hc.1, hy'⟩

end Kontorovich.ApollonianLocalGlobal
