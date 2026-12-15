module
public import Kontorovich.ApollonianLocalGlobal.SpinAffine

/-! The projection of Haar measure to upper half-space is locally finite
and invariant under translations and positive dilations. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
local instance spinFootBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def spinFootPoint (g : BKSpinGroup) : bkH3 := ⟨spinFoot g,spinFoot_mem g⟩

theorem spinFootPoint_measurable : Measurable spinFootPoint := by
  have hm : Measurable spinFoot := by unfold spinFoot bkH3Act; dsimp only; fun_prop
  exact hm.subtype_mk

theorem spinFootPoint_finite (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    IsFiniteMeasureOnCompacts (μ.map spinFootPoint) := by
  constructor
  intro K hK
  have hc : Continuous (fun z : bkH3 => h3Height z.val) := by
    have hh : ∀ z : bkH3, z.val.2 ≠ 0 := fun z => (show 0 < z.val.2 from z.property).ne'
    unfold h3Height
    fun_prop (disch := exact hh _)
  obtain ⟨T,hT⟩ := (hK.image hc).bddAbove
  rw [Measure.map_apply spinFootPoint_measurable hK.measurableSet]
  refine (measure_mono ?_).trans_lt (isCompact_spin_radial_le T).measure_lt_top
  intro g hg
  change bisectorFrobeniusSq g ≤ T
  rw [spin_origin_height]
  exact hT ⟨spinFootPoint g,hg,rfl⟩

theorem spinFootPoint_invariant (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (a : bkH3) :
    Measure.map (spinAffineMul a) (μ.map spinFootPoint) = μ.map spinFootPoint := by
  let k := spinSimilarity a.val.1 a.val.2 a.property
  have he : spinAffineMul a ∘ spinFootPoint = spinFootPoint ∘ (k * ·) := by
    funext g
    apply Subtype.ext
    change _ = spinFoot (k*g)
    rw [spinFoot_mul]; erw [spinSimilarity_act]
    rfl
  have hm : Continuous (spinAffineMul a) := by unfold spinAffineMul; fun_prop
  rw [Measure.map_map hm.measurable spinFootPoint_measurable,he,
    ← Measure.map_map spinFootPoint_measurable (measurable_const_mul k),
    (measurePreserving_mul_left μ k).map_eq]

end Kontorovich.ApollonianLocalGlobal
