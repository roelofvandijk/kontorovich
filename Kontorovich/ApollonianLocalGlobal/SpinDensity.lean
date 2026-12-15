module
public import Kontorovich.ApollonianLocalGlobal.SpinAffine
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The volume Jacobian cancels the scalar density under similarities. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal

def spinAffineMap (a : bkH3) (z : BKH3Coordinates) : BKH3Coordinates :=
  (a.val.1,0) + a.val.2 • z

def spinDensity (z : BKH3Coordinates) := ENNReal.ofReal (1/z.2^3)
def spinScalar : Measure BKH3Coordinates := volume.withDensity spinDensity

private theorem spinAffine_jacobian (a : bkH3) :
    Measure.map (spinAffineMap a) volume =
      ENNReal.ofReal (a.val.2^3)⁻¹ • (volume : Measure BKH3Coordinates) := by
  have ha : 0 < a.val.2 := a.property
  have hdim : Module.finrank ℝ BKH3Coordinates = 3 := by
    rw [Module.finrank_prod,Module.finrank_eq_card_basis Complex.basisOneI,Module.finrank_self]
    simp
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let b : BKH3Coordinates := (a.val.1,0)
  change Measure.map ((b + ·) ∘ (a.val.2 • ·)) volume = _
  (rw [← Measure.map_map (measurable_const_add b) (measurable_const_smul _),
    Measure.map_addHaar_smul _ ha.ne',hdim,abs_of_pos (by positivity),Measure.map_smul,
    (measurePreserving_add_left volume b).map_eq]; fun_prop)

private theorem spinDensity_scale (a : bkH3) (z : BKH3Coordinates) :
    spinDensity (spinAffineMap a z) = ENNReal.ofReal (a.val.2^3)⁻¹ * spinDensity z := by
  have ha : 0 < a.val.2 := a.property
  simp only [spinDensity,spinAffineMap,Prod.snd_add,Prod.smul_snd,smul_eq_mul,zero_add]
  rw [← ENNReal.ofReal_mul (by positivity),mul_pow,one_div,one_div,mul_inv]

theorem spinScalar_invariant (a : bkH3) : Measure.map (spinAffineMap a) spinScalar = spinScalar := by
  have hm : Measurable (spinAffineMap a) := by unfold spinAffineMap; fun_prop
  have hf : Measurable spinDensity := by unfold spinDensity; fun_prop
  let c := ENNReal.ofReal (a.val.2^3)⁻¹
  have ha : 0 < a.val.2 := a.property
  have hc : c ≠ 0 := by unfold c; positivity
  ext s hs
  have he := setLIntegral_map (μ := volume) hs hf hm
  rw [spinAffine_jacobian,Measure.restrict_smul,lintegral_smul_measure] at he
  simp only [spinDensity_scale] at he
  rw [lintegral_const_mul _ hf] at he
  rw [Measure.map_apply hm hs,spinScalar,withDensity_apply _ hs,withDensity_apply _ (hm hs)]
  exact (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).mp he.symm

end Kontorovich.ApollonianLocalGlobal
