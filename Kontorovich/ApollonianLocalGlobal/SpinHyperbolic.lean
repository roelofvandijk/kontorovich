module
public import Kontorovich.ApollonianLocalGlobal.SpinDensity
public import Kontorovich.ApollonianLocalGlobal.SpinFootMeasure

/-! Identify the scalar density before dividing by the discrete subgroup. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal

def spinHyperbolic : Measure bkH3 := spinScalar.comap Subtype.val


private theorem spinHyperbolic_finite : IsFiniteMeasureOnCompacts spinHyperbolic := by
  constructor
  intro K hK
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hk := hK.image (continuous_subtype_val (p := fun z => z ∈ bkH3))
  have hc : Continuous (fun z : bkH3 => 1/z.val.2^3) := by
    have hh : ∀ z : bkH3, z.val.2 ≠ 0 := fun z => (show 0 < z.val.2 from z.property).ne'
    exact continuous_const.div (by fun_prop) (fun z => pow_ne_zero _ (hh z))
  obtain ⟨T,hT⟩ := (hK.image hc).bddAbove
  rw [spinHyperbolic,comap_subtype_coe_apply ho.measurableSet,spinScalar,
    withDensity_apply _ hk.measurableSet]
  apply lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal T) ?_)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hk.measure_lt_top
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact ENNReal.ofReal_le_ofReal (hT ⟨w,hw,rfl⟩)

private theorem spinHyperbolic_invariant (a : bkH3) :
    Measure.map (spinAffineMul a) spinHyperbolic = spinHyperbolic := by
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hm : Continuous (spinAffineMul a) := by unfold spinAffineMul; fun_prop
  have hf : Measurable (spinAffineMap a) := by unfold spinAffineMap; fun_prop
  have he : Subtype.val ∘ spinAffineMul a = spinAffineMap a ∘ Subtype.val := by
    funext z
    apply Prod.ext <;> simp [spinAffineMul,spinAffineMap,Complex.real_smul]
  have hp : spinAffineMap a ⁻¹' bkH3 = bkH3 := by
    ext z
    change 0 < (spinAffineMap a z).2 ↔ 0 < z.2
    simpa [spinAffineMap] using (mul_pos_iff_of_pos_left (show 0 < a.val.2 from a.property) :
      0 < a.val.2*z.2 ↔ 0 < z.2)
  apply (MeasurableEmbedding.subtype_coe ho.measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe hm.measurable,he,
    ← Measure.map_map hf measurable_subtype_coe,spinHyperbolic,
    map_comap_subtype_coe ho.measurableSet]
  have hh := Measure.restrict_map (μ := spinScalar) hf ho.measurableSet
  rwa [hp,spinScalar_invariant,eq_comm] at hh

private theorem spinHyperbolic_ne : spinHyperbolic ≠ 0 := by
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hp : (volume : Measure BKH3Coordinates) bkH3 ≠ 0 :=
    (ho.measure_pos volume ⟨(0,1),show (0:ℝ) < 1 from zero_lt_one⟩).ne'
  intro hz
  have hh := map_comap_subtype_coe ho.measurableSet spinScalar
  rw [← spinHyperbolic,hz,Measure.map_zero,spinScalar,restrict_withDensity ho.measurableSet] at hh
  have hf : Measurable spinDensity := by unfold spinDensity; fun_prop
  have he := (withDensity_eq_zero_iff hf.aemeasurable).mp hh.symm
  let _ : NeZero ((volume : Measure BKH3Coordinates).restrict bkH3) :=
    ⟨by intro h; apply hp; simpa using congrArg (fun m : Measure BKH3Coordinates => m Set.univ) h⟩
  obtain ⟨z,hz',h⟩ := ((ae_restrict_mem ho.measurableSet).and he).exists
  have hy : 0 < z.2 := hz'
  exact (show 0 < spinDensity z by unfold spinDensity; positivity).ne' h

theorem spinFoot_density (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map spinFoot μ = c • spinScalar.restrict bkH3 := by
  let _ := spinFootPoint_finite μ
  let _ := spinHyperbolic_finite
  have hn : μ.map spinFootPoint ≠ 0 := by
    intro h
    have hu := congrArg (fun m : Measure bkH3 => m Set.univ) h
    apply (NeZero.ne μ)
    simpa [Measure.map_apply spinFootPoint_measurable] using hu
  obtain ⟨c,hc,hc',he⟩ := spinAffine_unique _ _ hn spinHyperbolic_ne
    (spinFootPoint_invariant μ) spinHyperbolic_invariant
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  refine ⟨c,hc,hc',?_⟩
  change Measure.map (Subtype.val ∘ spinFootPoint) μ = _
  rw [← Measure.map_map measurable_subtype_coe spinFootPoint_measurable,he,Measure.map_smul,
    spinHyperbolic,map_comap_subtype_coe ho.measurableSet]
  exact measurable_subtype_coe.aemeasurable

end Kontorovich.ApollonianLocalGlobal
