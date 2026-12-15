module
public import Kontorovich.ApollonianLocalGlobal.SpinHyperbolic
import Mathlib.MeasureTheory.Measure.Prod

/-! Stabilizers above the scalar domain. A nontrivial isometry fixes
a null set unless it acts identically on upper half-space. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

private theorem spin_fixed_den (g : BKSpinGroup) (z : ℂ) (t : ℝ) (ht : 0 < t)
    (h : bkH3Act g (z,t) = (z,t)) :
    ‖g 1 0*z + g 1 1‖^2 + ‖g 1 0‖^2*t^2 = 1 := by
  have he := congrArg Prod.snd h
  let d := ‖g 1 0*z + g 1 1‖^2 + ‖g 1 0‖^2*t^2
  change t/d = t at he
  have hd : d ≠ 0 := by intro hh; rw [hh,div_zero] at he; exact ht.ne he
  exact mul_left_cancel₀ ht.ne' (show t*d = t*1 by rw [mul_one,← (div_eq_iff hd).mp he])

private theorem spin_fixed_vertical (g : BKSpinGroup) (hc : g 1 0 ≠ 0) (z : ℂ) :
    {t : ℝ | 0 < t ∧ bkH3Act g (z,t) = (z,t)}.Subsingleton := by
  rintro t ⟨ht,h⟩ u ⟨hu,k⟩
  have he := (spin_fixed_den g z t ht h).trans (spin_fixed_den g z u hu k).symm
  have hsq := mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)) (add_left_cancel he)
  nlinarith

private theorem spin_fixed_horizontal (g : BKSpinGroup) (hc : g 1 0 = 0)
    (hg : ¬ ∀ z ∈ bkH3, bkH3Act g z = z) :
    {z : ℂ | ∃ t : ℝ, 0 < t ∧ bkH3Act g (z,t) = (z,t)}.Subsingleton := by
  rintro z ⟨t,ht,h⟩ w ⟨u,hu,k⟩
  by_contra hn
  apply hg
  have hd : ‖g 1 1‖^2 = 1 := by simpa [hc] using spin_fixed_den g z t ht h
  have e (x : ℂ) (r : ℝ) : bkH3Act g (x,r) = ((g 0 0*x+g 0 1)*star (g 1 1),r) := by
    simp [bkH3Act,hc,hd]
  rw [e] at h k
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.fst k
  dsimp only at h₁ h₂
  have he : g 0 0 * star (g 1 1) = 1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination h₁ - h₂
  rintro ⟨x,r⟩ _
  rw [e]
  apply Prod.ext
  · dsimp only
    linear_combination h₁ + (x-z)*he
  · rfl

private theorem spin_fixed_ae (g : BKSpinGroup) :
    ∀ᵐ z ∂(volume : Measure BKH3Coordinates), z ∈ bkH3 → bkH3Act g z = z →
      ∀ w ∈ bkH3, bkH3Act g w = w := by
  by_cases hg : ∀ w ∈ bkH3, bkH3Act g w = w
  · exact Filter.Eventually.of_forall fun _ _ _ => hg
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have he : MeasurableSet {z | bkH3Act g z = z} := measurableSet_eq_fun (measurable_bkH3Act g) measurable_id
  suffices hh : ∀ᵐ z ∂(volume : Measure ℂ).prod (volume : Measure ℝ),
      ¬ (z ∈ bkH3 ∧ bkH3Act g z = z) from hh.mono fun z h hz ha => (h ⟨hz,ha⟩).elim
  apply (Measure.ae_prod_iff_ae_ae (ho.measurableSet.inter he).compl).mpr
  by_cases hc : g 1 0 = 0
  · have hs : ∀ᵐ z ∂(volume : Measure ℂ), ¬ ∃ t : ℝ, 0 < t ∧ bkH3Act g (z,t) = (z,t) := by
      rw [ae_iff]
      simp only [not_not]
      exact (spin_fixed_horizontal g hc hg).countable.measure_zero _
    filter_upwards [hs] with z hz
    exact Filter.Eventually.of_forall fun t ht => hz ⟨t,ht⟩
  exact Filter.Eventually.of_forall fun z => by
    rw [ae_iff]
    simp only [not_not]
    exact (spin_fixed_vertical g hc z).countable.measure_zero _

theorem spin_frame_stabilizer (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∀ᵐ g ∂μ, ∀ k : bkAppendixH3Subgroup q, spinFoot (k.val*g) = spinFoot g →
      ∀ w ∈ bkH3, bkH3Act k.val w = w := by
  let _ := h3Level_countable q
  obtain ⟨c,hc,hc',h⟩ := spinFoot_density μ
  have hm : Measurable spinFoot := measurable_subtype_coe.comp spinFootPoint_measurable
  rw [ae_all_iff]
  intro k
  have he : ∀ᵐ z ∂μ.map spinFoot, z ∈ bkH3 → bkH3Act k.val z = z →
      ∀ w ∈ bkH3, bkH3Act k.val w = w := by
    rw [h]
    apply MeasureTheory.Measure.ae_smul_measure
    exact ae_restrict_of_ae ((withDensity_absolutelyContinuous volume spinDensity).ae_le
      (spin_fixed_ae k.val))
  filter_upwards [ae_of_ae_map hm.aemeasurable he] with g hg
  rw [spinFoot_mul]
  exact hg (spinFoot_mem g)

end Kontorovich.ApollonianLocalGlobal
