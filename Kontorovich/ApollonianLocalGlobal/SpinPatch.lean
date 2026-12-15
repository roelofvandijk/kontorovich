module
public import Kontorovich.ApollonianLocalGlobal.SpinUnitBump
public import Kontorovich.ApollonianLocalGlobal.SpinCurry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Extend from a compact patch by zero, then periodize. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical ENNReal
local instance spinSampleBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable {K : Set BKSpinGroup} [CompactSpace K] (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]

def spinPatchZero (f : C(K,ℂ)) : BKSpinGroup → ℂ :=
  Function.extend Subtype.val f (fun _ => 0)

omit [CompactSpace ↑K] in
theorem spinPatchZero_apply (f : C(K,ℂ)) {g : BKSpinGroup} (hg : g ∈ K) :
    spinPatchZero f g = f ⟨g,hg⟩ := by
  exact Function.Injective.extend_apply Subtype.val_injective _ _ (⟨g,hg⟩ : K)

omit [CompactSpace ↑K] in
theorem spinPatchZero_out (f : C(K,ℂ)) {g : BKSpinGroup} (hg : g ∉ K) :
    spinPatchZero f g = 0 := by
  unfold spinPatchZero
  apply Function.extend_apply'
  simpa using hg

private theorem spinPatchZero_mem (f : C(K,ℂ)) :
    Measurable (spinPatchZero f) ∧ MemLp (spinPatchZero f) 2 μ := by
  have hk : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hm : Measurable (spinPatchZero f) :=
    (MeasurableEmbedding.subtype_coe hk.measurableSet).measurable_extend
      f.continuous.measurable measurable_const
  have hi : MemLp (K.indicator fun _ => ‖f‖) 2 μ :=
    memLp_indicator_const _ hk.measurableSet.nullMeasurableSet _ (Or.inr hk.measure_lt_top.ne)
  refine ⟨hm,hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)⟩
  by_cases hg : g ∈ K
  · rw [spinPatchZero_apply f hg,Set.indicator_of_mem hg]
    exact f.norm_coe_le_norm _
  rw [spinPatchZero_out f hg,Set.indicator_of_notMem hg,norm_zero]

private theorem spinPatch_evaluate
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      k.val*g ∈ K → l.val*g ∈ K → k = l) (g : BKSpinGroup) :
    (∃ x : K, ∀ f : C(K,ℂ), spinPeriod q (spinPatchZero f) g = f x) ∨
      ∀ f : C(K,ℂ), spinPeriod q (spinPatchZero f) g = 0 := by
  by_cases hh : ∃ k : bkAppendixH3Subgroup q, k.val*g ∈ K
  · obtain ⟨k,hk⟩ := hh
    refine Or.inl ⟨⟨_,hk⟩,fun f => ?_⟩
    unfold spinPeriod
    rw [tsum_eq_single k (fun l hl => spinPatchZero_out f (fun h => hl (hu g l k h hk)))]
    exact spinPatchZero_apply f hk
  push Not at hh
  exact Or.inr fun f => by simp [spinPeriod,fun k => spinPatchZero_out f (hh k)]

private theorem spinPatch_period
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      k.val*g ∈ K → l.val*g ∈ K → k = l) (f : C(K,ℂ)) :
    MemLp (spinPeriod q (spinPatchZero f)) 2 (μ.restrict (spinDomain q)) := by
  have hh := spinPatchZero_mem μ f
  apply spinPeriod_memLp q μ _ hh.1 hh.2
  intro g k l hk hl
  exact hu g k l (Classical.byContradiction fun h => hk (spinPatchZero_out f h))
    (Classical.byContradiction fun h => hl (spinPatchZero_out f h))

theorem spinPatch_operator
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      k.val*g ∈ K → l.val*g ∈ K → k = l) :
    ∃ T : C(K,ℂ) →L[ℂ] SpinLp q μ, ∀ f,
      ⇑(T f) =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (spinPatchZero f) := by
  let H := spinPatch_period q μ hu
  let A (f : C(K,ℂ)) := (H f).toLp _
  let L : C(K,ℂ) →ₗ[ℂ] SpinLp q μ := {
    toFun := A
    map_add' := by
      intro f g
      apply Lp.ext
      refine (H (f+g)).coeFn_toLp.trans ?_
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add (A f) (A g)).symm
      filter_upwards [(H f).coeFn_toLp,(H g).coeFn_toLp] with x hx hy
      simp only [Pi.add_apply,A,hx,hy]
      rcases spinPatch_evaluate q hu x with ⟨z,hz⟩ | hz <;> simp [hz]
    map_smul' := by
      intro c f
      apply Lp.ext
      refine (H (c • f)).coeFn_toLp.trans ?_
      refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (A f)).symm
      filter_upwards [(H f).coeFn_toLp] with x hx
      simp only [Pi.smul_apply,A,hx]
      rcases spinPatch_evaluate q hu x with ⟨z,hz⟩ | hz <;> simp [hz] }
  have hb (f : C(K,ℂ)) : ‖L f‖ ≤ ‖L 1‖*‖f‖ := by
    rw [mul_comm,← Real.norm_of_nonneg (norm_nonneg f),← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(H f).coeFn_toLp,(H 1).coeFn_toLp,Lp.coeFn_smul ‖f‖ (A 1)] with x hx hy hs
    change ‖A f x‖ ≤ ‖(‖f‖ • A 1 : SpinLp q μ) x‖
    rw [hs,Pi.smul_apply]
    unfold A
    rw [hx,hy]
    rcases spinPatch_evaluate q hu x with ⟨z,hz⟩ | hz
    · simpa [hz,norm_smul] using f.norm_coe_le_norm z
    · simp [hz]
  let T := LinearMap.mkContinuous (E := C(K,ℂ)) (F := SpinLp q μ)
    (σ := RingHom.id ℂ) L ‖L 1‖ hb
  exact ⟨T,fun f => (H f).coeFn_toLp⟩

end Kontorovich.ApollonianLocalGlobal
