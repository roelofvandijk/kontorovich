module
public import Kontorovich.ApollonianLocalGlobal.SpinPatchDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! No level loss in the order-two Sobolev norm in (5.10). -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff
local instance spinSobolevBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
variable {q m : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
  {P : SpinLp q μ} {Q : SpinLp 1 μ} {U B : Set BKSpinGroup}
  (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
  (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
    k.val*g ∈ U → l.val*g ∈ U → k = l)

include hu hb hbu hi in
private theorem SpinSheetData.differentiate (D : SpinSheetData q m μ P Q)
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (he : D.ψ = F ∘ bkSpinEntries)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B) (i : Fin 3) :
    ∃ E : SpinSheetData q m μ (bkKDerivative (spinRegular q μ) i P)
        (bkKDerivative (spinRegular 1 μ) i Q),
      E.ψ = spinKD i F ∘ bkSpinEntries ∧ E.shift = D.shift := by
  refine ⟨⟨spinKD i F ∘ bkSpinEntries,
    ((spinKD_smooth i hf).continuous.comp spinEntries_closed.continuous).measurable,
    ?_,?_,D.shift,fun j => bkKDerivative (spinRegular q μ) i (D.sheet j),?_,?_⟩,rfl,rfl⟩
  · intro g k l hk hl
    exact hi g k l (hbu (spinKD_support i hb hs _ hk)) (hbu (spinKD_support i hb hs _ hl))
  · apply spinPeriod_deriv i 1 μ F hf Q _ U B hu hb hbu hs hi
    rw [← he]
    exact D.base
  · intro j
    apply spin_shift_deriv i F hf U B hu hb hbu hs hi (D.shift j)
    have h := D.period j
    rw [he] at h
    exact h
  · refine (congrArg (bkKDerivative (spinRegular q μ) i) D.normalized).trans ?_
    apply spin_deriv_sum
    intro j
    apply spin_shift_smooth F hf U B hu hb hbu hs hi (D.shift j)
    have h := D.period j
    rw [he] at h
    exact h

include hb in
private theorem SpinSheetData.norm_eq (D : SpinSheetData q m μ P Q)
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (he : D.ψ = F ∘ bkSpinEntries)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hm : 0 < m)
    (hd : ∀ i j, (D.shift i).val⁻¹*(D.shift j).val ∈ bkAppendixH3Subgroup q → i = j) :
    ‖P‖ = ‖Q‖ := by
  have hc : Continuous D.ψ := he.symm ▸ hf.continuous.comp spinEntries_closed.continuous
  have ht : HasCompactSupport D.ψ := by
    apply HasCompactSupport.of_support_subset_isCompact hb
    intro x hx
    apply hs
    rwa [he] at hx
  have hl : MemLp D.ψ 2 μ := hc.memLp_of_hasCompactSupport ht
  have hn : ‖Q‖ = ‖hl.toLp D.ψ‖ := by
    have hh := spinPeriod_memLp 1 μ D.ψ D.measurable hl D.injective
    have hq : Q = hh.toLp _ := Lp.ext (D.base.trans hh.coeFn_toLp.symm)
    exact (congrArg (fun z => ‖z‖) hq).trans (spinPeriod_norm 1 μ D.ψ D.measurable hl D.injective)
  apply D.norm hm hd
  intro i
  let a := D.shift i
  let f (g : BKSpinGroup) := D.ψ (a.val*g)
  have hf' : Measurable f := D.measurable.comp (measurable_const_mul _)
  have hl' : MemLp f 2 μ := hl.comp_measurePreserving (measurePreserving_mul_left μ a.val)
  have hh := spinPeriod_memLp q μ f hf' hl' (spinPeriod_shift_unique q D.ψ D.injective a)
  have hx : D.sheet i = hh.toLp _ := Lp.ext ((D.period i).trans hh.coeFn_toLp.symm)
  refine (congrArg (fun z => ‖z‖) hx).trans ((spinPeriod_norm q μ f hf' hl'
    (spinPeriod_shift_unique q D.ψ D.injective a)).trans (Eq.trans ?_ hn.symm))
  rw [Lp.norm_toLp,Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving D.measurable.aestronglyMeasurable
    (measurePreserving_mul_left μ a.val))

include hu hb hbu hi in
theorem SpinSheetData.sobolev (D : SpinSheetData q m μ P Q)
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (he : D.ψ = F ∘ bkSpinEntries)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hm : 0 < m)
    (hd : ∀ i j, (D.shift i).val⁻¹*(D.shift j).val ∈ bkAppendixH3Subgroup q → i = j) :
    bkSobolevTwo (spinRegular q μ) P = bkSobolevTwo (spinRegular 1 μ) Q := by
  unfold bkSobolevTwo
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (D.norm_eq hb F hf he hs hm hd) ?_) ?_
  · apply Finset.sum_congr rfl
    intro i _
    obtain ⟨E,hE,hshift⟩ := D.differentiate hu hb hbu hi F hf he hs i
    exact E.norm_eq hb _ (spinKD_smooth i hf) hE (spinKD_support i hb hs) hm (by rwa [hshift])
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨E,hE,hshift⟩ := D.differentiate hu hb hbu hi F hf he hs j
  obtain ⟨A,hA,hshift'⟩ := E.differentiate hu hb hbu hi _ (spinKD_smooth j hf)
    hE (spinKD_support j hb hs) i
  exact A.norm_eq hb _ (spinKD_smooth i (spinKD_smooth j hf)) hA
    (spinKD_support i hb (spinKD_support j hb hs)) hm (by rwa [hshift',hshift])

open scoped Topology in
private theorem spin_uniform_sobolev (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (V : Set BKSpinGroup) (hv : V ∈ 𝓝 1) :
    ∃ (F : SpinEntries → ℝ) (C : ℝ),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ g, F (bkSpinEntries g) ≠ 0 → g ∈ V) ∧ (∫ g, F (bkSpinEntries g) ∂μ) = 1 ∧
      let ψ := fun g => (F (bkSpinEntries g) : ℂ)
      ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      ∃ (P : SpinSmoothPair (4*q) μ) (Q : SpinSmoothPair 1 μ)
        (D : SpinSheetData (4*q) (spinSheets q S) μ P.x.v Q.x.v)
        (E : SpinSheetData (4*q) (spinSheets q S) μ P.y.v Q.y.v),
        D.ψ = ψ ∧ E.ψ = ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
        Q.x.v = Q.y.v ∧ P.size = C ∧ Q.size = C := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  obtain ⟨U,hu,h1,hi⟩ := spin_injective_patch
  obtain ⟨K,hK,hin,hku⟩ := exists_compact_between isCompact_singleton hu (Set.singleton_subset_iff.mpr h1)
  have hk : K ∈ 𝓝 (1 : BKSpinGroup) := mem_interior_iff_mem_nhds.mp (hin (Set.mem_singleton _))
  obtain ⟨F,hF,hc,hp,hs,hM,hl,h⟩ := spin_smooth_periodizations μ (V ∩ K) (Filter.inter_mem hv hk)
  obtain ⟨_,Q₀,D₀,_,hD₀,_⟩ := h 1 ⊤ 1
  refine ⟨F,bkSobolevTwo (spinRegular 1 μ) Q₀.x.v,hF,hc,hp,fun g hg => (hs g hg).1,hM,?_⟩
  intro ψ q hq S a
  obtain ⟨P,Q,D,E,hD,hE,hd,he,hb,_⟩ := h q S a
  refine ⟨P,Q,D,E,hD,hE,hd,he,hb,?_⟩
  let G (z : SpinEntries) := (F z : ℂ)
  have hg : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  have ht (x) (hx : G (bkSpinEntries x) ≠ 0) : x ∈ K :=
    (hs x (Complex.ofReal_ne_zero.mp hx)).2
  have hm : 0 < spinSheets q S := Nat.card_pos
  have hx := D.sobolev hu hK hku hi G hg hD ht hm (by rw [hd]; exact spinSheetShift_distinct q S 1)
  have hy := E.sobolev hu hK hku hi G hg hE ht hm (by rw [he]; exact spinSheetShift_distinct q S a)
  have hq₀ : Q.x.v = Q₀.x.v := by
    apply Lp.ext
    have hu := D.base
    have hv := D₀.base
    rw [hD] at hu
    rw [hD₀] at hv
    exact hu.trans hv.symm
  simp only [SpinSmoothPair.size,hx,hy,← hb,hq₀,max_self,and_self]

end Kontorovich.ApollonianLocalGlobal
