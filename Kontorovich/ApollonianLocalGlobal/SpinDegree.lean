module
public import Kontorovich.ApollonianLocalGlobal.SpinSmoothPair

/-! BK (4.5). The covering map multiplies the restricted measure by
the size of the reduction image, including its central kernel. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal Classical
local instance spinDegreeBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem spinCoverRep_injective (q : ℕ) : Function.Injective (spinCoverRep q) := by
  intro u v huv
  have he : u.property.choose = v.property.choose := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    apply GaussianInt.toComplex_injective
    exact congrArg (fun z : BKSpinGroup => z i j) huv
  apply Subtype.ext
  exact u.property.choose_spec.2.symm.trans ((congrArg (bkAppendixReduction q) he).trans
    v.property.choose_spec.2)

theorem spin_frame_degree (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    Measure.map (spinFrame 1) (μ.restrict (spinDomain q)) =
      (Fintype.card (BKAppendixQuotient q) : ℝ≥0∞) • μ.restrict (spinDomain 1) := by
  let _ := h3Level_countable q
  ext s hs
  let E := s ∩ spinDomain 1
  let F (u : BKAppendixQuotient q) := (spinCoverRep q u * ·) ⁻¹' E
  let a (u : BKAppendixQuotient q) : bkAppendixH3Subgroup 1 := ⟨_,spinCoverRep_base q u⟩
  have hd : (Set.univ : Set (BKAppendixQuotient q)).PairwiseDisjoint F := by
    intro u _ v _ h
    refine Set.disjoint_left.mpr fun g hu hv => h ?_
    apply spinCoverRep_injective q
    exact congrArg Subtype.val ((spinDomain_unique 1 g).unique
      (show (a u).val*g ∈ spinDomain 1 from hu.2) (show (a v).val*g ∈ spinDomain 1 from hv.2))
  have he : spinFrame 1 ⁻¹' s ∩ spinCoverDomain q = ⋃ u, F u := by
    ext g
    constructor
    · rintro ⟨hg,hg'⟩
      obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hg'
      have h := (spinFrame_invariant 1 (a u) g).symm.trans (spinFrame_fixed 1 hu)
      exact Set.mem_iUnion.mpr ⟨u,⟨show (a u).val*g ∈ s from h ▸ (show spinFrame 1 g ∈ s from hg),hu⟩⟩
    · intro hg
      obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hg
      have h := (spinFrame_invariant 1 (a u) g).symm.trans (spinFrame_fixed 1 hu.2)
      exact ⟨show spinFrame 1 g ∈ s from h.symm ▸ (show (a u).val*g ∈ s from hu.1),
        Set.mem_iUnion.mpr ⟨u,hu.2⟩⟩
  have hi (k : bkAppendixH3Subgroup q) :
      (fun x => k • x) ⁻¹' (spinFrame 1 ⁻¹' s) = spinFrame 1 ⁻¹' s := by
    ext g
    change spinFrame 1 (k.val*g) ∈ s ↔ spinFrame 1 g ∈ s
    rw [show spinFrame 1 (k.val*g) = spinFrame 1 g from
      spinFrame_invariant 1 (Subgroup.inclusion (h3Level_le q) k) g]
  have hm (u) : MeasurableSet (F u) := (measurable_const_mul _) (hs.inter (spinDomain_measurable 1))
  have hf (u) : μ (F u) = μ E := measure_preimage_mul μ _ _
  rw [Measure.map_apply (spinFrame_measurable 1) hs,Measure.restrict_apply (spinFrame_measurable 1 hs),
    (spinDomain_fundamental q μ).measure_set_eq (spinCover_fundamental q μ)
      (spinFrame_measurable 1 hs) hi,he,measure_iUnion (fun i j h => hd (Set.mem_univ i)
      (Set.mem_univ j) h) hm,tsum_fintype,smul_apply,Measure.restrict_apply hs]
  simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul,E]

theorem spin_cover_mem (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (v : SpinLp 1 μ) : MemLp (spinLpRep 1 μ v) 2 (μ.restrict (spinDomain q)) := by
  have hh : MemLp v 2 (Measure.map (spinFrame 1) (μ.restrict (spinDomain q))) := by
    rw [spin_frame_degree]
    exact (Lp.memLp v).smul_measure (by finiteness)
  exact (memLp_map_measure_iff (Lp.stronglyMeasurable v).aestronglyMeasurable (spinFrame_measurable 1).aemeasurable).mp hh

theorem spin_cover_lift (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (v : SpinLp 1 μ) :
    spinLpRep q μ ((spin_cover_mem q μ v).toLp _) =ᵐ[μ] spinLpRep 1 μ v := by
  let _ := spin_right_invariant μ
  exact spinLp_lift q μ _ (spin_cover_mem q μ v) fun a =>
    spinLpRep_invariant 1 μ v (Subgroup.inclusion (h3Level_le q) a)

open scoped InnerProductSpace in
theorem spin_cover_inner (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (v w : SpinLp 1 μ) :
    ⟪(spin_cover_mem q μ v).toLp _,(spin_cover_mem q μ w).toLp _⟫_ℂ =
      (Fintype.card (BKAppendixQuotient q) : ℝ) • ⟪v,w⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  let f (z : BKSpinGroup) := ⟪v z,w z⟫_ℂ
  have hm : Measurable f := by
    have hv := (Lp.stronglyMeasurable v).measurable
    have hw := (Lp.stronglyMeasurable w).measurable
    unfold f
    simp only [RCLike.inner_apply]
    fun_prop
  have hh := integral_map (μ := μ.restrict (spinDomain q)) (spinFrame_measurable 1).aemeasurable
    hm.aestronglyMeasurable
  rw [spin_frame_degree,integral_smul_measure,ENNReal.toReal_natCast] at hh
  refine Eq.trans (integral_congr_ae ?_) hh.symm
  filter_upwards [(spin_cover_mem q μ v).coeFn_toLp,(spin_cover_mem q μ w).coeFn_toLp] with z hz hw
  rw [hz,hw]
  rfl

end Kontorovich.ApollonianLocalGlobal
