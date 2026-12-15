module
public import Kontorovich.ApollonianLocalGlobal.SpinFixed

/-! Compare the scalar and frame transversals, retaining the exact finite
multiplicity of the kernel of the scalar action. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal Classical
local instance spinScalarBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem spin_kernel_finite (q : ℕ) :
    ∃ K : Finset (bkAppendixH3Subgroup q), K.Nonempty ∧
      ∀ k, k ∈ K ↔ ∀ z ∈ bkH3, bkH3Act k.val z = z := by
  let z : BKH3Coordinates := (0,1)
  have hz : z ∈ bkH3 := show (0:ℝ) < 1 from zero_lt_one
  let S := {k : bkAppendixH3Subgroup q | ∀ w ∈ bkH3, bkH3Act k.val w = w}
  have hs : S.Finite := (h3Level_finite q hz (h3Height z)).subset fun k hk =>
    (congrArg h3Height (hk z hz)).le
  refine ⟨hs.toFinset,⟨1,hs.mem_toFinset.mpr ?_⟩,fun k => hs.mem_toFinset⟩
  exact fun _ h => bkH3Act_one h

private theorem spin_frame_multiplicity (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (K : Finset (bkAppendixH3Subgroup q))
    (hK : ∀ k, k ∈ K ↔ ∀ z ∈ bkH3, bkH3Act k.val z = z) :
    (μ.map spinFoot).restrict (h3BaseDomain q) =
      (K.card : ℝ≥0∞) • (μ.restrict (spinDomain q)).map spinFoot := by
  have hm : Measurable spinFoot := measurable_subtype_coe.comp spinFootPoint_measurable
  ext s hs
  let E := spinFoot ⁻¹' s ∩ spinDomain q
  let F (k : bkAppendixH3Subgroup q) := (k.val * ·) ⁻¹' E
  have hd : (K : Set (bkAppendixH3Subgroup q)).PairwiseDisjoint F := by
    intro k _ l _ hkl
    refine Set.disjoint_left.mpr fun g hk hl => hkl ?_
    exact (spinDomain_unique q g).unique hk.2 hl.2
  have hf (k) (_ : k ∈ K) : MeasurableSet (F k) :=
    (measurable_const_mul k.val) ((hm hs).inter (spinDomain_measurable q))
  have he : spinFoot ⁻¹' (s ∩ h3BaseDomain q) =ᵐ[μ] ⋃ k ∈ K, F k := by
    filter_upwards [spin_frame_stabilizer q μ] with g hg
    constructor
    · rintro ⟨hgs,hgd⟩
      obtain ⟨k,hk,_⟩ := spinDomain_unique q g
      have h := h3BaseDomain_rep q (spinFoot_mem g)
      have he : spinFoot (k.val*g) = spinFoot g := h.unique
        ⟨hk.1,k,(spinFoot_mul _ _).symm⟩ ⟨hgd,1,bkH3Act_one (spinFoot_mem g)⟩
      exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr
        ⟨(hK k).mpr (hg k he),⟨show spinFoot (k.val*g) ∈ s from he.symm ▸ hgs,hk⟩⟩⟩
    · intro hh
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hh
      obtain ⟨hm',hf'⟩ := Set.mem_iUnion.mp hk
      have he : spinFoot (k.val*g) = spinFoot g :=
        (spinFoot_mul _ _).trans ((hK k).mp hm' _ (spinFoot_mem g))
      change spinFoot g ∈ s ∩ h3BaseDomain q
      rw [← he]
      exact ⟨hf'.1,hf'.2.1⟩
  rw [Measure.restrict_apply hs,Measure.map_apply hm (hs.inter (h3BaseDomain_measurable q)),
    measure_congr he,measure_biUnion_finset hd hf,smul_apply,Measure.map_apply hm hs,
    Measure.restrict_apply (hm hs)]
  have he' (k) : μ (F k) = μ E := measure_preimage_mul μ _ _
  simp only [he',Finset.sum_const,nsmul_eq_mul,smul_eq_mul,E]

theorem spin_scalar_measure (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map spinFoot (μ.restrict (spinDomain q)) =
      c • (volume.restrict (h3BaseDomain q)).withDensity (fun z => ENNReal.ofReal (1/z.2^3)) := by
  obtain ⟨K,hK,he⟩ := spin_kernel_finite q
  obtain ⟨c,hc,hc',hf⟩ := spinFoot_density μ
  have hn : (K.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hK).ne'
  have ht : (K.card : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hh := spin_frame_multiplicity q μ K he
  rw [hf,Measure.restrict_smul,Measure.restrict_restrict_of_subset
    (h3BaseDomain_fundamental q).2.1,spinScalar,restrict_withDensity (h3BaseDomain_measurable q)] at hh
  refine ⟨(K.card : ℝ≥0∞)⁻¹*c,ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ht) hc.ne',
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_of_ne_zero hn)) hc',?_⟩
  rw [← smul_smul]
  change _ = (K.card : ℝ≥0∞)⁻¹ • c • (volume.restrict (h3BaseDomain q)).withDensity spinDensity
  rw [hh,smul_smul,ENNReal.inv_mul_cancel hn ht,one_smul]

end Kontorovich.ApollonianLocalGlobal
