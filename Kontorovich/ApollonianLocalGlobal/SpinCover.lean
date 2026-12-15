module
public import Kontorovich.ApollonianLocalGlobal.SpinGround
public import Kontorovich.ApollonianLocalGlobal.SpinGeometry

/-! BK (4.5). Lift integrability through the finite reduction image.
The base includes the central sign, which need not lie in the principal kernel. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

local instance spinCoverBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def spinCoverRep (q : ℕ) (u : BKAppendixQuotient q) : BKSpinGroup :=
  bkAppendixSpinEmbedding u.property.choose

def spinCoverDomain (q : ℕ) : Set BKSpinGroup :=
  ⋃ u : BKAppendixQuotient q, (fun g => spinCoverRep q u * g) ⁻¹' spinDomain 1

theorem spinCoverRep_base (q : ℕ) (u : BKAppendixQuotient q) :
    spinCoverRep q u ∈ bkAppendixH3Subgroup 1 := by
  rw [spin_level_one]
  exact ⟨_,u.property.choose_spec.1,rfl⟩

theorem spinCover_fundamental (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) :
    IsFundamentalDomain (bkAppendixH3Subgroup q) (spinCoverDomain q) μ := by
  have hm : MeasurableSet (spinCoverDomain q) :=
    MeasurableSet.iUnion fun u => (measurable_const_mul (spinCoverRep q u)) (spinDomain_measurable 1)
  apply IsFundamentalDomain.mk' hm.nullMeasurableSet
  intro g
  obtain ⟨a,ha,hu⟩ := spinDomain_unique 1 g
  have ha' := a.property
  have ha' : a.val ∈ bkAppendixGroup.map bkAppendixSpinEmbedding := (SetLike.ext_iff.mp spin_level_one a.val).mp ha'
  obtain ⟨x,hx,he⟩ := ha'
  let u : BKAppendixQuotient q := ⟨bkAppendixReduction q x,x,hx,rfl⟩
  let y := u.property.choose
  have hy : bkAppendixReduction q y = bkAppendixReduction q x := u.property.choose_spec.2
  have hk : (spinCoverRep q u)⁻¹*a.val ∈ bkAppendixH3Subgroup q := by
    refine ⟨y⁻¹*x,⟨bkAppendixGroup.mul_mem (bkAppendixGroup.inv_mem u.property.choose_spec.1) hx,?_⟩,?_⟩
    · erw [MonoidHom.mem_ker,map_mul,map_inv,hy,inv_mul_cancel]
    · rw [map_mul,map_inv,he]; rfl
  refine ⟨⟨_,hk⟩,Set.mem_iUnion.mpr ⟨u,?_⟩,?_⟩
  · change spinCoverRep q u * ((spinCoverRep q u)⁻¹*a.val*g) ∈ spinDomain 1
    rwa [mul_assoc, mul_inv_cancel_left]
  intro b hb
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hb
  change spinCoverRep q v * (b.val*g) ∈ spinDomain 1 at hv
  have heq : spinCoverRep q v * b.val = a.val :=
    congrArg Subtype.val (hu ⟨_,(bkAppendixH3Subgroup 1).mul_mem
      (spinCoverRep_base q v) (h3Level_le q b.property)⟩ (by
        change spinCoverRep q v * b.val * g ∈ spinDomain 1
        rwa [mul_assoc]))
  obtain ⟨w,hw,hw'⟩ := b.property
  have hex : v.property.choose * w = x := by
    have hh : bkAppendixSpinEmbedding (v.property.choose * w) = bkAppendixSpinEmbedding x := by
      rw [map_mul,hw',he]; exact heq
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    apply GaussianInt.toComplex_injective
    exact congrArg (fun z : BKSpinGroup => z i j) hh
  have hvu : v = u := by
    apply Subtype.ext
    have hh := congrArg (bkAppendixReduction q) hex
    rwa [map_mul,v.property.choose_spec.2,show bkAppendixReduction q w = 1 from hw.2,mul_one] at hh
  subst v
  exact Subtype.ext (by change b.val = (spinCoverRep q u)⁻¹*a.val; rw [← heq,inv_mul_cancel_left])

private theorem spinCover_integrable (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (f : BKSpinGroup → ℝ) (hi : ∀ a : bkAppendixH3Subgroup 1, ∀ g, f (a.val*g) = f g)
    (hf : IntegrableOn f (spinDomain 1) μ) : IntegrableOn f (spinDomain q) μ := by
  let _ := h3Level_countable q
  apply ((spinDomain_fundamental q μ).integrableOn_iff (spinCover_fundamental q μ)
    (f := f) (fun a g => hi (Subgroup.inclusion (h3Level_le q) a) g)).mpr
  apply integrableOn_finite_iUnion.mpr
  intro u
  let a := spinCoverRep q u
  have he : f ∘ (fun g => a*g) = f := funext (hi ⟨a,spinCoverRep_base q u⟩)
  have hm : MeasurableEmbedding (fun g => a*g) := (MeasurableEquiv.mulLeft a).measurableEmbedding
  have hh := ((measurePreserving_mul_left μ a).integrableOn_comp_preimage hm).mpr hf
  rwa [he] at hh

open scoped ENNReal in
private theorem spinGround_sq_base (μ : Measure BKSpinGroup) (φ : BKH3Coordinates → ℝ)
    (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    (hs : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map spinFoot (μ.restrict (spinDomain 1)) =
      c • (volume.restrict (h3BaseDomain 1)).withDensity (fun z => ENNReal.ofReal (1/z.2^3))) :
    IntegrableOn (fun g => φ (spinFoot g) ^ 2) (spinDomain 1) μ := by
  obtain ⟨c,hc,hc',he⟩ := hs
  have hm : Measurable spinFoot := by unfold spinFoot bkH3Act; dsimp only; fun_prop
  suffices hh : Integrable (fun z => φ z ^ 2) (Measure.map spinFoot (μ.restrict (spinDomain 1))) from
    hh.comp_measurable hm
  rw [he,integrable_smul_measure hc.ne' hc'.ne,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (Filter.Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  have hi : IntegrableOn (fun z => φ z * φ z / z.2^3) (h3BaseDomain 1) volume := by
    by_contra hf
    unfold bkH3ScalarProduct at hn
    rw [integral_undef hf] at hn
    exact zero_ne_one hn
  apply hi.congr
  filter_upwards [ae_restrict_mem (h3BaseDomain_measurable 1)] with z hz
  have hy : 0 < z.2 := (h3BaseDomain_fundamental 1).2.1 hz
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  ring

open scoped ENNReal in
theorem spinGround_memLp (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1)
    (hs : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map spinFoot (μ.restrict (spinDomain 1)) =
      c • (volume.restrict (h3BaseDomain 1)).withDensity (fun z => ENNReal.ofReal (1/z.2^3))) :
    MemLp (fun g => (φ (spinFoot g) : ℂ)) 2 (μ.restrict (spinDomain q)) := by
  have hm : Measurable spinFoot := by unfold spinFoot bkH3Act; dsimp only; fun_prop
  have hm' : Measurable (fun g => φ (spinFoot g)) :=
    hφ.domRestrict.measurable.comp (hm.subtype_mk (h := spinFoot_mem))
  apply (memLp_two_iff_integrable_sq_norm (f := fun g => (φ (spinFoot g) : ℂ)) (Complex.continuous_ofReal.measurable.comp hm').aestronglyMeasurable).mpr
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine spinCover_integrable q μ _ ?_ (spinGround_sq_base μ φ hn hs)
  intro a g
  rw [spinFoot_mul,hi a _ (spinFoot_mem g)]

end Kontorovich.ApollonianLocalGlobal
