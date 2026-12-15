module
public import Kontorovich.ApollonianLocalGlobal.SpinTransversal
import Mathlib.MeasureTheory.Group.Measure

/-! BK (5.5)–(5.10). The quotient acts by right translation on the
chosen Borel representatives, with the restricted Haar measure. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

local instance spinBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def spinRight (q : ℕ) (g x : BKSpinGroup) := spinFrame q (x*g)

private theorem spinRight_mul (q : ℕ) (g h x : BKSpinGroup) :
    spinRight q h (spinRight q g x) = spinRight q (g*h) x := by
  change spinFrame q (((spinDomain_unique q (x*g)).choose.val * (x*g))*h) = _
  rw [mul_assoc, spinFrame_invariant, mul_assoc]
  rfl

private theorem spinRight_measurable (q : ℕ) (g : BKSpinGroup) : Measurable (spinRight q g) := by
  exact (spinFrame_measurable q).comp (measurable_mul_const g)

theorem spinRight_preserving (q : ℕ) (μ : Measure BKSpinGroup)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (g : BKSpinGroup) :
    MeasurePreserving (spinRight q g) (μ.restrict (spinDomain q)) (μ.restrict (spinDomain q)) := by
  let _ := h3Level_countable q
  refine ⟨spinRight_measurable q g,?_⟩
  ext s hs
  rw [Measure.map_apply (spinRight_measurable q g) hs,Measure.restrict_apply
    ((spinRight_measurable q g) hs),Measure.restrict_apply hs]
  let R (x : BKSpinGroup) := x*g
  have hr : MeasurePreserving R μ μ := measurePreserving_mul_right μ g
  have hd := spinDomain_fundamental q μ
  have ht : IsFundamentalDomain (bkAppendixH3Subgroup q) (R ⁻¹' spinDomain q) μ :=
    hd.preimage_of_equiv hr.quasiMeasurePreserving (Function.bijective_id)
      (fun a x => mul_assoc a.val x g)
  have he (a : bkAppendixH3Subgroup q) :
      (fun x => a • x) ⁻¹' (spinRight q g ⁻¹' s) = spinRight q g ⁻¹' s := by
    ext x
    change spinFrame q (a.val*x*g) ∈ s ↔ _
    rw [mul_assoc,spinFrame_invariant]
    rfl
  rw [hd.measure_set_eq ht ((spinRight_measurable q g) hs) he]
  have hset : spinRight q g ⁻¹' s ∩ R ⁻¹' spinDomain q = R ⁻¹' (s ∩ spinDomain q) := by
    ext x
    change spinFrame q (R x) ∈ s ∧ R x ∈ spinDomain q ↔ R x ∈ s ∧ R x ∈ spinDomain q
    by_cases h : R x ∈ spinDomain q
    · rw [spinFrame_fixed q h]
    · simp [h]
  rw [hset]
  exact measure_preimage_mul_right μ g _

abbrev SpinLp (q : ℕ) (μ : Measure BKSpinGroup) := BKSpinQuotientL2 μ (spinDomain q)

variable (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

def spinLpMap (g : BKSpinGroup) : SpinLp q μ →ₗᵢ[ℂ] SpinLp q μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (spinRight_preserving q μ g)

theorem spinLp_one (v : SpinLp q μ) : spinLpMap q μ 1 v = v := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving v (spinRight_preserving q μ 1)).trans ?_
  filter_upwards [ae_restrict_mem (μ := μ) (spinDomain_measurable q)] with x hx
  simp [Function.comp_apply,spinRight,spinFrame_fixed q hx]

theorem spinLp_mul (g h : BKSpinGroup) (v : SpinLp q μ) :
    spinLpMap q μ (g*h) v = spinLpMap q μ g (spinLpMap q μ h v) := by
  have he : spinRight q (g*h) = spinRight q h ∘ spinRight q g :=
    funext fun x => (spinRight_mul q g h x).symm
  change Lp.compMeasurePreserving _ (spinRight_preserving q μ (g*h)) v =
    Lp.compMeasurePreserving _ (spinRight_preserving q μ g)
      (Lp.compMeasurePreserving _ (spinRight_preserving q μ h) v)
  simp only [← Lp.compMeasurePreserving_comp_apply,← he]

theorem spinLp_surjective (g : BKSpinGroup) : Function.Surjective (spinLpMap q μ g) := by
  intro v
  exact ⟨spinLpMap q μ g⁻¹ v,by rw [← spinLp_mul,mul_inv_cancel,spinLp_one]⟩

def spinLpEquiv (g : BKSpinGroup) : SpinLp q μ ≃ₗᵢ[ℂ] SpinLp q μ :=
  LinearIsometryEquiv.ofSurjective (spinLpMap q μ g) (spinLp_surjective q μ g)

def spinLpRep (v : SpinLp q μ) (x : BKSpinGroup) := v (spinFrame q x)

omit [μ.IsHaarMeasure] in
theorem spinLpRep_fixed (v : SpinLp q μ) :
    spinLpRep q μ v =ᵐ[μ.restrict (spinDomain q)] v := by
  filter_upwards [ae_restrict_mem (μ := μ) (spinDomain_measurable q)] with x hx
  exact congrArg (fun y => v y) (spinFrame_fixed q hx)

omit [μ.IsHaarMeasure] in
theorem spinLpRep_invariant (v : SpinLp q μ) (a : bkAppendixH3Subgroup q) (x : BKSpinGroup) :
    spinLpRep q μ v (a.val*x) = spinLpRep q μ v x := by
  unfold spinLpRep
  rw [spinFrame_invariant]

theorem spinLpRep_right (g : BKSpinGroup) (v : SpinLp q μ) :
    spinLpRep q μ (spinLpEquiv q μ g v) =ᵐ[μ] fun x => spinLpRep q μ v (x*g) := by
  let _ := h3Level_countable q
  let E := {x : BKSpinGroup | spinLpRep q μ (spinLpEquiv q μ g v) x ≠ spinLpRep q μ v (x*g)}
  have he : μ (E ∩ spinDomain q) = 0 := by
    have hh : spinLpRep q μ (spinLpEquiv q μ g v) =ᵐ[μ.restrict (spinDomain q)]
        fun x => spinLpRep q μ v (x*g) :=
      (spinLpRep_fixed q μ _).trans (Lp.coeFn_compMeasurePreserving v (spinRight_preserving q μ g))
    exact (Measure.restrict_apply' (spinDomain_measurable q) |>.symm).trans (ae_iff.mp hh)
  apply ae_iff.mpr
  refine (spinDomain_fundamental q μ).measure_zero_of_invariant E ?_ he
  intro a
  change (fun x : BKSpinGroup => a.val*x) '' E = E
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp only [E,Set.mem_ofPred_eq,mul_assoc,spinLpRep_invariant] at hy ⊢
    exact hy
  · intro hx
    refine ⟨(a⁻¹).val*x,?_,by simp⟩
    simp only [E,Set.mem_ofPred_eq,mul_assoc,spinLpRep_invariant] at hx ⊢
    exact hx

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
theorem spinLp_joint (v : SpinLp q μ) :
    Measurable (Function.uncurry (fun g x : BKSpinGroup => spinLpRep q μ v (x*g))) := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
  exact (Lp.stronglyMeasurable v).measurable.comp
    ((spinFrame_measurable q).comp (measurable_snd.mul measurable_fst))

theorem spinLp_restricted (v : SpinLp q μ) (g : BKSpinGroup) :
    (fun x => spinLpRep q μ v (x*g)) =ᵐ[μ.restrict (spinDomain q)] spinLpEquiv q μ g v := by
  exact (Lp.coeFn_compMeasurePreserving v (spinRight_preserving q μ g)).symm

theorem spinLp_lift (f : BKSpinGroup → ℂ) (hf : MemLp f 2 (μ.restrict (spinDomain q)))
    (hi : ∀ a : bkAppendixH3Subgroup q, ∀ x : BKSpinGroup, f (a.val*x) = f x) :
    spinLpRep q μ (hf.toLp f) =ᵐ[μ] f := by
  let _ := h3Level_countable q
  let E := {x : BKSpinGroup | spinLpRep q μ (hf.toLp f) x ≠ f x}
  have he : μ (E ∩ spinDomain q) = 0 := by
    have hh := (spinLpRep_fixed q μ (hf.toLp f)).trans hf.coeFn_toLp
    exact (Measure.restrict_apply' (spinDomain_measurable q) |>.symm).trans (ae_iff.mp hh)
  apply ae_iff.mpr
  refine (spinDomain_fundamental q μ).measure_zero_of_invariant E ?_ he
  intro a
  change (fun x : BKSpinGroup => a.val*x) '' E = E
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp only [E,Set.mem_ofPred_eq,hi,spinLpRep_invariant] at hy ⊢
    exact hy
  · intro hx
    refine ⟨(a⁻¹).val*x,?_,by simp⟩
    simp only [E,Set.mem_ofPred_eq,hi,spinLpRep_invariant] at hx ⊢
    exact hx

end Kontorovich.ApollonianLocalGlobal
