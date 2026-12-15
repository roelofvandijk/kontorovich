module
public import Kontorovich.ApollonianLocalGlobal.SpinPatch
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! BK (5.5). Smooth dependence of the periodized vector on right translation. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology Classical
abbrev SpinEntries := Fin 2 → Fin 2 → ℂ

def spinEntryProduct (x y : SpinEntries) : SpinEntries :=
  fun i j => ∑ k, x i k * y k j

theorem spinEntryProduct_smooth :
    ContDiff ℝ ∞ (fun p : SpinEntries × SpinEntries => spinEntryProduct p.1 p.2) := by
  unfold spinEntryProduct
  fun_prop

theorem spin_translate_tube {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (H : Subgroup G) (U B : Set G)
    (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hi : ∀ (g : G) (k l : H), k.val*g ∈ U → l.val*g ∈ U → k = l) (g : G) :
    ∃ K V : Set G, IsCompact K ∧ IsOpen V ∧ g ∈ V ∧
      (∀ (x : G) (k l : H), k.val*x ∈ K → l.val*x ∈ K → k = l) ∧
      ∀ h ∈ V, ∀ x, x*h ∈ B → x ∈ K := by
  let W := (· * g) ⁻¹' U
  have hw : IsOpen W := hu.preimage (continuous_id.mul continuous_const)
  have hc : IsCompact ((· * g⁻¹) '' B) := hb.image (continuous_id.mul continuous_const)
  have hs : (· * g⁻¹) '' B ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    change x*g⁻¹*g ∈ U
    simpa using hbu hx
  obtain ⟨K,hK,hin,hout⟩ := exists_compact_between hc hw hs
  have hn : IsOpen ((fun p : G × G => p.1*p.2⁻¹) ⁻¹' interior K) :=
    isOpen_interior.preimage (by fun_prop)
  have hp : B ×ˢ ({g} : Set G) ⊆ (fun p : G × G => p.1*p.2⁻¹) ⁻¹' interior K := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = g at hy
    subst y
    exact hin ⟨x,hx,rfl⟩
  obtain ⟨A,V,_,hv,hA,hg,ht⟩ := generalized_tube_lemma hb isCompact_singleton hn hp
  refine ⟨K,V,hK,hv,hg (Set.mem_singleton g),?_,?_⟩
  · intro x k l hk hl
    apply hi (x*g)
    · rw [← mul_assoc]; exact hout hk
    · rw [← mul_assoc]; exact hout hl
  intro y hy x hx
  have hh : x*y*y⁻¹ ∈ interior K := ht (show (x*y,y) ∈ A ×ˢ V from ⟨hA hx,hy⟩)
  simpa using interior_subset hh

theorem spinPeriod_right (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (ψ : BKSpinGroup → ℂ) (v : SpinLp q μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q ψ) (h : BKSpinGroup) :
    ⇑((spinRegular q μ).operator h v) =ᵐ[μ.restrict (spinDomain q)]
      spinPeriod q (fun x => ψ (x*h)) := by
  let _ := spin_right_invariant μ
  have hi (k : bkAppendixH3Subgroup q) (x : BKSpinGroup) :
      spinPeriod q ψ (k.val*x) = spinPeriod q ψ x := by
    unfold spinPeriod
    refine Eq.trans ?_ <|
      (Equiv.mulRight k).tsum_eq (fun l : bkAppendixH3Subgroup q => ψ (l.val*x))
    apply tsum_congr
    intro i
    change ψ (i.val*(k.val*x)) = ψ (i.val*k.val*x)
    rw [mul_assoc]
  have hr := (spinRight_preserving q μ h).quasiMeasurePreserving.ae_eq_comp hv
  unfold spinRegular
  rw [(spin_regular_action q μ).choose_spec]
  refine (spinLp_restricted q μ v h).symm.trans ?_
  refine hr.trans ?_
  apply Filter.Eventually.of_forall
  intro x
  change spinPeriod q ψ ((spinDomain_unique q (x*h)).choose.val*(x*h)) = _
  rw [hi]
  simp only [spinPeriod,mul_assoc]

theorem spinPeriod_smooth (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (v : SpinLp q μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (F ∘ bkSpinEntries))
    (U B : Set BKSpinGroup) (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      k.val*g ∈ U → l.val*g ∈ U → k = l) :
    bkSmoothVector (spinRegular q μ) v := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  intro g
  obtain ⟨K,V,hK,hV,hg,hki,hkv⟩ :=
    spin_translate_tube (bkAppendixH3Subgroup q) U B hu hb hbu hi g
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨W,hw,he⟩ := spinEntries_closed.isEmbedding.isOpen_iff.mp hV
  obtain ⟨T,ht⟩ := spinPatch_operator q μ hki
  let A (p : SpinEntries × SpinEntries) := F (spinEntryProduct p.2 p.1)
  have ha : ContDiff ℝ ∞ A := hf.comp (spinEntryProduct_smooth.comp (contDiff_snd.prodMk contDiff_fst))
  let p (x : K) := bkSpinEntries x.val
  have hp : Continuous p := spinEntries_closed.continuous.comp continuous_subtype_val
  let f (z : SpinEntries) : C(K,ℂ) :=
    ⟨fun x => A (z,p x),ha.continuous.comp (continuous_const.prodMk hp)⟩
  have hh := spin_curry_smooth p hp A ha f (fun _ _ => rfl)
  refine ⟨W,T ∘ f,hw,?_,((T.restrictScalars ℝ).contDiff.comp hh).contDiffOn,?_⟩
  · exact show g ∈ bkSpinEntries ⁻¹' W from he.symm ▸ hg
  intro h hm
  have hhv : h ∈ V := by rw [← he]; exact hm
  have heq : spinPatchZero (f (bkSpinEntries h)) = fun x => F (bkSpinEntries (x*h)) := by
    funext x
    by_cases hx : x ∈ K
    · rw [spinPatchZero_apply _ hx]
      rfl
    rw [spinPatchZero_out _ hx]
    exact Eq.symm (Classical.byContradiction fun hn => hx (hkv h hhv x (hs _ hn)))
  apply Lp.ext
  have h1 := ht (f (bkSpinEntries h))
  rw [heq] at h1
  exact h1.trans (spinPeriod_right q μ _ v hv h).symm

end Kontorovich.ApollonianLocalGlobal
