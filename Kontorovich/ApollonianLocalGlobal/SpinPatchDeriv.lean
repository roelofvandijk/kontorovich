module
public import Kontorovich.ApollonianLocalGlobal.SpinKDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Compact-direction differentiation commutes with periodization. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Topology ContDiff Classical

def spinKD (i : Fin 3) (F : SpinEntries → ℂ) (z : SpinEntries) :=
  deriv (fun t => F (spinEntryProduct z (bkSpinEntries (bkKCurve i t)))) 0

theorem spinKD_smooth (i : Fin 3) {F : SpinEntries → ℂ} (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (spinKD i F) := by
  let f (z : SpinEntries) (t : ℝ) := F (spinEntryProduct z (bkSpinEntries (bkKCurve i t)))
  have hh : ContDiff ℝ ∞ (Function.uncurry f) :=
    hf.comp (spinEntryProduct_smooth.comp (contDiff_fst.prodMk ((spinKCurve_smooth i).comp contDiff_snd)))
  exact hh.fderiv_apply contDiff_const contDiff_const (by simp)

theorem spinKD_support (i : Fin 3) {F : SpinEntries → ℂ} {B : Set BKSpinGroup}
    (hb : IsCompact B) (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (x : BKSpinGroup) (hx : spinKD i F (bkSpinEntries x) ≠ 0) : x ∈ B := by
  by_contra hn
  have he : bkKCurve i 0 = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro j k
    change bkKMatrix i 0 j k = (1 : BisectorMatrix) j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [bkKMatrix,Matrix.one_apply]
  have hc : Continuous (bkKCurve i) :=
    spinEntries_closed.isEmbedding.continuous_iff.mpr (spinKCurve_smooth i).continuous
  have h : (fun t => F (bkSpinEntries (x*bkKCurve i t))) =ᶠ[𝓝 0] fun _ => 0 := by
    have hh : (fun t => x*bkKCurve i t) 0 ∈ Bᶜ := by simpa [he] using hn
    filter_upwards [(continuous_const.mul hc).continuousAt.preimage_mem_nhds
      (hb.isClosed.isOpen_compl.mem_nhds hh)] with t ht
    exact Classical.byContradiction fun h' => ht (hs _ h')
  apply hx
  exact h.deriv_eq.trans (deriv_const _ _)

private theorem spinPatch_deriv {K : Set BKSpinGroup} [CompactSpace K] (f : ℝ → C(K,ℂ))
    (hf : DifferentiableAt ℝ f 0) (φ : ℝ → BKSpinGroup → ℂ)
    (he : ∀ᶠ t in 𝓝 0, spinPatchZero (f t) = φ t) :
    spinPatchZero (deriv f 0) = fun g => deriv (fun t => φ t g) 0 := by
  funext g
  by_cases hg : g ∈ K
  · let T : C(K,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ ⟨g,hg⟩
    have hh : (fun t => φ t g) =ᶠ[𝓝 0] T ∘ f := by
      filter_upwards [he] with t ht
      rw [← ht,spinPatchZero_apply _ hg]
      rfl
    rw [spinPatchZero_apply _ hg,hh.deriv_eq,(T.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).deriv]
    rfl
  have hh : (fun t => φ t g) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [he] with t ht
    rw [← ht,spinPatchZero_out _ hg]
  rw [spinPatchZero_out _ hg,hh.deriv_eq,deriv_const]

theorem spinPeriod_deriv (i : Fin 3) (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) (v : SpinLp q μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (F ∘ bkSpinEntries))
    (U B : Set BKSpinGroup) (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup q),
      k.val*g ∈ U → l.val*g ∈ U → k = l) :
    ⇑(bkKDerivative (spinRegular q μ) i v) =ᵐ[μ.restrict (spinDomain q)]
      spinPeriod q (spinKD i F ∘ bkSpinEntries) := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  let g := bkKCurve i 0
  obtain ⟨K,V,hK,hV,hg,hki,hkv⟩ :=
    spin_translate_tube (bkAppendixH3Subgroup q) U B hu hb hbu hi g
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨T,ht⟩ := spinPatch_operator q μ hki
  let A (p : SpinEntries × SpinEntries) := F (spinEntryProduct p.2 p.1)
  have ha : ContDiff ℝ ∞ A := hf.comp (spinEntryProduct_smooth.comp (contDiff_snd.prodMk contDiff_fst))
  let p (x : K) := bkSpinEntries x.val
  have hp : Continuous p := spinEntries_closed.continuous.comp continuous_subtype_val
  let f (z : SpinEntries) : C(K,ℂ) :=
    ⟨fun x => A (z,p x),ha.continuous.comp (continuous_const.prodMk hp)⟩
  have hh := spin_curry_smooth p hp A ha f (fun _ _ => rfl)
  let w (t : ℝ) := f (bkSpinEntries (bkKCurve i t))
  have hd : DifferentiableAt ℝ w 0 :=
    (hh.comp (spinKCurve_smooth i)).differentiable (by simp) _
  let φ (t : ℝ) (x : BKSpinGroup) := F (bkSpinEntries (x*bkKCurve i t))
  have hc : Continuous (bkKCurve i) :=
    spinEntries_closed.isEmbedding.continuous_iff.mpr (spinKCurve_smooth i).continuous
  have he : ∀ᶠ t in 𝓝 0, spinPatchZero (w t) = φ t := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hV.mem_nhds hg)] with t ht
    funext x
    by_cases hx : x ∈ K
    · rw [spinPatchZero_apply _ hx]
      rfl
    rw [spinPatchZero_out _ hx]
    exact Eq.symm (Classical.byContradiction fun hn => hx (hkv _ ht x (hs _ hn)))
  let R := T.restrictScalars ℝ
  have hr : (fun t => (spinRegular q μ).operator (bkKCurve i t) v) =ᶠ[𝓝 0] R ∘ w := by
    filter_upwards [he] with t h
    apply Lp.ext
    have hu := ht (w t)
    rw [h] at hu
    exact (spinPeriod_right q μ _ v hv _).trans hu.symm
  rw [bkKDerivative]; erw [hr.deriv_eq,(R.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv]
  have h := ht (deriv w 0)
  rw [spinPatch_deriv w hd φ he] at h
  exact h

theorem spin_shift_deriv (i : Fin 3) {q : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F)
    (U B : Set BKSpinGroup) (hu : IsOpen U) (hb : IsCompact B) (hbu : B ⊆ U)
    (hs : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B)
    (hi : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      k.val*g ∈ U → l.val*g ∈ U → k = l) (a : bkAppendixH3Subgroup 1) (v : SpinLp q μ)
    (hv : ⇑v =ᵐ[μ.restrict (spinDomain q)] spinPeriod q (fun x => F (bkSpinEntries (a.val*x)))) :
    ⇑(bkKDerivative (spinRegular q μ) i v) =ᵐ[μ.restrict (spinDomain q)]
      spinPeriod q (fun x => spinKD i F (bkSpinEntries (a.val*x))) := by
  let G (z : SpinEntries) := F (spinEntryProduct (bkSpinEntries a.val) z)
  have hg : ContDiff ℝ ∞ G :=
    hf.comp (spinEntryProduct_smooth.comp (contDiff_const.prodMk contDiff_id))
  have hk : IsCompact ((a.val * ·) ⁻¹' B) := by
    exact (Homeomorph.mulLeft a.val).isClosedEmbedding.isCompact_preimage hb
  have he : (fun x => spinKD i F (bkSpinEntries (a.val*x))) = spinKD i G ∘ bkSpinEntries := by
    funext x
    change deriv (fun t => F (bkSpinEntries (a.val*x*bkKCurve i t))) 0 =
      deriv (fun t => F (bkSpinEntries (a.val*(x*bkKCurve i t)))) 0
    simp only [mul_assoc]
  rw [he]
  refine spinPeriod_deriv i q μ G hg v hv ((a.val * ·) ⁻¹' U) _ (hu.preimage
    (continuous_const.mul continuous_id)) hk (Set.preimage_mono hbu) (fun x => hs (a.val*x)) ?_
  intro g k l hk hl
  let i := Subgroup.inclusion (h3Level_le q)
  have he : a*i k = a*i l := hi g _ _
    (by change a.val*(k.val*g) ∈ U at hk; simpa [i,mul_assoc] using hk)
    (by change a.val*(l.val*g) ∈ U at hl; simpa [i,mul_assoc] using hl)
  have hh : i k = i l := mul_left_cancel he
  exact Subtype.ext (congrArg (fun x : bkAppendixH3Subgroup 1 => x.val) hh)



theorem spin_deriv_sum {q m : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    (i : Fin 3) (v : Fin m → SpinLp q μ)
    (hv : ∀ j, bkSmoothVector (spinRegular q μ) (v j)) (c : ℝ) :
    bkKDerivative (spinRegular q μ) i (c • ∑ j, v j) =
      c • ∑ j, bkKDerivative (spinRegular q μ) i (v j) := by
  let ρ := spinRegular q μ
  have hd (j) := ((spin_orbit_path ρ _ (hv j) (bkKCurve i) (spinKCurve_smooth i)).differentiable
    (by simp) 0).hasDerivAt
  have hh := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).const_smul (c:ℂ)
  have he : (fun t => ρ.operator (bkKCurve i t) ((c:ℂ) • ∑ j, v j)) =
      (fun t => (c:ℂ) • ∑ j, ρ.operator (bkKCurve i t) (v j)) := by
    funext t
    rw [map_smul,map_sum]
  change deriv (fun t => ρ.operator (bkKCurve i t) ((c:ℂ) • ∑ j, v j)) 0 = _
  rw [he]
  exact hh.deriv

end Kontorovich.ApollonianLocalGlobal
