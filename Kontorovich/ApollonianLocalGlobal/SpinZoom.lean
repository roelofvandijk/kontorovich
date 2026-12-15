module
public import Kontorovich.ApollonianLocalGlobal.SpinSmallVolume
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Scale the compact derivatives before estimating on a fixed compact set. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff

def spinKPath (i : Fin 3) (x : SpinEntries) (t : ℝ) :=
  spinEntryProduct x (bkSpinEntries (bkKCurve i t))

def spinZoom (r : ℝ) (x : SpinEntries) := r⁻¹ • (x - bkSpinEntries 1)

def spinScaledD (i : Fin 3) (F : ℝ → SpinEntries → ℂ) (r : ℝ) (z : SpinEntries) :=
  fderiv ℝ (F r) z (deriv (spinKPath i (bkSpinEntries 1 + r • z)) 0)

theorem spinKPath_zero (i : Fin 3) (x : SpinEntries) : spinKPath i x 0 = x := by
  have he : bkKCurve i 0 = 1 := by
    apply Matrix.SpecialLinearGroup.ext
    intro j k
    change bkKMatrix i 0 j k = (1 : BisectorMatrix) j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [bkKMatrix,Matrix.one_apply]
  unfold spinKPath
  rw [he]
  funext j k
  simp [spinEntryProduct,bkSpinEntries,Matrix.one_apply]

theorem spinKPath_smooth (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (spinKPath i)) := by
  exact spinEntryProduct_smooth.comp (contDiff_fst.prodMk ((spinKCurve_smooth i).comp contDiff_snd))

private theorem spinScaledD_smooth (i : Fin 3) (F : ℝ → SpinEntries → ℂ)
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) :
    ContDiff ℝ ∞ (Function.uncurry (spinScaledD i F)) := by
  have hd : ContDiff ℝ ∞ (fun x => deriv (spinKPath i x) 0) :=
    (spinKPath_smooth i).fderiv_apply contDiff_const contDiff_const (by simp)
  have he : ContDiff ℝ ∞ (fun p : ℝ × SpinEntries => fderiv ℝ (F p.1) p.2) := by
    let G (p : ℝ × SpinEntries) (z : SpinEntries) := F p.1 z
    have hg : ContDiff ℝ ∞ (Function.uncurry G) :=
      hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact hg.fderiv contDiff_snd (by simp)
  exact he.clm_apply (hd.comp (contDiff_const.add (contDiff_fst.smul contDiff_snd)))

private theorem spinKD_zoom (i : Fin 3) (F : ℝ → SpinEntries → ℂ)
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) (r : ℝ) (hr : 0 < r) :
    spinKD i (F r ∘ spinZoom r) = fun x => r⁻¹ • spinScaledD i F r (spinZoom r x) := by
  funext x
  have he : bkSpinEntries 1 + r • spinZoom r x = x := by
    rw [spinZoom,smul_inv_smul₀ hr.ne',add_sub_cancel]
  have hh : ContDiff ℝ ∞ (F r) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hc : ContDiff ℝ ∞ (spinKPath i x) :=
    (spinKPath_smooth i).comp (contDiff_const.prodMk contDiff_id)
  have hd := ((hc.differentiable (by simp) 0).hasDerivAt.sub_const (bkSpinEntries 1)).const_smul r⁻¹
  have ht := ((hh.differentiable (by simp)) (spinZoom r (spinKPath i x 0))).hasFDerivAt
  have h := (ht.comp_hasDerivAt 0 hd).deriv
  rw [spinKPath_zero,map_smul] at h
  rw [spinScaledD,he]
  exact h

theorem spinKD_smul (i : Fin 3) {F : SpinEntries → ℂ} (hf : ContDiff ℝ ∞ F) (c : ℝ) :
    spinKD i (fun x => c • F x) = fun x => c • spinKD i F x := by
  funext x
  have hc : ContDiff ℝ ∞ (spinKPath i x) :=
    (spinKPath_smooth i).comp (contDiff_const.prodMk contDiff_id)
  exact (((hf.comp hc).differentiable (by simp) 0).hasDerivAt.const_smul c).deriv

private theorem spinKD_zoom_two (i j : Fin 3) (F : ℝ → SpinEntries → ℂ)
    (hf : ContDiff ℝ ∞ (Function.uncurry F)) (r : ℝ) (hr : 0 < r) :
    spinKD i (spinKD j (F r ∘ spinZoom r)) =
      fun x => (r⁻¹*r⁻¹) • spinScaledD i (spinScaledD j F) r (spinZoom r x) := by
  have hs := spinScaledD_smooth j F hf
  have hc : ContDiff ℝ ∞ (spinScaledD j F r ∘ spinZoom r) := by
    have hh : ContDiff ℝ ∞ (spinScaledD j F r) := hs.comp (contDiff_const.prodMk contDiff_id)
    exact hh.comp (by unfold spinZoom; fun_prop)
  rw [spinKD_zoom j F hf r hr]
  erw [spinKD_smul i hc,spinKD_zoom i _ hs r hr]
  simp only [mul_smul]

theorem spin_zoom_bound (F : SpinEntries → ℂ) (hf : ContDiff ℝ ∞ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ x : SpinEntries, ‖spinZoom r x‖ ≤ 1 →
      ∀ i j : Fin 3, ‖spinKD i (F ∘ spinZoom r) x‖ ≤ r⁻¹*C ∧
        ‖spinKD i (spinKD j (F ∘ spinZoom r)) x‖ ≤ (r⁻¹*r⁻¹)*C := by
  let G := fun _ : ℝ => F
  have hg : ContDiff ℝ ∞ (Function.uncurry G) := hf.comp contDiff_snd
  let K := Set.Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0 : SpinEntries) 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let A (i : Fin 3) := Function.uncurry (spinScaledD i G)
  let B (i j : Fin 3) := Function.uncurry (spinScaledD i (spinScaledD j G))
  have ha (i) : Continuous (A i) := (spinScaledD_smooth i G hg).continuous
  have hb (i j) : Continuous (B i j) :=
    (spinScaledD_smooth i _ (spinScaledD_smooth j G hg)).continuous
  let H (z : ℝ × SpinEntries) := ∑ i : Fin 3, (‖A i z‖ + ∑ j : Fin 3, ‖B i j z‖)
  have hc : Continuous H := by unfold H; fun_prop
  obtain ⟨C,hC⟩ := (hk.image hc).bddAbove
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro r hr hr' x hx i j
  let z := (r,spinZoom r x)
  have hz : z ∈ K := ⟨⟨hr.le,hr'⟩,by simpa [Metric.mem_closedBall,z] using hx⟩
  have hh : ‖A i z‖ + ∑ k : Fin 3, ‖B i k z‖ ≤ max C 1 :=
    (Finset.single_le_sum (f := fun l => ‖A l z‖ + ∑ k : Fin 3, ‖B l k z‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans ((hC ⟨z,hz,rfl⟩).trans (le_max_left _ _))
  have ha' : ‖A i z‖ ≤ max C 1 := (le_add_of_nonneg_right (by positivity)).trans hh
  have hb' : ‖B i j z‖ ≤ max C 1 :=
    (Finset.single_le_sum (f := fun k => ‖B i k z‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hh)
  change ‖spinKD i (G r ∘ spinZoom r) x‖ ≤ _ ∧ ‖spinKD i (spinKD j (G r ∘ spinZoom r)) x‖ ≤ _
  rw [spinKD_zoom i G hg r hr,spinKD_zoom_two i j G hg r hr,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact ⟨mul_le_mul_of_nonneg_left ha' (by positivity),mul_le_mul_of_nonneg_left hb' (by positivity)⟩

end Kontorovich.ApollonianLocalGlobal
