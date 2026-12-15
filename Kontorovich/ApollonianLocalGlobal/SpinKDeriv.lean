module
public import Kontorovich.ApollonianLocalGlobal.SpinSheetSmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Compact-direction derivatives of smooth quotient vectors. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology
local instance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : BKUnitaryAction V) (v : V) (hv : bkSmoothVector ρ v)

theorem spinKCurve_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun t => bkSpinEntries (bkKCurve i t)) := by
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun t => bkKMatrix i t j k)
  have hc : ContDiff ℝ ∞ (fun t : ℝ => (Real.cos t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hs : ContDiff ℝ ∞ (fun t : ℝ => (Real.sin t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bkKMatrix,-Complex.ofReal_cos,-Complex.ofReal_sin] <;> fun_prop

include hv in
theorem spin_orbit_path {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (p : A → BKSpinGroup) (hp : ContDiff ℝ ∞ (fun t => bkSpinEntries (p t))) :
    ContDiff ℝ ∞ (fun t => ρ.operator (p t) v) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨U,F,ho,ht,hf,he⟩ := hv (p t)
  refine ((hf.contDiffAt (ho.mem_nhds ht)).comp t hp.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds ht)] with y hy
  exact (he _ hy).symm

include hv in
private theorem spin_orbit_K_second (i j : Fin 3) :
    DifferentiableAt ℝ (fun t => ρ.operator (bkKCurve i t) (bkKDerivative ρ j v)) 0 := by
  let f (s t : ℝ) := ρ.operator (bkKCurve i s * bkKCurve j t) v
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply spin_orbit_path ρ v hv (fun p : ℝ × ℝ => bkKCurve i p.1 * bkKCurve j p.2)
    exact spinEntryProduct_smooth.comp (((spinKCurve_smooth i).comp contDiff_fst).prodMk
      ((spinKCurve_smooth j).comp contDiff_snd))
  have hd : ContDiff ℝ 1 (fun s => fderiv ℝ (f s) 0 (1:ℝ)) :=
    hf.fderiv_apply contDiff_const contDiff_const (by simp)
  have he : (fun s => ρ.operator (bkKCurve i s) (bkKDerivative ρ j v)) =
      (fun s => fderiv ℝ (f s) 0 (1:ℝ)) := by
    funext s
    let T := (ρ.operator (bkKCurve i s)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hh := ((spin_orbit_path ρ v hv (bkKCurve j) (spinKCurve_smooth j)).differentiable
      (by simp) 0).hasDerivAt
    have h := (T.hasFDerivAt.comp_hasDerivAt 0 hh).deriv
    have h' : T ∘ (fun t => ρ.operator (bkKCurve j t) v) = f s :=
      funext fun _ => (ρ.map_mul _ _ _).symm
    rw [h'] at h
    exact h.symm
  rw [he]
  exact hd.differentiable (by simp) _

theorem spin_smooth_bump {q : ℕ} {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    (x : SpinLp q μ) (hx : bkSmoothVector (spinRegular q μ) x) :
    ∃ B : SpinSmoothBump q μ, B.v = x := by
  refine ⟨⟨x,hx,?_,spin_orbit_K_second _ x hx⟩,rfl⟩
  intro i
  exact (spin_orbit_path _ x hx (bkKCurve i) (spinKCurve_smooth i)).differentiable (by simp) _

theorem spin_smooth_periodizations (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (V : Set BKSpinGroup) (hv : V ∈ 𝓝 1) :
    ∃ F : SpinEntries → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ g, F (bkSpinEntries g) ≠ 0 → g ∈ V) ∧ (∫ g, F (bkSpinEntries g) ∂μ) = 1 ∧
      let ψ := fun g => (F (bkSpinEntries g) : ℂ)
      ∃ hl : MemLp ψ 2 μ, ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      ∃ (P : SpinSmoothPair (4*q) μ) (Q : SpinSmoothPair 1 μ)
        (D : SpinSheetData (4*q) (spinSheets q S) μ P.x.v Q.x.v)
        (E : SpinSheetData (4*q) (spinSheets q S) μ P.y.v Q.y.v),
        D.ψ = ψ ∧ E.ψ = ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
        Q.x.v = Q.y.v ∧ ‖P.x.v‖ = ‖hl.toLp ψ‖ ∧ ‖P.y.v‖ = ‖hl.toLp ψ‖ ∧ ‖Q.x.v‖ = ‖hl.toLp ψ‖ := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  obtain ⟨U,hu,h1,hi⟩ := spin_injective_patch
  obtain ⟨K,hK,hin,hku⟩ := exists_compact_between isCompact_singleton hu (Set.singleton_subset_iff.mpr h1)
  have hk : K ∈ 𝓝 (1 : BKSpinGroup) := mem_interior_iff_mem_nhds.mp (hin (Set.mem_singleton _))
  obtain ⟨F,hF,hc,hp,hs,hM,hl,h⟩ := spin_bumps_all_levels μ (V ∩ K) (Filter.inter_mem hv hk)
  refine ⟨F,hF,hc,hp,fun g hg => (hs g hg).1,hM,hl,?_⟩
  intro q hq S a
  obtain ⟨X,Y,B,D,E,hD,hE,hd,he,hx,hy,hb,_⟩ := h q S a
  let G (z : SpinEntries) := (F z : ℂ)
  have hg : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hF
  have ht (x) (hx : G (bkSpinEntries x) ≠ 0) : x ∈ K :=
    (hs x (Complex.ofReal_ne_zero.mp hx)).2
  obtain ⟨hx',hb'⟩ := D.smooth G hg hD U K hu hK hku ht hi
  have hy' := (E.smooth G hg hE U K hu hK hku ht hi).1
  obtain ⟨x,rfl⟩ := spin_smooth_bump X hx'
  obtain ⟨y,rfl⟩ := spin_smooth_bump Y hy'
  obtain ⟨b,rfl⟩ := spin_smooth_bump B hb'
  exact ⟨⟨x,y⟩,⟨b,b⟩,D,E,hD,hE,hd,he,rfl,hx,hy,hb⟩

end Kontorovich.ApollonianLocalGlobal
