module
public import Kontorovich.ApollonianLocalGlobal.SpinSheetShift
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! BK (5.5). Pick a smooth, nonnegative, unit-mass bump on an
arbitrarily small injective patch. Norm growth is a separate estimate. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology InnerProductSpace

local instance spinBumpBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

theorem spinEntries_closed : Topology.IsClosedEmbedding bkSpinEntries := by
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)

theorem spin_unit_bump (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (V : Set BKSpinGroup) (hv : V ∈ 𝓝 1) :
    ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ g, F (bkSpinEntries g) ≠ 0 → g ∈ V) ∧
      (∫ g, F (bkSpinEntries g) ∂μ) = 1 ∧
      MemLp (fun g => (F (bkSpinEntries g) : ℂ)) 2 μ := by
  have he := spinEntries_closed
  rw [he.isEmbedding.nhds_eq_comap] at hv
  obtain ⟨U,hu,h⟩ := Filter.mem_comap.mp hv
  obtain ⟨f,hs,hk,hf,hr,h1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hu
  let ψ := f ∘ bkSpinEntries
  have hc : Continuous ψ := hf.continuous.comp he.continuous
  have ht : HasCompactSupport ψ := hk.comp_isClosedEmbedding he
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) ht
  have hp (x) : 0 ≤ f x := (hr ⟨x,rfl⟩).1
  let M := ∫ g, ψ g ∂μ
  have hm : 0 < M := integral_pos_of_integrable_nonneg_ne_zero hc hi
    (fun g => hp _) (x := 1) (by change f _ ≠ 0; rw [h1]; norm_num)
  refine ⟨fun x => M⁻¹*f x,contDiff_const.mul hf,hk.mul_left,
    fun x => mul_nonneg (by positivity) (hp x),?_,?_,?_⟩
  · intro g hg
    apply h
    exact hs (subset_tsupport f (right_ne_zero_of_mul hg))
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · have hh : Continuous (fun g => ((M⁻¹*f (bkSpinEntries g) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul hc)
    apply hh.memLp_of_hasCompactSupport
    exact (ht.mul_left).comp_left (g := Complex.ofReal) (by simp)

theorem spin_bumps_all_levels (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (V : Set BKSpinGroup) (hv : V ∈ 𝓝 1) :
    ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, 0 ≤ F x) ∧
      (∀ g, F (bkSpinEntries g) ≠ 0 → g ∈ V) ∧ (∫ g, F (bkSpinEntries g) ∂μ) = 1 ∧
      let ψ := fun g => (F (bkSpinEntries g) : ℂ)
      ∃ hl : MemLp ψ 2 μ, ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      ∃ (X Y : SpinLp (4*q) μ) (B : SpinLp 1 μ)
        (D : SpinSheetData (4*q) (spinSheets q S) μ X B)
        (E : SpinSheetData (4*q) (spinSheets q S) μ Y B),
        D.ψ = ψ ∧ E.ψ = ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
        ‖X‖ = ‖hl.toLp ψ‖ ∧ ‖Y‖ = ‖hl.toLp ψ‖ ∧ ‖B‖ = ‖hl.toLp ψ‖ ∧
        ∀ v : SpinLp 1 μ, let L := (spin_cover_operator (4*q) μ).choose
          ⟪L v,X⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,B⟫_ℂ ∧
          ⟪L v,Y⟫_ℂ = Real.sqrt (spinSheets q S) • ⟪v,B⟫_ℂ := by
  obtain ⟨U,ho,h1,hu⟩ := spin_injective_patch
  obtain ⟨F,hF,hk,hp,hs,hi,hl⟩ := spin_unit_bump μ (V ∩ U) (Filter.inter_mem hv (ho.mem_nhds h1))
  refine ⟨F,hF,hk,hp,fun g h => (hs g h).1,hi,hl,?_⟩
  intro q hq S a
  have hm := (Complex.continuous_ofReal.comp (hF.continuous.comp spinEntries_closed.continuous)).measurable
  apply spin_periodized_coset q S a μ _ hm hl
  intro g k l hk hl
  exact hu g k l (hs _ (by (expose_names; exact Complex.ofReal_ne_zero.mp hk))).2 (hs _ (by (expose_names; exact Complex.ofReal_ne_zero.mp hl))).2

end Kontorovich.ApollonianLocalGlobal
