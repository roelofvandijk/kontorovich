module
public import Kontorovich.ApollonianLocalGlobal.SpinSobolev
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! BK (5.5)–(5.10). A single ambient kernel supplies the two quotient
coefficients. The only Sobolev cost is on the base quotient. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff Topology
local instance spinKernelBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

structure SpinKernel (μ : Measure BKSpinGroup) where
  F : SpinEntries → ℝ
  smooth : ContDiff ℝ ∞ F
  nonneg : ∀ x, 0 ≤ F x
  mass : (∫ g, F (bkSpinEntries g) ∂μ) = 1
  U : Set BKSpinGroup
  B : Set BKSpinGroup
  isOpen : IsOpen U
  compact : IsCompact B
  sub : B ⊆ U
  support : ∀ x, F (bkSpinEntries x) ≠ 0 → x ∈ B
  patch : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
    k.val*g ∈ U → l.val*g ∈ U → k = l

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]

def SpinKernel.ψ (K : SpinKernel μ) (g : BKSpinGroup) := (K.F (bkSpinEntries g) : ℂ)

private theorem spin_kernel_exists (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (V : Set BKSpinGroup) (hv : V ∈ 𝓝 1) : ∃ K : SpinKernel μ, K.B ⊆ V := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  obtain ⟨U,hu,h1,hi⟩ := spin_injective_patch
  obtain ⟨W,hw,ho,hw1⟩ := mem_nhds_iff.mp (Filter.inter_mem hv (hu.mem_nhds h1))
  obtain ⟨B,hB,hin,hbw⟩ := exists_compact_between isCompact_singleton ho (Set.singleton_subset_iff.mpr hw1)
  have hk : B ∈ 𝓝 (1 : BKSpinGroup) := mem_interior_iff_mem_nhds.mp (hin (Set.mem_singleton _))
  obtain ⟨F,hF,_,hp,hs,hM,_⟩ := spin_unit_bump μ B hk
  exact ⟨⟨F,hF,hp,hM,U,B,hu,hB,fun _ hx => (hw (hbw hx)).2,hs,hi⟩,
    fun _ hx => (hw (hbw hx)).1⟩

theorem SpinKernel.pairs (K : SpinKernel μ) (q : ℕ) [NeZero q]
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) :
    ∃ (P : SpinSmoothPair (4*q) μ) (Q : SpinSmoothPair 1 μ)
      (D : SpinSheetData (4*q) (spinSheets q S) μ P.x.v Q.x.v)
      (E : SpinSheetData (4*q) (spinSheets q S) μ P.y.v Q.y.v),
      D.ψ = K.ψ ∧ E.ψ = K.ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
      Q.x.v = Q.y.v ∧ P.size = Q.size := by
  let G (z : SpinEntries) := (K.F z : ℂ)
  have hg : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp K.smooth
  have ht (x) (hx : G (bkSpinEntries x) ≠ 0) : x ∈ K.B :=
    K.support x (Complex.ofReal_ne_zero.mp hx)
  have hc : Continuous K.ψ := hg.continuous.comp spinEntries_closed.continuous
  have hk : HasCompactSupport K.ψ := HasCompactSupport.of_support_subset_isCompact K.compact
    (fun x hx => ht x hx)
  have hl : MemLp K.ψ 2 μ := hc.memLp_of_hasCompactSupport hk
  obtain ⟨X,Y,B,D,E,hD,hE,hd,he,_⟩ := spin_periodized_coset q S a μ K.ψ hc.measurable hl
    (fun g k l h k' => K.patch g k l (K.sub (ht _ h)) (K.sub (ht _ k')))
  obtain ⟨hx',hb'⟩ := D.smooth G hg hD K.U K.B K.isOpen K.compact K.sub ht K.patch
  have hy' := (E.smooth G hg hE K.U K.B K.isOpen K.compact K.sub ht K.patch).1
  have hm : 0 < spinSheets q S := Nat.card_pos
  have hx := D.sobolev K.isOpen K.compact K.sub K.patch G hg hD ht hm
    (by rw [hd]; exact spinSheetShift_distinct q S 1)
  have hy := E.sobolev K.isOpen K.compact K.sub K.patch G hg hE ht hm
    (by rw [he]; exact spinSheetShift_distinct q S a)
  obtain ⟨x,rfl⟩ := spin_smooth_bump X hx'
  obtain ⟨y,rfl⟩ := spin_smooth_bump Y hy'
  obtain ⟨b,rfl⟩ := spin_smooth_bump B hb'
  refine ⟨⟨x,y⟩,⟨b,b⟩,D,E,hD,hE,hd,he,rfl,?_⟩
  simp only [SpinSmoothPair.size,hx,hy]

def SpinKernel.level (K : SpinKernel μ) (q : ℕ) [NeZero q]
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) :=
  (K.pairs q S a).choose

def SpinKernel.base (K : SpinKernel μ) :=
  (K.pairs 1 ⊤ 1).choose_spec.choose

theorem SpinKernel.data (K : SpinKernel μ) (q : ℕ) [NeZero q]
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) :
    let P := K.level q S a
    let Q := K.base
    ∃ (D : SpinSheetData (4*q) (spinSheets q S) μ P.x.v Q.x.v)
      (E : SpinSheetData (4*q) (spinSheets q S) μ P.y.v Q.y.v),
      D.ψ = K.ψ ∧ E.ψ = K.ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
      Q.x.v = Q.y.v ∧ P.size = Q.size := by
  intro P Q
  let R := (K.pairs q S a).choose_spec.choose
  obtain ⟨D,E,hD,hE,hd,he,hb,hsize⟩ := (K.pairs q S a).choose_spec.choose_spec
  obtain ⟨D₀,E₀,hD₀,hE₀,_,_,hb₀,_⟩ := (K.pairs 1 ⊤ 1).choose_spec.choose_spec
  have hx : R.x.v = Q.x.v := by
    apply Lp.ext
    have hu := D.base
    have hv := D₀.base
    rw [hD] at hu
    rw [hD₀] at hv
    exact hu.trans hv.symm
  have hy : R.y.v = Q.y.v := hb.symm.trans (hx.trans hb₀)
  have extB (x y : SpinSmoothBump 1 μ) (h : x.v = y.v) : x = y := by
    cases x; cases y; congr 1
  have extP (x y : SpinSmoothPair 1 μ) (h : x.x.v = y.x.v) (h' : x.y.v = y.y.v) : x = y := by
    cases x; cases y; congr 1
    · exact extB _ _ h
    · exact extB _ _ h'
  have heq := extP R Q hx hy
  have ht : ∃ (D : SpinSheetData (4*q) (spinSheets q S) μ P.x.v R.x.v)
      (E : SpinSheetData (4*q) (spinSheets q S) μ P.y.v R.y.v),
      D.ψ = K.ψ ∧ E.ψ = K.ψ ∧ D.shift = spinSheetShift q S 1 ∧ E.shift = spinSheetShift q S a ∧
      R.x.v = R.y.v ∧ P.size = R.size := ⟨D,E,hD,hE,hd,he,hb,hsize⟩
  rwa [heq] at ht

end Kontorovich.ApollonianLocalGlobal
