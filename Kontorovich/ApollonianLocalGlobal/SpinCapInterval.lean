module
public import Kontorovich.ApollonianLocalGlobal.SpinMovingSector

/-! BK (5.22). Use the minimum occupied height in each angular cell. Empty cells receive an empty radial interval. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical


def InnerCell.directions (X : InnerCell ℕ) (A : BisectorCartan) (g : BisectorSL2) :=
  A.left g ∈ bisectorCap X.left X.r ∧ sphereNeg (A.right g) ∈ bisectorCap X.right X.u ∧
  A.twist g ∈ bisectorArc X.arc

theorem spin_cap_interval (H : Finset BisectorSL2) (A : BisectorCartan) (V : InnerCell ℕ)
    (R Y w : ℝ) (hr : 2 ≤ R) (hry : R ≤ 4*Y) (hw : 0 < w)
    (hH : ∀ g ∈ H, g ∈ bkAppendixH3Subgroup 1 ∧ R < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < 4*Y)
    (hgap : ∀ g ∈ H, V.directions A g → ∀ u ∈ H, V.directions A u →
      bisectorFrobeniusSq u - bisectorFrobeniusSq g ≤ w*Y) :
    ∃ l b : ℝ, R ≤ l ∧ l ≤ b ∧ b ≤ 4*Y ∧ b-l ≤ 2*w*Y ∧
      ∀ g ∈ H, V.directions A g → g ∈ ({V with lo := l, hi := b}).region A := by
  let F := H.filter (V.directions A)
  have hy : 0 < Y := by linarith
  by_cases hn : F.Nonempty
  · obtain ⟨g,hg,hmin⟩ := F.exists_min_image bisectorFrobeniusSq hn
    obtain ⟨hg',hdir⟩ := mem_filter.mp hg
    obtain ⟨_,hl,hu⟩ := hH g hg'
    let l := bisectorFrobeniusSq g
    refine ⟨l,min (4*Y) (l+2*w*Y),hl.le,le_min hu.le (by linarith [show 0 < w*Y by positivity]),
      min_le_left _ _,sub_le_iff_le_add.mpr (by rw [add_comm]; exact min_le_right _ _),?_⟩
    intro u hU hD
    obtain ⟨hu',hr',hy'⟩ := hH u hU
    have hh := hgap g hg' hdir u hU hD
    exact ⟨⟨hu',bisector_radial_pos_of_two_lt A _ (hr.trans_lt hr'),hD.1,hD.2.1,hD.2.2,
      lt_min hy' (by dsimp only [l]; linarith [show 0 < w*Y by positivity])⟩,
      hmin u (mem_filter.mpr ⟨hU,hD⟩)⟩
  · refine ⟨R,R,le_rfl,le_rfl,hry,by rw [sub_self]; positivity,?_⟩
    exact fun g hg hd => (hn ⟨g,mem_filter.mpr ⟨hg,hd⟩⟩).elim

theorem spin_cap_cover (A : BisectorCartan) (H : Finset BisectorSL2)
    (R Y w : ℝ) (hr : 2 ≤ R) (hry : R ≤ 4*Y) (hw : 0 < w)
    (hH : ∀ g ∈ H, g ∈ bkAppendixH3Subgroup 1 ∧ R < bisectorFrobeniusSq g ∧ bisectorFrobeniusSq g < 4*Y)
    (S : Finset ℕ) (V : ℕ → InnerCell ℕ)
    (hcover : ∀ g ∈ H, ∃ i ∈ S, (V i).directions A g)
    (hgap : ∀ i ∈ S, ∀ g ∈ H, (V i).directions A g → ∀ u ∈ H, (V i).directions A u →
      bisectorFrobeniusSq u - bisectorFrobeniusSq g ≤ w*Y) :
    ∃ l b : ℕ → ℝ, (∀ i ∈ S, R ≤ l i ∧ l i ≤ b i ∧ b i ≤ 4*Y ∧ b i-l i ≤ 2*w*Y) ∧
      ∀ g ∈ H, ∃ i ∈ S, g ∈ ({V i with lo := l i, hi := b i}).region A := by
  choose! l b hh using fun i hi => spin_cap_interval H A (V i) R Y w hr hry hw hH (hgap i hi)
  refine ⟨l,b,fun i hi => ⟨(hh i hi).1,(hh i hi).2.1,(hh i hi).2.2.1,(hh i hi).2.2.2.1⟩,?_⟩
  intro g hg
  obtain ⟨i,hi,hd⟩ := hcover g hg
  exact ⟨i,hi,(hh i hi).2.2.2.2 g hg hd⟩

end Kontorovich.ApollonianLocalGlobal
