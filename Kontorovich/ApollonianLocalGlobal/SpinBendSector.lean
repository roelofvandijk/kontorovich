module
public import Kontorovich.ApollonianLocalGlobal.SpinCapInterval
public import Kontorovich.ApollonianLocalGlobal.SpinBendHeight

/-! BK (5.22). Count the moving bend boundary using a cover in the two angular coordinates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

theorem spin_bend_sector_count (A : BisectorCartan) (δ D κ : ℝ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hd : 1 < δ) (hd' : δ < 2) (cap : CapRate A δ D κ ν) :
    ∃ c θ B R : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ R ∧ θ = cap.θ ∧
    ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (T Y ξ w : ℝ)
      (S : Finset ℕ) (V : ℕ → InnerCell ℕ),
      let H := spinBendBand s σ a T Y ξ
      let d := spinBendWidth s a Y ξ
      0 < T → R ≤ 4*Y → 0 < ξ → 0 < w → spinBendScale s a * R + d < T/100 →
      1600*d ≤ T*w →
      (∀ g ∈ H, ∃ i ∈ S, (V i).directions A g) →
      (∀ i ∈ S, let X := V i
        0 ≤ X.r ∧ X.r ≤ 2 ∧ 0 ≤ X.u ∧ X.u ≤ 2 ∧
        bisectorCapBoundaryBound ν D κ X.left X.r ∧
        bisectorCapBoundaryBound ν D κ X.right X.u) →
      (∀ i ∈ S, ∀ g ∈ H, (V i).directions A g → ∀ u ∈ H, (V i).directions A u →
        spinCutBend s σ a g * bisectorFrobeniusSq u -
          spinCutBend s σ a u * bisectorFrobeniusSq g ≤ T*w*Y/200) →
      (H.card:ℝ) ≤ 8*c*(2*w)*Y^δ*(∑ i ∈ S, (V i).angular ν) + (S.card:ℝ)*(32*B*Y^θ) := by
  obtain ⟨c,θ,B,R,hc,ht,ht',hb,hr,heq,h⟩ := spin_moving_sector_count A δ D κ ν hd hd' cap
  refine ⟨c,θ,B,R,hc,ht,ht',hb,hr,heq,?_⟩
  intro s σ a T Y ξ w S V H d hT hry hξ hw hl hdw hcover hcap hcross
  have hy : 0 < Y := by linarith
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hdn : 0 ≤ d := by unfold d spinBendWidth; positivity
  have hH (g) (hg : g ∈ H) : g ∈ bkAppendixH3Subgroup 1 ∧ R < bisectorFrobeniusSq g ∧
      bisectorFrobeniusSq g < 4*Y := by
    have hh := (Set.Finite.mem_toFinset (spin_height_finite 1 (4*Y))).mp (mem_filter.mp hg).1
    exact ⟨hh.1,spinBendBand_height s σ a hl hg,hh.2⟩
  have hgap (i) (hi : i ∈ S) (g) (hg : g ∈ H) (hgi : (V i).directions A g)
      (u) (hu : u ∈ H) (hui : (V i).directions A u) :
      bisectorFrobeniusSq u - bisectorFrobeniusSq g ≤ w*Y :=
    spin_bend_radial_gap hT hy hdn hdw (by linarith only [hr,(hH g hg).2.1]) (hH g hg).2.2.le
      (by linarith only [hr,(hH u hu).2.1]) (hH u hu).2.2.le
      (mem_filter.mp hg).2 (mem_filter.mp hu).2 (hcross i hi g hg hgi u hu hui)
  obtain ⟨l,b,hbounds,hcvr⟩ := spin_cap_cover A H R Y w hr hry hw hH S V hcover hgap
  let W (i : ℕ) : InnerCell ℕ := {V i with lo := l i, hi := b i}
  refine h H Y (2*w) S W hy hcvr ?_
  intro i hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hcap i hi
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hbounds i hi⟩

end Kontorovich.ApollonianLocalGlobal
