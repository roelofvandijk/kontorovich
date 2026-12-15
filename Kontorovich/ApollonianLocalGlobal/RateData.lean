module
public import Kontorovich.ApollonianLocalGlobal.SpinLayer
public import Kontorovich.ApollonianLocalGlobal.InnerCells
public import Kontorovich.ApollonianLocalGlobal.H3Domain
public import Kontorovich.ApollonianLocalGlobal.ProjectedBumps
public import Kontorovich.ApollonianLocalGlobal.SpinWeightedCount
public import Kontorovich.ApollonianLocalGlobal.SpinBendBand
public import Kontorovich.ApollonianLocalGlobal.SpinFramePole
public import Kontorovich.ApollonianLocalGlobal.SpinSeedPole
public import Kontorovich.ApollonianLocalGlobal.EffectiveSaving

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical ContDiff

/-- Numerical input for Theorem 1.2. These are the individual counting estimates
before the parameter choice, with a rational common margin. No exceptional-set
or shell estimate is a field. The geometric and analytic providers below yield
one certificate for all seeds. Only g is used by the executable calculation. -/
structure BKRateData (g : ℚ) where
  A : BisectorCartan
  δ : ℝ
  D : ℝ
  α : ℝ
  ν : Measure BisectorSphere
  prob : IsProbabilityMeasure ν
  lo : 1 < δ
  hi : δ < 2
  posD : 0 < D
  posα : 0 < α
  radii : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ t ∈ Set.Icc r (2*r), bisectorCapBoundaryBound ν D α x t
  support : ∀ z : BisectorSphere, z = spinNorth ∨ z = spinSouth ∨
    (∃ (σ : Equiv.Perm (Fin 4)) (t : ℝ), 1 ≤ t ∧ t ≤ 9 ∧
      (t:ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ)) →
    ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal
  fixed : CapRate A δ 8 (1/2) ν
  moving : CapRate A δ D α ν
  pos : 0 < (g:ℝ)
  margin : 22*(g:ℝ) ≤ δ-1
  inner : ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧ 22*(g:ℝ) ≤ δ-θ ∧
    ∀ (I : Finset ℕ) (J : Finset ℕ) (G : ℕ → bkAppendixGroup) (H : ℕ → bkAppendixGroup)
      (s : Seed) (σ : Equiv.Perm (Fin 4)) (T R : ℝ) (p : ℕ × ℕ) (n : ℕ)
      (S : Finset ℕ) (C : ℕ → InnerCell ℕ),
      (S : Set ℕ).PairwiseDisjoint (fun i => (C i).points A) →
      (∀ i ∈ S, let X := C i
        X.first ∈ I ∧ 0 ≤ X.r ∧ X.r ≤ 2 ∧ 0 ≤ X.u ∧ X.u ≤ 2 ∧
        bisectorCapBoundaryBound ν D α X.left X.r ∧
        bisectorCapBoundaryBound ν D α X.right X.u ∧ T₀ ≤ X.lo ∧ X.lo ≤ X.hi) →
      (∀ i ∈ S, ∀ g ∈ (C i).region A,
        ∃ k ∈ J, g = bkAppendixSpinEmbedding (H k).val ∨ g = -bkAppendixSpinEmbedding (H k).val) →
      (∀ i ∈ S, ∀ g ∈ (C i).region A,
        let m := bkAppendixSpinEmbedding (G (C i).first).val * g
        T/100 < spinQuad s.bend m (σ 0) ∧ |spinCellValue s σ p m - n| < R) →
      c * (∑ i ∈ S, (C i).main ν δ) - B * (∑ i ∈ S, (C i).error θ) ≤
        2*((spinShell I J G H).innerCount s σ T R p n:ℝ)
  decay : ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ bkH3 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) ∧
    ∃ Θ C : ℝ, 1 < Θ ∧ Θ < δ ∧ 0 < C ∧ 22*(g:ℝ) ≤ δ-Θ ∧
      ∀ (q : ℕ) [NeZero q] (P : ProjectedBumps q φ) (L η : ℝ), 0 < η →
        P.size ≤ L*η^(-(5:ℝ)) → ∀ g,
        ‖P.coefficient g‖ ≤ (C*L*L)*η^(-(10:ℝ))*bkMixingDecay Θ g
  boundary : ∃ C θ T : ℝ, 0 < C ∧ 0 < θ ∧ θ < δ ∧ 2 < T ∧ 22*(g:ℝ) ≤ δ-θ ∧
      ∀ Y ξ : ℝ, T ≤ Y → 0 < ξ → ξ ≤ 1/32 →
        spinBoundary Y ξ ≤ C*(ξ*Y^δ + Y^θ)
  weighted : ∃ C B θ Y₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < θ ∧ θ < δ ∧ 2 < Y₀ ∧ 22*(g:ℝ) ≤ δ-θ ∧
    ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup)
      (T Y ξ α K J : ℝ) (p : ℕ × ℕ) (β w : ℝ),
      Y₀ ≤ Y → 0 < ξ → ξ ≤ 1/32 → 1 ≤ K → θ ≤ δ-α → |β| ≤ w →
      spinPhaseCost p w * spinBendWidth s a Y 1 ≤ K →
      ((spinBendBand s σ a T Y ξ).card:ℝ) ≤ J*(ξ*K*Y^δ + Y^(δ-α)) →
      2*spinTestBudget s σ T Y ξ p β a ≤ (2*C + 4*(J+B))*(ξ*K*Y^δ + Y^(δ-α))
  bend : ∃ θ : ℝ, 0 < θ ∧ θ < δ ∧ 22*(g:ℝ) ≤ δ-θ ∧
    ∀ L : ℝ, 1 ≤ L → ∃ J R : ℝ, 0 < J ∧ 2 ≤ R ∧
    ∀ (s : Seed) (σ : Equiv.Perm (Fin 4)) (a : bkAppendixGroup) (T Y ξ α K : ℝ),
      0 < T → 1 ≤ Y → 400*L*R ≤ Y → spinBendScale s a * Y ≤ L*T →
      0 < ξ → 4800*L*ξ ≤ 1 → 0 < α → α ≤ 1 → θ ≤ δ-7*α → 1 ≤ K →
      ((spinBendBand s σ a T Y ξ).card:ℝ) ≤ J*(ξ*K*Y^δ + Y^(δ-α))

end Kontorovich.ApollonianLocalGlobal
