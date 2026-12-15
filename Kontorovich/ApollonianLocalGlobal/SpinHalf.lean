module
public import Kontorovich.ApollonianLocalGlobal.SpinTestIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! BK (3.3), (5.10). The signed spin group counts both lifts of
each projective element. Halve one vector to count an orbit once. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace ContDiff
local instance {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V
attribute [local instance] ProjectedBumps.normed ProjectedBumps.ip ProjectedBumps.complete

private theorem spin_half_deriv {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (x : V) (i : Fin 3) :
    bkKDerivative ρ i ((1/2:ℂ) • x) = (1/2:ℂ) • bkKDerivative ρ i x := by
  simp only [bkKDerivative,map_smul,deriv_fun_const_smul_field]

private theorem spin_half_sobolev {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (x : V) :
    bkSobolevTwo ρ ((1/2:ℂ) • x) ≤ bkSobolevTwo ρ x := by
  have he (v : V) : ‖(1/2:ℂ) • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  simp only [bkSobolevTwo,spin_half_deriv]
  exact add_le_add (add_le_add (he _) (Finset.sum_le_sum (fun _ _ => he _)))
    (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => he _)))

private theorem ProjectedBumps.halve {q : ℕ} {φ : BKH3Coordinates → ℝ} (P : ProjectedBumps q φ) :
    ∃ B : ProjectedBumps q φ, B.size ≤ P.size ∧ ∀ g, B.coefficient g = (1/2:ℂ)*P.coefficient g := by
  have hs : bkSmoothVector P.action ((1/2:ℂ) • P.right) := by
    intro g
    obtain ⟨U,F,ho,hg,hf,he⟩ := P.smooth_right g
    refine ⟨U,fun z => (1/2:ℂ) • F z,ho,hg,contDiffOn_const.smul hf,?_⟩
    intro k hk
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [he k hk,map_smul])
  let B : ProjectedBumps q φ := { P with right := (1/2:ℂ) • P.right, smooth_right := hs }
  refine ⟨B,max_le_max le_rfl (spin_half_sobolev P.action P.right),?_⟩
  intro g
  exact inner_smul_right _ _ _

theorem SpinKernel.half_coefficients {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    (K : SpinKernel μ) (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (hk : (spinProject q).ker ≤ S)
    (φ : BKH3Coordinates → ℝ) (hφ : ContinuousOn φ bkH3)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z) (hn : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1) :
    ∃ (P : ProjectedBumps (4*q) φ) (Q : ProjectedBumps 1 φ) (ground : BKSpinGroup → ℂ),
      P.size ≤ K.base.size ∧ Q.size ≤ K.base.size ∧ Continuous ground ∧
      (∀ g, (S.index:ℝ)⁻¹ • ground g + P.coefficient g = (1/2:ℂ)*(K.level q S a).coefficient g) ∧
      ∀ g, ground g + Q.coefficient g = (1/2:ℂ)*K.base.coefficient g := by
  obtain ⟨X,Y,_,_,_,_,_,hsize⟩ := K.data q S a
  have hground := SpinSmoothPair.period_ratio S hk (K.level q S a) K.base φ hφ hi hp hn ⟨X⟩ ⟨Y⟩
  obtain ⟨A,hA,hc⟩ := (K.level q S a).project φ hφ hi hp hn
  obtain ⟨B,hB,hd⟩ := K.base.project φ hφ hi hp hn
  obtain ⟨P,hP,he⟩ := A.halve
  obtain ⟨Q,hQ,hf⟩ := B.halve
  refine ⟨P,Q,fun g => (1/2:ℂ)*K.base.ground φ g,hP.trans (hA.trans_eq hsize),
    hQ.trans hB,continuous_const.mul (K.base.ground_continuous φ),?_,?_⟩
  · intro g
    rw [he,hc,hground,Complex.real_smul,Complex.real_smul]
    ring
  intro g
  rw [hf,hd,mul_add]

end Kontorovich.ApollonianLocalGlobal
