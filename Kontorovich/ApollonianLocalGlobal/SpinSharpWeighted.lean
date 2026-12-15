module
public import Kontorovich.ApollonianLocalGlobal.SpinPhaseCost

/-! BK (5.22). Separate phase variation from jumps of the two sharp tests. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

variable {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (K : SpinKernel μ)

def spinTestBudget (s : Seed) (σ : Equiv.Perm (Fin 4)) (T Y ξ : ℝ)
    (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup) :=
  let H := (spin_height_finite 1 (4*Y)).toFinset
  let D := spinBendWidth s a Y ξ
  (H.card:ℝ)*(spinPhaseCost p β*D) +
    2*(((H.filter (fun u => |spinCutBend s σ a u - T/100| ≤ D)).card:ℝ) + spinBoundary Y ξ)

private theorem spin_test_variation {Y ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32)
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ) (β : ℝ) (a : bkAppendixGroup)
    (u : BKSpinGroup) (hu : bisectorFrobeniusSq u < 4*Y)
    (l : BKSpinGroup) (hl : l ∈ spinSmallBall (ξ/128))
    (r : BKSpinGroup) (hr : r ∈ spinSmallBall (ξ/128)) :
    let D := spinBendWidth s a Y ξ
    |spinCutBend s σ a u - spinCutBend s σ a (l*u*r)| ≤ D ∧
    ‖spinPhase s σ p β a u - spinPhase s σ p β a (l*u*r)‖ ≤ spinPhaseCost p β*D := by
  intro D
  have hd := spin_bend_diff hξ hξ' hl hr s a u hu
  refine ⟨hd _,(spin_exp_diff _ _ β).trans ?_⟩
  have hh := spin_linear_diff (2*(p.1:ℝ)) p.2 (by positivity) (by positivity)
    (spinQuad s.bend (spinEmbed a*u) ∘ σ) (spinQuad s.bend (spinEmbed a*(l*u*r)) ∘ σ)
    (fun i => hd (σ i))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.pi * |β|)).trans_eq
    (by unfold spinPhaseCost D; ring)

private theorem SpinKernel.compare_weighted {Y ξ : ℝ} (L : SpinList Y) (hY : 0 < Y)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32) (hK : K.B = spinSmallBall (ξ/128))
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ) (p : ℕ × ℕ) (β : ℝ) (b : bkAppendixGroup)
    (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup) (hs : spinMinus ∈ S)
    (W : BKSpinGroup → ℂ) (hw : ∀ g, W g = ∫ y, ⟪K.signed S a (y*g),K.ψ y⟫_ℂ ∂μ) :
    let f := spinTest s σ T Y p β b
    ‖(∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then f (spinEmbed (L.lift i)) else 0) -
      ∫ g, f g * ((1/2:ℂ)*W g) ∂μ‖ ≤ spinTestBudget s σ T Y ξ p β b := by
  intro f
  let H := (spin_height_finite 1 (4*Y)).toFinset
  have hh := K.compare_test L hY hξ hξ' hK S a hs f (spinTest_measurable ..)
    (spinTest_le s σ T Y p β b) (spinTest_even s σ T Y p β b) W hw
  refine hh.trans ((sum_le_sum_of_subset_of_nonneg (show spinSignedRange S a Y ⊆ H from
    filter_subset ..) (fun _ _ _ => norm_nonneg _)).trans ?_)
  have hb (l r : ℝ) : (∑ g ∈ H, if g ∈ spinLayer l r then (1:ℝ) else 0) ≤
      ((spinLayer l r).ncard:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hsub : H.filter (· ∈ spinLayer l r) ⊆ (spinLayer_finite l r).toFinset :=
      fun g hg => (Set.Finite.mem_toFinset _).mpr (mem_filter.mp hg).2
    rw [Set.ncard_eq_toFinset_card _ (spinLayer_finite l r)]
    exact Nat.cast_le.mpr (card_le_card hsub)
  refine (sum_le_sum (fun u hu => K.test_error hY hξ hξ' hK
    ((Set.Finite.mem_toFinset (spin_height_finite 1 (4*Y))).mp hu).1 s σ T p β b
    (spin_test_variation hξ hξ' s σ p β b u ((Set.Finite.mem_toFinset (spin_height_finite 1 (4*Y))).mp hu).2))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,add_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add (hb _ _) (hb _ _))) (by norm_num))

theorem SpinKernel.sharp_weighted {Y ξ : ℝ} (L : SpinList Y) (hY : 0 < Y)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/32) (hK : K.B = spinSmallBall (ξ/128))
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (T : ℝ) (p : ℕ × ℕ) (β : ℝ) (b : bkAppendixGroup)
    (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup)
    (hk : (spinProject q).ker ≤ S) (hs : spinMinus ∈ S) :
    let f := spinTest s σ T Y p β b
    let z i := f (spinEmbed (L.lift i))
    let F g := f g * ((1/2:ℂ)*(K.level q S a).coefficient g)
    let F₁ g := f g * ((1/2:ℂ)*K.base.coefficient g)
    ‖(∑ i ∈ L.indices, if a⁻¹*L.lift i ∈ S then z i else 0) - ∫ g, F g ∂μ‖ +
      ‖(∑ i ∈ L.indices, z i) - ∫ g, F₁ g ∂μ‖ ≤ 2*spinTestBudget s σ T Y ξ p β b := by
  have h := K.compare_weighted L hY hξ hξ' hK s σ T p β b S a hs _ (K.level_eq hk a)
  have h' := K.compare_weighted L hY hξ hξ' hK s σ T p β b ⊤ 1 (Subgroup.mem_top _) _ K.base_eq
  simp only [Subgroup.mem_top, ite_true] at h'
  rw [two_mul]
  exact add_le_add h h'

end Kontorovich.ApollonianLocalGlobal
