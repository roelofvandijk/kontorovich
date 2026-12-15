module
public import Kontorovich.ApollonianLocalGlobal.SpinPackets
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! BK (5.10). Project the vectors to the invariant complement
before applying the decay estimate. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace ContDiff

local instance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : BKUnitaryAction V) (W : Submodule ℂ V) [CompleteSpace W]
  (hs : ∀ g v, v ∈ W → ρ.operator g v ∈ W)

include hs in
private theorem spin_project_commute (g : BKSpinGroup) (v : V) :
    W.starProjection (ρ.operator g v) = ρ.operator g (W.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hs g _ (W.starProjection_apply_mem _)
  intro w hw
  have he := (ρ.operator g).inner_map_map (v - W.starProjection v) (ρ.operator g⁻¹ w)
  rw [← ρ.map_mul,mul_inv_cancel,ρ.map_one,map_sub] at he
  exact he.trans (Submodule.starProjection_inner_eq_zero _ _ (hs _ _ hw))

include hs in
theorem spin_project_smooth (v : V) (hv : bkSmoothVector ρ v) :
    bkSmoothVector ρ (W.starProjection v) := by
  intro g
  obtain ⟨U,F,hU,hg,hF,he⟩ := hv g
  let P := W.starProjection.restrictScalars ℝ
  refine ⟨U,P ∘ F,hU,hg,P.contDiff.comp_contDiffOn hF,?_⟩
  intro k hk
  change W.starProjection (F (bkSpinEntries k)) = _
  rw [he k hk,spin_project_commute ρ W hs]

include hs in
private theorem spin_project_deriv (i : Fin 3) (v : V)
    (hd : DifferentiableAt ℝ (fun t => ρ.operator (bkKCurve i t) v) 0) :
    bkKDerivative ρ i (W.starProjection v) = W.starProjection (bkKDerivative ρ i v) := by
  let P := W.starProjection.restrictScalars ℝ
  have he : P ∘ (fun t => ρ.operator (bkKCurve i t) v) =
      fun t => ρ.operator (bkKCurve i t) (W.starProjection v) :=
    funext fun _ => spin_project_commute ρ W hs _ _
  have hh := (P.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
  rw [he] at hh
  exact hh

include hs in
theorem spin_project_sobolev (v : V)
    (hd : ∀ i, DifferentiableAt ℝ (fun t => ρ.operator (bkKCurve i t) v) 0)
    (he : ∀ i j, DifferentiableAt ℝ
      (fun t => ρ.operator (bkKCurve i t) (bkKDerivative ρ j v)) 0) :
    bkSobolevTwo ρ (W.starProjection v) ≤ bkSobolevTwo ρ v := by
  refine add_le_add (add_le_add (W.norm_starProjection_apply_le _) ?_) ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [spin_project_deriv ρ W hs i v (hd i)]
    exact W.norm_starProjection_apply_le _
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [spin_project_deriv ρ W hs j v (hd j),spin_project_deriv ρ W hs _ _ (he i j)]
  exact W.norm_starProjection_apply_le _

include hs in
theorem spin_project_split (x y : V) (g : BKSpinGroup) :
    ⟪ρ.operator g x,y⟫_ℂ =
      ⟪ρ.operator g (x - W.starProjection x),y - W.starProjection y⟫_ℂ +
      ⟪ρ.operator g (W.starProjection x),W.starProjection y⟫_ℂ := by
  have ha := Submodule.starProjection_inner_eq_zero (ρ.operator g x) _ (W.starProjection_apply_mem y)
  have hb := W.sub_starProjection_mem_orthogonal y _ (hs g _ (W.starProjection_apply_mem x))
  rw [spin_project_commute ρ W hs,inner_sub_left] at ha
  rw [inner_sub_right] at hb
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right]
  linear_combination ha + hb

theorem spin_translate_orthogonal [CompleteSpace V] (A : Set V) :
    ∃ (U : Submodule ℂ V) (_ : CompleteSpace U),
      (∀ g v, v ∈ U → ρ.operator g v ∈ U) ∧
      ∀ v, v ∈ U ↔ ∀ x ∈ A, ∀ g, ⟪ρ.operator g x,v⟫_ℂ = 0 := by
  let U : Submodule ℂ V := (⨆ p : A × BKSpinGroup, ℂ ∙ ρ.operator p.2 p.1.val)ᗮ
  have hm (v : V) : v ∈ U ↔ ∀ x ∈ A, ∀ g, ⟪ρ.operator g x,v⟫_ℂ = 0 := by
    simp only [U,← Submodule.iInf_orthogonal,Submodule.mem_iInf,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact ⟨fun h x hx g => h (⟨x,hx⟩,g),fun h p => h p.1 p.1.property p.2⟩
  refine ⟨U,inferInstance,?_,hm⟩
  intro g v hv
  apply (hm _).mpr
  intro x hx k
  have he := (ρ.operator g).inner_map_map (ρ.operator (g⁻¹*k) x) v
  rw [← ρ.map_mul,mul_inv_cancel_left] at he
  exact he.trans ((hm v).mp hv x hx _)

end Kontorovich.ApollonianLocalGlobal
