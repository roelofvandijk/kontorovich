module

public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Common invariant domain of the infinitesimal rotations and boosts. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

public theorem bk_smooth_subspace :
    ∃ S : Submodule ℂ V, ∀ v, v ∈ S ↔ bkSmoothVector ρ v := by
  refine ⟨{carrier := {v | bkSmoothVector ρ v}
           zero_mem' := ?_
           add_mem' := ?_
           smul_mem' := ?_},fun _ => Iff.rfl⟩
  · intro v w hv hw g
    obtain ⟨U,F,hU,hg,hF,h⟩ := hv g
    obtain ⟨W,G,hW,hg',hG,k⟩ := hw g
    refine ⟨U ∩ W,F+G,hU.inter hW,⟨hg,hg'⟩,
      (hF.mono Set.inter_subset_left).add (hG.mono Set.inter_subset_right),?_⟩
    intro x hx
    rw [Pi.add_apply,h _ hx.1,k _ hx.2,map_add]
  · intro g
    exact ⟨Set.univ,fun _ => 0,isOpen_univ,Set.mem_univ _,contDiffOn_const,fun h _ => (map_zero _).symm⟩
  · intro z v hv g
    obtain ⟨U,F,hU,hg,hF,h⟩ := hv g
    refine ⟨U,z • F,hU,hg,contDiffOn_const.smul hF,?_⟩
    intro x hx
    rw [Pi.smul_apply,h _ hx,map_smul]

@[expose] public def bkSmoothDomain (ρ : BKUnitaryAction V) : Submodule ℂ V := (bk_smooth_subspace ρ).choose

public theorem bkSmoothDomain_iff (v : V) :
    v ∈ bkSmoothDomain ρ ↔ bkSmoothVector ρ v := by
  exact (bk_smooth_subspace ρ).choose_spec v

public theorem bk_curve_linear (γ : ℝ → BKSpinGroup) (D : V → V)
    (hd : ∀ v, bkSmoothVector ρ v → HasDerivAt (fun t => ρ.operator (γ t) v) (D v) 0)
    (hs : ∀ v, bkSmoothVector ρ v → bkSmoothVector ρ (D v)) :
    ∃ L : bkSmoothDomain ρ →ₗ[ℂ] bkSmoothDomain ρ, ∀ v, (L v).val = D v.val := by
  have sm (v : bkSmoothDomain ρ) := (bkSmoothDomain_iff ρ _).mp v.property
  refine ⟨{toFun := fun v => ⟨D v.val,(bkSmoothDomain_iff ρ _).mpr (hs _ (sm v))⟩
           map_add' := ?_
           map_smul' := ?_},fun _ => rfl⟩
  · intro v w
    apply Subtype.ext
    have h := hd _ (sm (v+w))
    simp only [Submodule.coe_add,map_add] at h
    exact h.unique ((hd _ (sm v)).add (hd _ (sm w)))
  · intro z v
    apply Subtype.ext
    have h := hd _ (sm (z • v))
    simp only [Submodule.coe_smul_of_tower,map_smul] at h
    exact h.unique ((hd _ (sm v)).const_smul z)

end Kontorovich.ApollonianLocalGlobal
