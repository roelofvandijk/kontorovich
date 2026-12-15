module

public import Kontorovich.ApollonianLocalGlobal.MixingDefinitions
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-! The invariant orthogonal complement of the orbit of a vector. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped InnerProductSpace

theorem spin_complement {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (ground : V) :
    ∃ (W : Submodule ℂ V) (_ : CompleteSpace W) (τ : BKUnitaryAction W),
      (∀ g v, W.subtypeₗᵢ (τ.operator g v) = ρ.operator g (W.subtypeₗᵢ v)) ∧
      Set.range W.subtypeₗᵢ = {v | ∀ g, ⟪ρ.operator g ground, v⟫_ℂ = 0} := by
  let W : Submodule ℂ V := (⨆ g : BKSpinGroup, ℂ ∙ ρ.operator g ground)ᗮ
  have hmem (v : V) : v ∈ W ↔ ∀ g, ⟪ρ.operator g ground, v⟫_ℂ = 0 := by
    dsimp only [W]
    rw [← Submodule.iInf_orthogonal]
    simp only [Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hstable (g : BKSpinGroup) (v : V) (hv : v ∈ W) : ρ.operator g v ∈ W := by
    apply (hmem _).2
    intro k
    have hh := (ρ.operator g).inner_map_map (ρ.operator (g⁻¹*k) ground) v
    rw [← ρ.map_mul, mul_inv_cancel_left] at hh
    exact hh.trans ((hmem v).1 hv (g⁻¹*k))
  let R (g : BKSpinGroup) : W →ₗᵢ[ℂ] W :=
    { toFun := fun v => ⟨ρ.operator g v, hstable g v v.property⟩
      map_add' := fun x y => Subtype.ext ((ρ.operator g).map_add _ _)
      map_smul' := fun c x => Subtype.ext ((ρ.operator g).map_smul c _)
      norm_map' := fun x => (ρ.operator g).norm_map _ }
  have hsurj (g : BKSpinGroup) : Function.Surjective (R g) := by
    intro v
    refine ⟨R g⁻¹ v, Subtype.ext ?_⟩
    change ρ.operator g (ρ.operator g⁻¹ (v:V)) = (v:V)
    rw [← ρ.map_mul, mul_inv_cancel, ρ.map_one]
  let op (g : BKSpinGroup) := LinearIsometryEquiv.ofSurjective (R g) (hsurj g)
  have he (g : BKSpinGroup) : ⇑(op g) = R g :=
    LinearIsometryEquiv.coe_ofSurjective _ _
  let τ : BKUnitaryAction W :=
    { operator := op
      map_one := by
        intro v
        rw [show op 1 v = R 1 v from congrFun (he 1) v]
        exact Subtype.ext (ρ.map_one _)
      map_mul := by
        intro g k v
        simp_rw [he]
        exact Subtype.ext (ρ.map_mul g k _)
      strong_continuous := by
        intro v
        simp_rw [he]
        exact (ρ.strong_continuous (v:V)).subtype_mk (fun g => hstable g v v.property) }
  refine ⟨W, inferInstance, τ, ?_, ?_⟩
  · intro g v
    change ((op g v : W) : V) = ρ.operator g (v:V)
    rw [show op g v = R g v from congrFun (he g) v]
    rfl
  · ext v
    exact ⟨fun ⟨w, hw⟩ => (hmem v).mp (hw ▸ w.property),
      fun hv => ⟨⟨v, (hmem v).mpr hv⟩, rfl⟩⟩

end Kontorovich.ApollonianLocalGlobal
