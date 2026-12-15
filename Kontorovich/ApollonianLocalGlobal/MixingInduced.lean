module

public import Kontorovich.ApollonianLocalGlobal.MixingIrreducibleAlgebra
public import Kontorovich.ApollonianLocalGlobal.MixingMinimalDecay
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import Kontorovich.ApollonianLocalGlobal.MixingAlmostL2Algebra
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped InnerProductSpace CStarAlgebra
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (ρ : BKUnitaryAction V) (π : bkActionAlgebra ρ →⋆ₐ[ℂ] (H →L[ℂ] H))

set_option backward.isDefEq.respectTransparency false in
theorem bk_induced_integral (hd : Dense (bkActionAlgebra_regularSpan ρ π : Set H))
    (σ : BKUnitaryAction H) (hs : σ.operator = bkActionAlgebra_unitary ρ π) (f : BKTestFun) :
    bkIntRep σ f = π (bkActionAlgebra_test ρ f) := by
  have : BorelSpace BKSpinGroup := ⟨rfl⟩
  apply ContinuousLinearMap.ext
  intro x
  refine closure_minimal (s := (bkActionAlgebra_regularSpan ρ π : Set H)) (t := {y | bkIntRep σ f y = π (bkActionAlgebra_test ρ f) y}) ?_
    (isClosed_eq (bkIntRep σ f).continuous (π (bkActionAlgebra_test ρ f)).continuous) (hd x)
  intro z hz
  change bkIntRep σ f z = π (bkActionAlgebra_test ρ f) z
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add,map_add,hx,hy]) (fun c y _ hy => by rw [map_smul,map_smul,hy]) hz
  rintro _ ⟨b,hb,y,rfl⟩
  have hi : Integrable (fun g => f g • (bkActionAlgebra_group ρ g * b)) bkCHHHaar := (f.continuous'.smul hb).integrable_of_hasCompactSupport (μ := bkCHHHaar) f.compact'.smul_right
  conv_rhs => rw [← mul_apply_eq_comp]
  rw [← map_mul,bkActionAlgebra_test_mul_eq_integral ρ f b hb,bkActionAlgebra_integral_apply ρ π hi]
  change (∫ g, f g • σ.operator g (π b y) ∂bkCHHHaar) = _
  rw [hs]
  simp only [map_smul,map_mul,smul_apply,mul_apply_eq_comp]
  rfl 
  


set_option backward.isDefEq.respectTransparency false in
theorem bk_induced_fixed (hd : Dense (bkActionAlgebra_regularSpan ρ π : Set H))
    (σ : BKUnitaryAction H) (hs : σ.operator = bkActionAlgebra_unitary ρ π)
    (hk : bkKFixedSubspace ρ = ⊥) : bkKFixedSubspace σ = ⊥ := by
  have : BorelSpace BKSpinGroup := ⟨rfl⟩
  have : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
  have : CompactSpace bkRayleighCompactSubgroup := isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup
  have hz : bkKTypeProj σ 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    refine closure_minimal (s := (bkActionAlgebra_regularSpan ρ π : Set H))
      (t := {y | bkKTypeProj σ 0 y = 0}) ?_ (isClosed_eq (bkKTypeProj σ 0).continuous continuous_const) (hd x)
    intro z hz
    change bkKTypeProj σ 0 z = 0
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add,hx,hy,zero_add])
      (fun c y _ hy => by rw [map_smul,hy,smul_zero]) hz
    rintro _ ⟨b,hb,y,rfl⟩
    let F (k : bkRayleighCompactSubgroup) := bkActionAlgebra_group ρ k.val * b
    have hi : Integrable F bkCHHKHaar := (hb.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have h0 : (∫ k, F k ∂bkCHHKHaar) = 0 := by
      apply Subtype.ext
      ext u
      change (bkActionAlgebra ρ).subtype (∫ k, F k ∂bkCHHKHaar) u = 0
      rw [bkActionAlgebra_integral_apply ρ (bkActionAlgebra ρ).subtype hi]
      have h := bkKAverage_mem_fixed ρ ((b : V →L[ℂ] V) u)
      rw [hk,Submodule.mem_bot] at h
      exact h
    rw [bkKTypeProj_zero_eq_average,hs]
    have he := bkActionAlgebra_integral_apply ρ π hi y
    rw [h0,map_zero,zero_apply] at he
    simp only [F,map_mul,mul_apply_eq_comp] at he
    exact he.symm
  apply eq_bot_iff.mpr
  intro x hx
  have he := bkKTypeProj_zero_eq_average σ x
  simp only [hz,zero_apply,show ∀ k : bkRayleighCompactSubgroup, σ.operator k.val x = x from hx] at he
  simpa [Submodule.mem_bot] using he.symm

set_option backward.isDefEq.respectTransparency false in
theorem bk_induced_irred (σ : BKUnitaryAction H) (hs : σ.operator = bkActionAlgebra_unitary ρ π)
    (he : ∀ f, bkIntRep σ f = π (bkActionAlgebra_test ρ f))
    (hi : ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (∀ a x, x ∈ W → π a x ∈ W) → W = ⊥ ∨ W = ⊤)
    [Nontrivial H] : BKTopologicallyIrreducible σ := by
  refine ⟨inferInstance,fun W hW hw => hi W hW ?_⟩
  have hf (f : BKTestFun) (x : H) (hx : x ∈ W) : π (bkActionAlgebra_test ρ f) x ∈ W := by
    rw [← he]
    let : CompleteSpace W := hW.completeSpace_coe
    rw [← W.orthogonal_orthogonal]
    intro y hy
    change ⟪y,∫ g, f g • σ.operator g x ∂bkCHHHaar⟫_ℂ = 0
    rw [← integral_inner (bkIntRep_integrable σ f x) y]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun g => ?_)
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [← inner_conj_symm])
    simp [show ⟪f g • σ.operator g x,y⟫_ℂ = 0 from hy _ (W.smul_mem _ (hw g x hx))]
  refine bkActionAlgebra_preserves ρ π W hW ?_ hf ?_
  · intro g x hx
    have hh := hw g x hx
    rw [hs] at hh
    exact hh
  · intro f x hx
    have ht : star (bkActionAlgebra_test ρ f) = bkActionAlgebra_test ρ f.almostL2Star := by
      apply Subtype.ext
      exact (bkIntRep_almostL2Star ρ f).symm
    rw [ht]
    exact hf _ _ hx


/- BK (4.7). A violation of reduced norm domination passes to a pure state.
Its nonzero integrated operator ensures strong continuity on the GNS space. -/
public theorem bk_nonspherical_norm (hk : bkKFixedSubspace ρ = ⊥) (f : BKTestFun) :
    ‖bkIntRep ρ f‖ ≤ ‖bkIntRep bkLeftReg f‖ := by
  by_contra! h
  let := CStarAlgebra.spectralOrder (bkActionAlgebra ρ)
  let := CStarAlgebra.spectralOrderedRing (bkActionAlgebra ρ)
  obtain ⟨φ,hφ,ha⟩ := bk_pureGNS_preserves_norm_below (bkActionAlgebra ρ).subtype
    (bkActionAlgebra_test ρ f) (norm_nonneg (bkIntRep bkLeftReg f)) h
  let ψ := bkStatePositive φ hφ.1
  let π := ψ.gnsStarAlgHom
  obtain ⟨hu,_,hi⟩ := bkGNS_of_extremeState φ hφ
  have hn : π (bkActionAlgebra_test ρ f) ≠ 0 := by
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  have hd := bkActionAlgebra_regularSpan_dense ρ π hi f hn
  let σ := bkActionAlgebra_liftAction ρ π hd
  have he := bk_induced_integral ρ π hd σ rfl
  have hk' := bk_induced_fixed ρ π hd σ rfl hk
  let : Nontrivial ψ.GNS := ⟨bkGNSVector ψ,0, norm_ne_zero_iff.mp (by rw [show ‖bkGNSVector ψ‖ = 1 from hu]; exact one_ne_zero)⟩
  have hirr := bk_induced_irred ρ π σ rfl he hi
  change ‖bkIntRep bkLeftReg f‖ < ‖π (bkActionAlgebra_test ρ f)‖ at ha
  rw [← he f] at ha
  exact ha.not_ge (bk_irreducible_nonspherical_norm σ hirr hk' f)

end Kontorovich.ApollonianLocalGlobal
