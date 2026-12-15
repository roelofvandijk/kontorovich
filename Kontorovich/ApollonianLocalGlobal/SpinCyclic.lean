module
public import Kontorovich.ApollonianLocalGlobal.SpinPullback

/-! BK (4.5), (5.10). A matrix coefficient on the cyclic component
is determined by testing the two vectors against all ground translates. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem spin_cyclic_pullback (L : E →L[ℂ] F) (v : BKSpinGroup → E)
    (U : Submodule ℂ E) (W : Submodule ℂ F) [CompleteSpace U] [CompleteSpace W]
    (hu : ∀ a, a ∈ U ↔ ∀ g, ⟪v g,a⟫_ℂ = 0)
    (hw : ∀ b, b ∈ W ↔ ∀ g, ⟪L (v g),b⟫_ℂ = 0)
    (d r : ℝ) (hl : ∀ a b, ⟪L a,L b⟫_ℂ = d • ⟪a,b⟫_ℂ)
    (x : E) (y : F) (hy : ∀ g, ⟪L (v g),y⟫_ℂ = (r*d) • ⟪v g,x⟫_ℂ) :
    y - W.starProjection y = (r:ℂ) • L (x - U.starProjection x) := by
  let z := (r:ℂ) • L (x - U.starProjection x)
  have hz : z ∈ Wᗮ := by
    apply Wᗮ.smul_mem
    intro w h
    rw [← ContinuousLinearMap.adjoint_inner_left]
    apply U.sub_starProjection_mem_orthogonal x
    apply (hu _).mpr
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (hw w).mp h g
  have he : y - z ∈ W := by
    apply (hw _).mpr
    intro g
    unfold z
    rw [inner_sub_right]; erw [inner_smul_real_right,hl,inner_sub_right,
      (hu _).mp (U.starProjection_apply_mem x) g,sub_zero,hy,mul_smul,sub_self]
  have hp : W.starProjection y = y - z :=
    Submodule.eq_starProjection_of_mem_orthogonal' he hz (sub_add_cancel _ _).symm
  rw [hp,sub_sub_cancel]


private theorem spin_cover_ground_ratio (ρ : BKUnitaryAction E) (τ : BKUnitaryAction F)
    (L : E →L[ℂ] F) (v : BKSpinGroup → E)
    (U : Submodule ℂ E) (W : Submodule ℂ F) [CompleteSpace U] [CompleteSpace W]
    (hu : ∀ a, a ∈ U ↔ ∀ g, ⟪v g,a⟫_ℂ = 0)
    (hw : ∀ b, b ∈ W ↔ ∀ g, ⟪L (v g),b⟫_ℂ = 0)
    (d r : ℝ) (hl : ∀ a b, ⟪L a,L b⟫_ℂ = d • ⟪a,b⟫_ℂ)
    (ht : ∀ g a, L (ρ.operator g a) = τ.operator g (L a))
    (x x' : E) (y y' : F)
    (hy : ∀ g, ⟪L (v g),y⟫_ℂ = (r*d) • ⟪v g,x⟫_ℂ)
    (hy' : ∀ g, ⟪L (v g),y'⟫_ℂ = (r*d) • ⟪v g,x'⟫_ℂ) (g : BKSpinGroup) :
    ⟪τ.operator g (y - W.starProjection y),y' - W.starProjection y'⟫_ℂ =
      (r*r*d) • ⟪ρ.operator g (x - U.starProjection x),x' - U.starProjection x'⟫_ℂ := by
  rw [spin_cyclic_pullback L v U W hu hw d r hl x y hy,
    spin_cyclic_pullback L v U W hu hw d r hl x' y' hy',map_smul,← ht]; erw [inner_smul_real_left,inner_smul_real_right,hl,mul_smul,mul_smul]

theorem SpinSmoothPair.ground_ratio {q : ℕ} [NeZero q] {μ : Measure BKSpinGroup} [μ.IsHaarMeasure]
    (P : SpinSmoothPair q μ) (Q : SpinSmoothPair 1 μ) (φ : BKH3Coordinates → ℝ)
    (v : SpinLp 1 μ) (hv : v ∈ spinGroundLifts 1 μ φ)
    (r : ℝ)
    (hx : ∀ g, let u := (spinRegular 1 μ).operator g v
      ⟪(spin_cover_operator q μ).choose u,P.x.v⟫_ℂ =
        (r*Fintype.card (BKAppendixQuotient q)) • ⟪u,Q.x.v⟫_ℂ)
    (hy : ∀ g, let u := (spinRegular 1 μ).operator g v
      ⟪(spin_cover_operator q μ).choose u,P.y.v⟫_ℂ =
        (r*Fintype.card (BKAppendixQuotient q)) • ⟪u,Q.y.v⟫_ℂ)
    (g : BKSpinGroup) :
    P.ground φ g = (r*r*Fintype.card (BKAppendixQuotient q)) • Q.ground φ g := by
  let L := (spin_cover_operator q μ).choose
  let ρ := spinRegular 1 μ
  let τ := spinRegular q μ
  let B := spin_translate_orthogonal ρ (spinGroundLifts 1 μ φ)
  let A := spin_translate_orthogonal τ (spinGroundLifts q μ φ)
  let U := B.choose
  let W := A.choose
  let _ : CompleteSpace U := B.choose_spec.choose
  let _ : CompleteSpace W := A.choose_spec.choose
  let f (g : BKSpinGroup) := ρ.operator g v
  have hu (a : SpinLp 1 μ) : a ∈ U ↔ ∀ g, ⟪f g,a⟫_ℂ = 0 := by
    rw [B.choose_spec.choose_spec.2]
    refine ⟨fun h => h v hv,?_⟩
    intro h w hw
    have he : w = v := spin_rep_ext 1 μ (Filter.EventuallyEq.trans hw
      (Filter.EventuallyEq.symm hv))
    rw [he]
    exact h
  have hw (b : SpinLp q μ) : b ∈ W ↔ ∀ g, ⟪L (f g),b⟫_ℂ = 0 := by
    rw [A.choose_spec.choose_spec.2,spin_cover_ground q μ φ v hv]
    simp only [Set.mem_singleton_iff,forall_eq,L,f,ρ,τ,spin_cover_action]
  have hl (a b : SpinLp 1 μ) : ⟪L a,L b⟫_ℂ =
      (Fintype.card (BKAppendixQuotient q) : ℝ) • ⟪a,b⟫_ℂ := by
    unfold L
    rw [(spin_cover_operator q μ).choose_spec,(spin_cover_operator q μ).choose_spec]
    exact spin_cover_inner q μ a b
  exact spin_cover_ground_ratio ρ τ L f U W hu hw _ r hl (spin_cover_action q μ)
    Q.x.v Q.y.v P.x.v P.y.v hx hy g

end Kontorovich.ApollonianLocalGlobal
