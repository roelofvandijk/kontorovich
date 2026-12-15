module
public import Kontorovich.ApollonianLocalGlobal.GroundStateTransfer
public import Kontorovich.ApollonianLocalGlobal.SphericalExclusion

/-! Varjú's Theorem A.1 for the specific generator set (A.2).
The arithmetic parametrizations and alternating factorization remain
explicit hypotheses. The number of generators is bounded before reduction,
so collisions among generators introduce no dependence on the level. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
universe u
open Finset
open scoped InnerProductSpace ContDiff
open scoped Classical

private theorem bkGeneratorsAt_size (q : ℕ) :
    (bkAppendixGeneratorsAt q).Nonempty ∧ (bkAppendixGeneratorsAt q).card ≤ 12 := by
  constructor
  · have hn : bkAppendixGenerators.Nonempty := univ_nonempty.image _
    obtain ⟨g,hg⟩ := hn
    have hm : g ∈ bkAppendixGroup := Subgroup.subset_closure hg
    exact (show (bkAppendixGenerators.subtype (· ∈ bkAppendixGroup)).Nonempty from
      ⟨⟨g,hm⟩,mem_subtype.mpr hg⟩).image _
  · unfold bkAppendixGeneratorsAt
    refine card_image_le.trans ?_
    rw [card_subtype]
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))

theorem appendix_gap_of_models (H : Fin 2 → Subgroup ArithmeticSL)
    (S : ∀ i, Finset (H i)) (hH : ∀ i, (sl2CongruenceReduction 4).ker ≤ H i)
    (hne : ∀ i, (S i).Nonempty) (hsymm : ∀ i, ∀ s ∈ S i, s⁻¹ ∈ S i)
    (hgen : ∀ i, Subgroup.closure (S i : Set (H i)) = ⊤)
    (k : ℕ) (hk : 0 < k)
    (models : ∀ q : ℕ, ∀ [NeZero q],
      ∃ (J : Fin 2 → Subgroup (BKAppendixQuotient q))
        (l : Fin 2 → ℕ) (_ : ∀ i, NeZero (l i))
        (φ : ∀ i, (H i).map (sl2CongruenceReduction (l i)) →* J i),
        (∀ i, Function.Surjective (φ i)) ∧
        (∀ i, (sl2CongruenceGenerators (H i) (S i) (l i)).image (φ i) ⊆
          subgroupGenerators (bkAppendixGeneratorsAt q) (J i)) ∧
        ∀ g : BKAppendixQuotient q, ∃ a : Fin (2*k) → BKAppendixQuotient q,
          (∀ i, a i ∈ alternatingSubgroups k (J 0) (J 1) i) ∧ (List.ofFn a).prod = g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (bkAppendixGeneratorsAt q) ε := by
  obtain ⟨ε,hε,h⟩ := varju_uniform_gap H S hH hne hsymm hgen (2*k) 12
    (by omega) (by decide)
  refine ⟨ε,hε,?_⟩
  intro q _
  obtain ⟨J,l,hl,φ,hs,hsub,hprod⟩ := models q
  obtain ⟨h₁,h₂⟩ := bkGeneratorsAt_size q
  refine @h (BKAppendixQuotient q) _ _ (bkAppendixGeneratorsAt q) J l hl φ hs ?_ h₁ h₂
    (fun i => if i.val % 2 = 0 then 0 else 1) ?_
  · intro i
    specialize hsub i
    simp only [Finset.subset_iff,Finset.mem_image] at hsub ⊢
    exact hsub
  intro g
  obtain ⟨a,ha,he⟩ := hprod g
  refine ⟨a,?_,he⟩
  intro i
  by_cases hi : i.val % 2 = 0 <;> simpa [hi,alternatingSubgroups] using ha i

/-- From the two arithmetic models and bounded factorization to one common
mixing exponent for all levels of the Appendix A group. A concrete quotient
representation must satisfy the realization conditions of SphericalExclusion. -/
theorem appendix_uniform_decay (H : Fin 2 → Subgroup ArithmeticSL)
    (S : ∀ i, Finset (H i)) (hH : ∀ i, (sl2CongruenceReduction 4).ker ≤ H i)
    (hne : ∀ i, (S i).Nonempty) (hsymm : ∀ i, ∀ s ∈ S i, s⁻¹ ∈ S i)
    (hgen : ∀ i, Subgroup.closure (S i : Set (H i)) = ⊤)
    (k : ℕ) (hk : 0 < k)
    (models : ∀ q : ℕ, ∀ [NeZero q],
      ∃ (J : Fin 2 → Subgroup (BKAppendixQuotient q))
        (l : Fin 2 → ℕ) (_ : ∀ i, NeZero (l i))
        (φ : ∀ i, (H i).map (sl2CongruenceReduction (l i)) →* J i),
        (∀ i, Function.Surjective (φ i)) ∧
        (∀ i, (sl2CongruenceGenerators (H i) (S i) (l i)).image (φ i) ⊆
          subgroupGenerators (bkAppendixGeneratorsAt q) (J i)) ∧
        ∀ g : BKAppendixQuotient q, ∃ a : Fin (2*k) → BKAppendixQuotient q,
          (∀ i, a i ∈ alternatingSubgroups k (J 0) (J 1) i) ∧ (List.ofFn a).prod = g)
    (A : BisectorCartan) (hΓ : bisectorFiniteSideDomain (bkAppendixH3Subgroup 1))
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup 1 ∧
      bisectorFrobeniusSq g < T}.Finite)
    (δ : ℝ) (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ ∞ φ bkH3 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D₁ φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) ∧
    ∃ Θ : ℝ, 1 < Θ ∧ Θ < δ ∧ ∃ C > 0,
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V), BKQuotientGroundComplement q D φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖⟪ρ.operator g v, w⟫_ℂ‖ ≤
            C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  have gap := appendix_gap_of_models H S hH hne hsymm hgen k hk models
  obtain ⟨φ,hφ,hi,hp,hn,he,η,hη,hg⟩ :=
    geometric_gap_of_appendix gap A hΓ hfinite δ hδ hδ₁ hδ₂ D₁ hD₁
  refine ⟨φ,hφ,hi,hp,hn,he,?_⟩
  apply bk_uniform_mixing_of_spherical_exclusion δ hδ₂ φ
  exact bk_uniform_spherical_exclusion_of_scalar_gap δ η hδ₁ hδ₂ hη φ hφ hg

end Kontorovich.ApollonianLocalGlobal
