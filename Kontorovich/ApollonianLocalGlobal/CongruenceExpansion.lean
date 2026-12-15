module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapMain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic expansion to Varjú's Appendix A. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Classical

noncomputable section

/-- Push a Dirichlet gap to a quotient, allowing extra generators and
collisions in the image of the original set. -/
private theorem hasDirichletGap_of_surjective_generator_image {G K : Type*}
    [Group G] [Fintype G] [Group K] [Fintype K]
    (S : Finset G) (hS : S.Nonempty) (φ : G →* K) (hφ : Function.Surjective φ)
    (T : Finset K) (hST : S.image φ ⊆ T) (δ : ℝ) (hgap : HasDirichletGap S δ) :
    HasDirichletGap T (δ / (T.card : ℝ)) := by
  intro f hf
  let c : ℝ := Fintype.card φ.ker
  let D (t : K) : ℝ := ∑ y : K, (f (t * y) - f y)^2
  have hc : 0 < c := by positivity
  have hS0 : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hT : T.Nonempty := (hS.image φ).mono hST
  have hT0 : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hsum (u : K → ℝ) : (∑ x : G, u (φ x)) = c * ∑ y : K, u y := by
    calc
      _ = ∑ z : Σ y : K, φ ⁻¹' ({y} : Set K), u (φ (Equiv.sigmaFiberEquiv φ z)) :=
        (Equiv.sum_comp (Equiv.sigmaFiberEquiv φ) (fun x => u (φ x))).symm
      _ = ∑ y : K, ∑ _x : φ ⁻¹' ({y} : Set K), u y := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        change u (φ x.val) = u y
        rw [show φ x.val = y from x.property]
      _ = ∑ y : K, c * u y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hφ y)]
      _ = _ := by rw [Finset.mul_sum]
  have hmean : (∑ x : G, f (φ x)) = 0 := by rw [hsum f, hf, mul_zero]
  have hmove (s : G) : (∑ x : G, (f (φ (s * x)) - f (φ x))^2) = c * D (φ s) := by
    simp only [map_mul]
    exact hsum (fun y => (f (φ s * y) - f y)^2)
  have hb := hgap (fun x => f (φ x)) hmean
  change δ * (∑ x : G, f (φ x)^2) ≤
    (∑ s ∈ S, ∑ x : G, (f (φ (s * x)) - f (φ x))^2) / (2 * (S.card : ℝ)) at hb
  rw [hsum (fun y => f y^2)] at hb
  simp_rw [hmove] at hb
  rw [← Finset.mul_sum] at hb
  have hle : (∑ s ∈ S, D (φ s)) ≤ (S.card : ℝ) * ∑ t ∈ T, D t := by
    calc
      _ ≤ ∑ _s ∈ S, ∑ t ∈ T, D t := by
        apply Finset.sum_le_sum
        intro s hs
        exact Finset.single_le_sum (f := D) (fun t _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (hST (Finset.mem_image_of_mem φ hs))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hscale := ((le_div_iff₀ (by positivity : 0 < 2 * (S.card : ℝ))).mp hb).trans
    (mul_le_mul_of_nonneg_left hle hc.le)
  have he : δ * (∑ y : K, f y^2) * 2 ≤ ∑ t ∈ T, D t := by
    apply (mul_le_mul_iff_right₀ (mul_pos hc hS0)).mp
    convert hscale using 1 <;> ring
  change (δ / (T.card : ℝ)) * (∑ y : K, f y^2) ≤ (∑ t ∈ T, D t) / (2 * (T.card : ℝ))
  apply (le_div_iff₀ (by positivity : 0 < 2 * (T.card : ℝ))).mpr
  convert he using 1
  field_simp [hT0.ne']

/-- Arithmetic congruence expansion in the normalization of BK Lemma A.2.
To use it one supplies the concrete quotient map and generator inclusion. -/
theorem congruence_gap_for_subgroupGenerators
    (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (hH : (sl2CongruenceReduction 4).ker ≤ H)
    (S : Finset H) (hS : S.Nonempty) (hsymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set H) = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ) [NeZero q] {G : Type*} [Group G] [Fintype G]
      (J : Subgroup G) (T : Finset G)
      (φ : H.map (sl2CongruenceReduction q) →* J), Function.Surjective φ →
      (sl2CongruenceGenerators H S q).image φ ⊆ subgroupGenerators T J →
      HasDirichletGap (subgroupGenerators T J) (δ / ((subgroupGenerators T J).card : ℝ)) := by
  obtain ⟨δ, hδ, hgap⟩ := selberg_brooks_congruence_gap H hH S hS hsymm hgen
  refine ⟨δ, hδ, ?_⟩
  intro q _ G _ _ J T φ hφ hST
  refine hasDirichletGap_of_surjective_generator_image
    (sl2CongruenceGenerators H S q) (hS.image _) φ hφ
    (subgroupGenerators T J) ?_ δ (hgap q)
  intro t ht
  grind only [= Finset.subset_iff, = Finset.mem_image]

end
end Kontorovich.ApollonianLocalGlobal
