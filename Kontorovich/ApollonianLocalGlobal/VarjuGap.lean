module
public import Kontorovich.ApollonianLocalGlobal.CongruenceExpansion
import Mathlib.Tactic.FieldSimp

/-! Varjú, deduction of Theorem A.1 from Lemmas A.2–A.3 and the
arithmetic expansion input. Repeated factors use the same two arithmetic
models. Neither the order of the finite quotient nor the number of repeated
occurrences of a generator enters the uniform constant. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical
open Finset
abbrev ArithmeticSL := Matrix.SpecialLinearGroup (Fin 2) ℤ

theorem varju_uniform_gap (H : Fin 2 → Subgroup ArithmeticSL)
    (S : ∀ i, Finset (H i)) (hH : ∀ i, (sl2CongruenceReduction 4).ker ≤ H i)
    (hne : ∀ i, (S i).Nonempty) (hsymm : ∀ i, ∀ s ∈ S i, s⁻¹ ∈ S i)
    (hgen : ∀ i, Subgroup.closure (S i : Set (H i)) = ⊤)
    (k M : ℕ) (hk : 0 < k) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {G : Type} [Group G] [Fintype G]
      (T : Finset G) (J : Fin 2 → Subgroup G)
      (levels : Fin 2 → ℕ) [∀ i, NeZero (levels i)]
      (φ : ∀ i, (H i).map (sl2CongruenceReduction (levels i)) →* J i),
      (∀ i, Function.Surjective (φ i)) →
      (∀ i, (sl2CongruenceGenerators (H i) (S i) (levels i)).image (φ i) ⊆
        subgroupGenerators T (J i)) →
      T.Nonempty → T.card ≤ M → ∀ order : Fin k → Fin 2,
      (∀ g : G, ∃ a : Fin k → G, (∀ i, a i ∈ J (order i)) ∧ (List.ofFn a).prod = g) →
      HasDirichletGap T c := by
  choose δ hδ hgap using fun i => congruence_gap_for_subgroupGenerators
    (H i) (hH i) (S i) (hne i) (hsymm i) (hgen i)
  let μ := min (δ 0) (δ 1) / M
  have hm : 0 < μ := div_pos (lt_min (hδ 0) (hδ 1)) (by positivity)
  refine ⟨μ / (2*(k:ℝ)^2), by positivity, ?_⟩
  intro G _ _ T J levels _ φ hφ hsub hT hcard order hprod
  have hn (i : Fin 2) : (subgroupGenerators T (J i)).Nonempty :=
    (((hne i).image ((sl2CongruenceReduction (levels i)).subgroupMap (H i))).image
      (φ i)).mono (hsub i)
  refine gap_of_bounded_product T hT hk (fun i => J (order i)) (fun i => hn _)
    hprod (fun i => δ (order i) / ((subgroupGenerators T (J (order i))).card:ℝ))
    μ hm.le (fun i => hgap _ _ _ _ _ (hφ _) (hsub _)) ?_
  intro i
  let r := order i
  have hc : (0:ℝ) < (subgroupGenerators T (J r)).card := by exact_mod_cast (hn r).card_pos
  have ht : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hi : min (δ 0) (δ 1) ≤ δ r := by
    rcases (show r = 0 ∨ r = 1 from by omega) with hh|hh
    · rw [hh]; exact min_le_left _ _
    · rw [hh]; exact min_le_right _ _
  calc
    μ ≤ δ r / T.card := div_le_div₀ (hδ r).le hi ht (Nat.cast_le.mpr hcard)
    _ = ((subgroupGenerators T (J r)).card:ℝ) / T.card *
        (δ r / ((subgroupGenerators T (J r)).card:ℝ)) := by field_simp

end Kontorovich.ApollonianLocalGlobal
