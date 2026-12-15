module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators

/-- If each neighborhood contains at most `D` indices, including its own
index, there is a separated subcollection whose mass times `D` bounds the
original mass. -/
theorem exists_weighted_separated_finset {ι : Type*} (S : Finset ι) (m : ι → ℝ)
    (R : ι → ι → Prop) [DecidableRel R] (D : ℕ)
    (hm : ∀ i ∈ S, 0 ≤ m i) (hrefl : ∀ i, R i i) (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (hdegree : ∀ i ∈ S, (S.filter (R i)).card ≤ D) :
    ∃ F : Finset ι, F ⊆ S ∧ (∀ i ∈ F, ∀ j ∈ F, i ≠ j → ¬ R i j) ∧
      (∑ i ∈ S, m i) ≤ (D : ℝ) * ∑ i ∈ F, m i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hmax⟩ := S.exists_max_image m hS
      let T := S.filter fun j => ¬ R i j
      have hTS : T ⊆ S := Finset.filter_subset _ _
      have hiT : i ∉ T := fun h => (Finset.mem_filter.mp h).2 (hrefl i)
      have hlt : T ⊂ S := (Finset.ssubset_iff_of_subset hTS).2 ⟨i, hi, hiT⟩
      have hdegT (j) (hj : j ∈ T) : (T.filter (R j)).card ≤ D :=
        (Finset.card_le_card (Finset.filter_subset_filter (R j) hTS)).trans (hdegree j (hTS hj))
      obtain ⟨F, hFT, hF, hsum⟩ := ih T hlt (fun j hj => hm j (hTS hj)) hdegT
      have hiF : i ∉ F := fun h => hiT (hFT h)
      have hnot (j) (hj : j ∈ F) : ¬ R i j := (Finset.mem_filter.mp (hFT hj)).2
      refine ⟨insert i F, Finset.insert_subset hi (hFT.trans hTS), ?_, ?_⟩
      · intro j hj k hk hjk
        rcases Finset.mem_insert.mp hj with hj | hj
        · rcases Finset.mem_insert.mp hk with hk | hk
          · exact (hjk (hj.trans hk.symm)).elim
          · rw [hj]
            exact hnot k hk
        · rcases Finset.mem_insert.mp hk with hk | hk
          · rw [hk]
            exact fun h => hnot j hj (hsymm h)
          · exact hF j hj k hk hjk
      · have hneighbors : (∑ j ∈ S.filter (R i), m j) ≤ (D : ℝ) * m i := by
          calc
            _ ≤ ∑ j ∈ S.filter (R i), m i :=
              Finset.sum_le_sum fun j hj => hmax j (Finset.mem_filter.mp hj).1
            _ = ((S.filter (R i)).card : ℝ) * m i := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdegree i hi)) (hm i hi)
        calc
          (∑ j ∈ S, m j) = (∑ j ∈ S.filter (R i), m j) + ∑ j ∈ T, m j :=
            (Finset.sum_filter_add_sum_filter_not S (R i) m).symm
          _ ≤ (D : ℝ) * m i + (D : ℝ) * ∑ j ∈ F, m j := add_le_add hneighbors hsum
          _ = (D : ℝ) * ∑ j ∈ insert i F, m j := by rw [Finset.sum_insert hiF, mul_add]
    · have h₀ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨∅, by simp⟩

end Kontorovich.ApollonianLocalGlobal
