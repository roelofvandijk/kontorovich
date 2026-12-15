module

public import Kontorovich.ApollonianLocalGlobal.LabelOrbits
public import Kontorovich.ApollonianLocalGlobal.ExceptionalSet

/-! ## BK §§3, 6. Fixed-label reduction

A label can depend on the target while all windows used in Parseval stay
fixed on each shell. Sum over the four local sets. Their overlap costs at
most a factor four. No fixed label for an entire residue class is needed. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical

def labelBends (s : Seed) (j : Fin 4) : Set ℤ :=
  {z | ∃ w : List (Fin 4), Even w.length ∧ orbit s.bend w j = z}

private theorem label_cover (s : Seed) (N n : ℕ) (hn : n ∈ candidates (bends s) N) :
    ∃ j : Fin 4, n ∈ candidates (labelBends s j) N := by
  obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hn
  obtain ⟨j, hj⟩ := admissible_fixed_label s ha
  refine ⟨j, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
  intro q hq
  obtain ⟨w, hw, hc⟩ := hj q hq
  exact ⟨_, ⟨w, hw, rfl⟩, hc⟩

/-- Each label can use a separate family of windows. -/
theorem count_le_label_losses (s : Seed) (N : ℕ) (W : Fin 4 → ℕ → Window) :
    ((exceptions (bends s) N).card : ℝ) ≤
      ∑ j : Fin 4, ∑ n ∈ candidates (labelBends s j) N, loss s (W j n) n := by
  let E := exceptions (bends s) N
  let A := fun j => candidates (labelBends s j) N
  let term := fun (n : ℕ) (j : Fin 4) => if n ∈ A j then loss s (W j n) n else 0
  have pos (n j) : 0 ≤ term n j := by
    unfold term
    split
    · exact loss_nonneg _ _ _
    · exact le_rfl
  calc
    _ = ∑ _n ∈ E, (1 : ℝ) := by simp [E]
    _ ≤ ∑ n ∈ E, ∑ j : Fin 4, term n j := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨ha, hm⟩ := Finset.mem_filter.mp hn
      obtain ⟨j, hj⟩ := label_cover s N n ha
      refine le_trans ?_ (Finset.single_le_sum (f := term n) (fun i _ => pos n i)
        (Finset.mem_univ j))
      rw [show term n j = loss s (W j n) n from ite_eq_left hj]
      unfold loss minor
      rw [count_zero s (W j n) n hm]
      exact scalar_transfer _ _ _
    _ = ∑ j : Fin 4, ∑ n ∈ E, term n j := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      simp only [term, ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun _ hn => (Finset.mem_filter.mp hn).2
      · exact fun _ _ _ => loss_nonneg _ _ _

end Kontorovich.ApollonianLocalGlobal
