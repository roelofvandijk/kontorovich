module

public import Kontorovich.ApollonianLocalGlobal.DescartesOrbit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Choose

/-! Even-word representatives and fixed-label local admissibility. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

/-- A reflection at a different label changes the word's parity and preserves
the chosen coordinate. -/
private theorem orbit_eq_even_word_at (v : Quad) (w : List (Fin 4)) (j : Fin 4) :
    ∃ w' : List (Fin 4), Even w'.length ∧ orbit v w' j = orbit v w j := by
  by_cases hw : Even w.length
  · exact ⟨w, hw, rfl⟩
  · obtain ⟨i, hi⟩ := exists_ne j
    refine ⟨w ++ [i], ?_, ?_⟩
    · simpa only [List.length_append, List.length_singleton] using
        (Nat.not_even_iff_odd.mp hw).add_one
    · simp [orbit, List.foldl_append, reflect, Ne.symm hi]

/-- Every admissible integer has one output label for all positive moduli. -/
theorem admissible_fixed_label (s : Seed) {n : ℕ} (hn : n ∈ admissible (bends s)) :
    ∃ j : Fin 4, ∀ q : ℕ, 0 < q → ∃ w : List (Fin 4),
      Even w.length ∧ orbit s.bend w j ≡ (n : ℤ) [ZMOD (q : ℤ)] := by
  classical
  by_contra h
  have hfail (j : Fin 4) : ∃ q : ℕ, 0 < q ∧
      ¬ ∃ w : List (Fin 4), Even w.length ∧
        orbit s.bend w j ≡ (n : ℤ) [ZMOD (q : ℤ)] :=
    (not_forall.mp (not_exists.mp h j)).imp (fun _ hq => not_imp.mp hq)
  choose q hq hmissing using hfail
  let Q : ℕ := ∏ j : Fin 4, q j
  have hQ : 0 < Q := Finset.prod_pos fun j _ => hq j
  obtain ⟨b, ⟨w, j, rfl⟩, hcong⟩ := hn Q hQ
  obtain ⟨w', hw', heq⟩ := orbit_eq_even_word_at s.bend w j
  have hdiv : (q j : ℤ) ∣ (Q : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem q (Finset.mem_univ j))
  exact hmissing j ⟨w', hw', heq ▸ hcong.of_dvd hdiv⟩

/-- Each represented residue modulo 24 has an even-word representative at one
label. -/
theorem represented_mod24_even_label (s : Seed) {a : ℤ}
    (ha : ∃ b ∈ bends s, b ≡ a [ZMOD 24]) :
    ∃ j : Fin 4, ∃ w : List (Fin 4),
      Even w.length ∧ orbit s.bend w j ≡ a [ZMOD 24] := by
  obtain ⟨b, ⟨w, j, rfl⟩, hcong⟩ := ha
  obtain ⟨w', hw', heq⟩ := orbit_eq_even_word_at s.bend w j
  exact ⟨j, w', hw', heq ▸ hcong⟩

end Kontorovich.ApollonianLocalGlobal
