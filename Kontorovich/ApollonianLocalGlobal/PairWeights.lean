module

public import Kontorovich.ApollonianLocalGlobal.MobiusTail

/-! Rectangular ensembles built from weighted lists of word pairs. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical

/-- A word-pair coefficient before multiplying by the spatial weight. -/
structure WeightedWordPair where
  leftWord : List (Fin 4)
  rightWord : List (Fin 4)
  weight : ℝ
  nonneg : 0 ≤ weight

/-- Every occurrence of a word pair appears at every point of the positive box. -/
def rectangularRows (words : List WeightedWordPair) (X Y : ℕ)
    (spatial : ℕ × ℕ → ℝ) (hspatial : ∀ p, 0 ≤ spatial p) : List Sample :=
  (Finset.Icc 1 X ×ˢ Finset.Icc 1 Y).toList.flatMap fun p =>
    words.map fun w =>
      ⟨w.leftWord, w.rightWord, p.1, p.2, spatial p * w.weight,
        mul_nonneg (hspatial p) w.nonneg⟩

theorem rectangularRows_mem_box (words : List WeightedWordPair) (X Y : ℕ)
    (spatial : ℕ × ℕ → ℝ) (hspatial : ∀ p, 0 ≤ spatial p) :
    ∀ r ∈ rectangularRows words X Y spatial hspatial,
      (r.x, r.y) ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y := by
  intro r hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hr
  exact Finset.mem_toList.mp hp

/-- The exact pair weight retains all multiplicities in the word list. -/
theorem rectangularRows_pair_weight (words : List WeightedWordPair) (X Y : ℕ)
    (spatial : ℕ × ℕ → ℝ) (hspatial : ∀ p, 0 ≤ spatial p) (p : ℕ × ℕ) :
    ((rectangularRows words X Y spatial hspatial).map
      fun r => if (r.x, r.y) = p then r.weight else 0).sum =
        if p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y then
          spatial p * (words.map WeightedWordPair.weight).sum else 0 := by
  let block (q : ℕ × ℕ) : List Sample := words.map fun w =>
    ⟨w.leftWord, w.rightWord, q.1, q.2, spatial q * w.weight, mul_nonneg (hspatial q) w.nonneg⟩
  have h (ps : List (ℕ × ℕ)) (hn : ps.Nodup) :
      ((ps.flatMap block).map fun r => if (r.x, r.y) = p then r.weight else 0).sum =
        if p ∈ ps then spatial p * (words.map WeightedWordPair.weight).sum else 0 := by
    induction ps with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨hq, hqs⟩ := List.nodup_cons.mp hn
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih hqs, List.mem_cons]
      by_cases hqp : q = p
      · subst q
        simp [block, Function.comp_def, hq, List.sum_map_mul_left]
      · simp [block, Function.comp_def, hqp, Ne.symm hqp]
  let P := Finset.Icc 1 X ×ˢ Finset.Icc 1 Y
  change ((P.toList.flatMap block).map fun r => if (r.x, r.y) = p then r.weight else 0).sum = _
  simpa only [Finset.mem_toList] using h P.toList P.nodup_toList

/-- The count loss for a rectangular ensemble, in terms of the total word
weight. The spatial factors may vary arbitrarily across the box. -/
theorem count_tail_le_rectangular (s : Seed) (W : Window) (A : Finset ℕ)
    (words : List WeightedWordPair) (X Y : ℕ) (spatial : ℕ × ℕ → ℝ)
    (hspatial : ∀ p, 0 ≤ spatial p)
    (hspatial_le : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, spatial p ≤ 1)
    (hrows : W.rows = rectangularRows words X Y spatial hspatial) (hU : 0 < W.U) :
    (∑ n ∈ A, |count s W exactWeight n - count s W (truncatedWeight W) n|) ≤
      4 * (X : ℝ) * Y / W.U * (words.map WeightedWordPair.weight).sum := by
  have hM : 0 ≤ (words.map WeightedWordPair.weight).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.nonneg
  refine count_tail_le_box s W A X Y hU ?_ _ hM ?_
  · rw [hrows]
    exact rectangularRows_mem_box words X Y spatial hspatial
  · intro p hp
    rw [hrows, rectangularRows_pair_weight, ite_eq_left hp]
    exact (mul_le_mul_of_nonneg_right (hspatial_le p hp) hM).trans_eq (one_mul _)

end Kontorovich.ApollonianLocalGlobal
