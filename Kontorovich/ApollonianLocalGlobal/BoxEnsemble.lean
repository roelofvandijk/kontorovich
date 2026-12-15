module

public import Kontorovich.ApollonianLocalGlobal.PairWeights
public import Kontorovich.ApollonianLocalGlobal.Dyadic

/-! BK §3. Parameters of one shell. A single word measure and a single
spatial weight generate every row, including rows repeated by different
factorizations. The total mass already includes the main-term normalization. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

structure BoxEnsemble where
  labels : Equiv.Perm (Fin 4)
  words : List WeightedWordPair
  X : ℕ
  Y : ℕ
  spatial : ℕ × ℕ → ℝ
  spatial_nonneg : ∀ p, 0 ≤ spatial p
  spatial_le : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 Y, spatial p ≤ 1
  U : ℕ
  U_pos : 0 < U
  Q : ℕ
  width : ℝ
  width_pos : 0 < width

def BoxEnsemble.window (E : BoxEnsemble) : Window :=
  ⟨E.labels, rectangularRows E.words E.X E.Y E.spatial E.spatial_nonneg,
    E.U, E.Q, E.width, E.width_pos⟩

def BoxEnsemble.mass (E : BoxEnsemble) := (E.words.map WeightedWordPair.weight).sum

/-- Both truncation errors for one box, from one envelope M. The second
bound groups all the words at each pair before taking the absolute value. -/
theorem BoxEnsemble.transfers (E : BoxEnsemble) (s : Seed) (A : Finset ℕ)
    (M B : ℝ) (hm : E.mass ≤ M)
    (hg : ∀ p ∈ Finset.Icc 1 E.X ×ˢ Finset.Icc 1 E.Y,
      (∑ n ∈ A, |majorAtPair s E.window p n|) ≤ M)
    (hB : 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B) :
    let W := E.window
    (∑ n ∈ A, |count s W exactWeight n - count s W (truncatedWeight W) n|) ≤ B ∧
    (∑ n ∈ A, |major s W exactWeight n - major s W (truncatedWeight W) n|) ≤ B := by
  have hm0 : 0 ≤ E.mass := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact w.nonneg
  constructor
  · have h := count_tail_le_rectangular s E.window A E.words E.X E.Y E.spatial
      E.spatial_nonneg E.spatial_le rfl E.U_pos
    exact h.trans ((mul_le_mul_of_nonneg_left hm
      (by change 0 ≤ 4 * (E.X : ℝ) * E.Y / E.U; positivity)).trans hB)
  · exact (major_tail_le_box s E.window A E.X E.Y E.U_pos
      (rectangularRows_mem_box E.words E.X E.Y E.spatial E.spatial_nonneg) M (hm0.trans hm) hg).trans hB

end Kontorovich.ApollonianLocalGlobal
