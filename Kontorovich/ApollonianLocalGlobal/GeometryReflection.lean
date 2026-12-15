module

public import Kontorovich.ApollonianLocalGlobal.GeometryCircles

/-! The two geometric completions of a tangent triple and their curvatures. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

namespace CircleFrame

private theorem sum_exception (i : Fin 4) (a b : ℝ) :
    (∑ j : Fin 4, if j = i then a else b) = a + 3 * b := by
  fin_cases i <;> norm_num [Fin.sum_univ_four] <;> ring

/-- The second completion of the three circles whose labels differ from `i`. -/
def opposite (F : CircleFrame) (i : Fin 4) : CircleCoordinates :=
  (2 : ℝ) • (∑ j, F.circle j) - (3 : ℝ) • F.circle i

theorem opposite_apply (F : CircleFrame) (i j : Fin 4) :
    F.opposite i j = 2 * (∑ k, F.circle k j) - 3 * F.circle i j := by
  simp [opposite, Finset.sum_apply]

@[simp] theorem pair_total (F : CircleFrame) (j : Fin 4) :
    circlePair (∑ k, F.circle k) (F.circle j) = -2 := by
  have h := F.gram_sum (fun _ => 1) j
  norm_num [Fin.sum_univ_four] at h ⊢
  simpa [Fin.sum_univ_four] using h

theorem opposite_pair (F : CircleFrame) (i j : Fin 4) :
    circlePair (F.opposite i) (F.circle j) = if i = j then -7 else -1 := by
  rw [← circlePairLinear_apply, opposite, map_sub, map_smul, map_smul]
  simp only [circlePairLinear_apply, F.pair_total, F.gram, smul_eq_mul]
  split <;> norm_num

private theorem norm_other_pairings (F : CircleFrame) (i : Fin 4) (c : CircleCoordinates)
    (h : ∀ j, j ≠ i → CircleTangent c (F.circle j)) :
    4 * circlePair c c =
      2 * (circlePair c (F.circle i) ^ 2 + 3) - (circlePair c (F.circle i) - 3)^2 := by
  have he (j : Fin 4) : circlePair (F.circle j) c =
      if j = i then circlePair c (F.circle i) else -1 := by
    rw [circlePair_symm]
    split
    · subst j; rfl
    · exact h j ‹_›
  have hs (j : Fin 4) : circlePair (F.circle j) c ^ 2 =
      if j = i then circlePair c (F.circle i) ^ 2 else 1 := by
    rw [he]
    split <;> norm_num
  rw [F.norm_pairings c]
  simp_rw [hs, he, sum_exception]
  ring

theorem opposite_unit (F : CircleFrame) (i : Fin 4) : CircleUnit (F.opposite i) := by
  have he := F.norm_other_pairings i (F.opposite i) (by
    intro j hj
    simpa [CircleTangent, Ne.symm hj] using F.opposite_pair i j)
  rw [F.opposite_pair, ite_eq_left rfl] at he
  unfold CircleUnit
  linarith

private theorem opposite_ne (F : CircleFrame) (i : Fin 4) : F.opposite i ≠ F.circle i := by
  intro he
  have h := F.opposite_pair i i
  rw [he, F.gram, ite_eq_left rfl, ite_eq_left rfl] at h
  norm_num at h

/-- Exactly two oriented tangent completions, even if the two bends agree. -/
theorem eq_circle_or_opposite (F : CircleFrame) (i : Fin 4) (c : CircleCoordinates)
    (hu : CircleUnit c) (h : ∀ j, j ≠ i → CircleTangent c (F.circle j)) :
    c = F.circle i ∨ c = F.opposite i := by
  have hn := F.norm_other_pairings i c h
  rw [show circlePair c c = 1 from hu] at hn
  let t := circlePair c (F.circle i)
  have ht : (t - 1) * (t + 7) = 0 := by
    dsimp [t]
    nlinarith only [hn]
  rcases mul_eq_zero.mp ht with ht | ht
  · left
    apply F.eq_of_pairings
    intro j
    by_cases hj : j = i
    · subst j
      rw [F.gram, ite_eq_left rfl]
      exact sub_eq_zero.mp ht
    · rw [F.gram, ite_eq_right (Ne.symm hj)]
      exact h j hj
  · right
    apply F.eq_of_pairings
    intro j
    by_cases hj : j = i
    · subst j
      rw [F.opposite_pair, ite_eq_left rfl]
      dsimp [t] at ht
      linarith
    · rw [F.opposite_pair, ite_eq_right (Ne.symm hj)]
      exact h j hj

private theorem positive_flip_total (F : CircleFrame) (i : Fin 4) :
    0 < 3 * (∑ j, F.circle j 0) - 4 * F.circle i 0 := by
  have hn := F.descartes
  have hb : (F.circle i 0) ^ 2 ≤ ∑ j, (F.circle j 0) ^ 2 :=
    Finset.single_le_sum (f := fun j => (F.circle j 0) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hs := F.oriented
  by_contra! h
  have hp := mul_nonneg (show 0 ≤ 4 * F.circle i 0 - 3 * (∑ j, F.circle j 0) by linarith)
    (show 0 ≤ 4 * F.circle i 0 + 3 * (∑ j, F.circle j 0) by linarith)
  nlinarith only [hn, hb, hp, sq_pos_of_pos hs]

def flip (F : CircleFrame) (i : Fin 4) : CircleFrame where
  circle j := if j = i then F.opposite i else F.circle j
  unit j := by
    by_cases hj : j = i
    · simpa only [hj, ite_eq_left] using F.opposite_unit i
    · simpa only [ite_eq_right hj] using F.unit j
  tangent := by
    intro j k hjk
    by_cases hj : j = i
    · subst j
      simpa [CircleTangent, Ne.symm hjk] using
        (F.opposite_pair i k).trans (ite_eq_right hjk)
    · by_cases hk : k = i
      · subst k
        simp [hj, CircleTangent, circlePair_symm (F.circle j), opposite_pair, Ne.symm hj]
      · simpa [hj, hk] using F.tangent hjk
  oriented := by
    have he (j : Fin 4) : (if j = i then F.opposite i else F.circle j) 0 =
        F.circle j 0 + (if j = i then F.opposite i 0 - F.circle i 0 else 0) := by
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    simp_rw [he]
    rw [Finset.sum_add_distrib, sum_exception, F.opposite_apply]
    linarith only [F.positive_flip_total i]

@[simp] theorem flip_circle_same (F : CircleFrame) (i : Fin 4) :
    (F.flip i).circle i = F.opposite i := by simp [flip]

@[simp] theorem flip_circle_other (F : CircleFrame) {i j : Fin 4} (h : j ≠ i) :
    (F.flip i).circle j = F.circle j := by simp [flip, h]

theorem eq_of_circles {F G : CircleFrame} (h : F.circle = G.circle) : F = G := by
  cases F; cases G; cases h; rfl

theorem flip_twice (F : CircleFrame) (i : Fin 4) : (F.flip i).flip i = F := by
  apply eq_of_circles
  funext j
  by_cases hj : j = i
  · subst j
    rw [flip_circle_same]
    have he := (F.flip i).eq_circle_or_opposite i (F.circle i) (F.unit i) (by
      intro k hk
      rw [flip_circle_other _ hk]
      exact F.tangent hk.symm)
    refine (he.resolve_left ?_).symm
    simpa only [flip_circle_same] using (F.opposite_ne i).symm
  · rw [flip_circle_other _ hj, flip_circle_other _ hj]

end CircleFrame
end Kontorovich.ApollonianLocalGlobal
