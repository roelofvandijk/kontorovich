module

public import Kontorovich.ApollonianLocalGlobal.RealChamber
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Boundary rays and uniform separation in the height-one chamber. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators

theorem h3Cone_sum_height (x : RealQuad) : (∑ i, x i) = realHeight x := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, realHeight]
  change x 0 + (x 1 + (x 2 + x 3)) = x 0 + x 1 + x 2 + x 3
  ring

theorem h3Cone_sum_face_mul (x y : RealQuad) :
    (∑ i, realFace x i * y i) = realHeight x * realHeight y - 2 * ∑ i, x i * y i := by
  calc
    (∑ i, realFace x i * y i) =
        ∑ i, (realHeight x * y i - 2 * (x i * y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold realFace
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3Cone_sum_height]

theorem h3Cone_null_pair_zero (x : RealQuad) (hx : ∀ i, 0 ≤ x i)
    (hface : ∀ i, 0 ≤ realFace x i) (hh : realHeight x = 1)
    (hq : 2 * ∑ i, (x i) ^ 2 = 1) :
    ∃ i j : Fin 4, i ≠ j ∧ x i + x j = 0 := by
  have hq' : 2 * ∑ i, x i * x i = 1 := by simpa only [pow_two] using hq
  have hz : (∑ i, realFace x i * x i) = 0 := by
    rw [h3Cone_sum_face_mul, hh, hq']
    norm_num
  have hvals (i : Fin 4) : x i = 0 ∨ x i = 1 / 2 := by
    have hnonneg (j : Fin 4) : 0 ≤ realFace x j * x j := mul_nonneg (hface j) (hx j)
    have hle : realFace x i * x i ≤ 0 := by
      have h := Finset.single_le_sum (f := fun j => realFace x j * x j)
        (fun j _ => hnonneg j) (Finset.mem_univ i)
      simpa only [hz] using h
    rcases mul_eq_zero.mp (le_antisymm hle (hnonneg i)) with h | h
    · exact Or.inr (by unfold realFace at h; linarith only [hh, h])
    · exact Or.inl h
  obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
    by_contra h
    have hhalf (j : Fin 4) : x j = 1 / 2 :=
      (hvals j).resolve_left (fun hj => h ⟨j, hj⟩)
    norm_num [realHeight, hhalf] at hh
  by_contra h
  have hhalf (j : Fin 4) (hji : j ≠ i) : x j = 1 / 2 := by
    apply (hvals j).resolve_left
    intro hzj
    exact h ⟨i, j, hji.symm, by rw [hi, hzj]; norm_num⟩
  have he : x = fun j => if j = i then 0 else 1 / 2 := by
    funext j
    by_cases hji : j = i
    · simpa [hji] using hi
    · simpa [hji] using hhalf j hji
  rw [he] at hh
  fin_cases i <;> norm_num [realHeight] at hh

theorem h3Cone_separation_bound (ε : ℝ) (hε : 0 < ε) (x y : RealQuad)
    (hhx : realHeight x = 1) (hface : ∀ i, 0 ≤ realFace x i)
    (hpair : ∀ i j, i ≠ j → ε ≤ x i + x j)
    (hhy : realHeight y = 1) (hy : ∀ i, 0 ≤ y i) (hyq : 2 * ∑ i, (y i) ^ 2 = 1) :
    ε / 4 ≤ 1 - 2 * ∑ i, x i * y i := by
  have hp (i j : Fin 4) (hij : i ≠ j) : 2 * ε ≤ realFace x i + realFace x j := by
    have hc : (({i, j} : Finset (Fin 4))ᶜ).card = 2 := by
      rw [Finset.card_compl, Finset.card_pair hij, Fintype.card_fin]
    obtain ⟨k, l, hkl, hcompl⟩ := Finset.card_eq_two.mp hc
    have hsum := Finset.sum_add_sum_compl ({i, j} : Finset (Fin 4)) x
    rw [hcompl, Finset.sum_pair hij, Finset.sum_pair hkl, h3Cone_sum_height, hhx] at hsum
    unfold realFace
    linarith only [hsum, hhx, hpair k l hkl]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4))
    (realFace x) Finset.univ_nonempty
  have hgood (j : Fin 4) (hji : j ≠ i) : ε ≤ realFace x j := by
    linarith only [hp i j hji.symm, hmin j (Finset.mem_univ j)]
  have hsq : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
    Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg (y j)) hi
  have hyi : y i ≤ 3 / 4 := by
    by_contra! h
    have hplus : 0 < y i + 3 / 4 := by linarith only [hy i]
    nlinarith only [mul_pos (sub_pos.mpr h) hplus, hsq, hyq]
  have hrest : (∑ j ∈ Finset.univ.erase i, y j) = 1 - y i := by
    have h := Finset.sum_erase_add Finset.univ y hi
    rw [h3Cone_sum_height, hhy] at h
    linarith only [h]
  have hprod : (∑ j ∈ Finset.univ.erase i, ε * y j) ≤
      ∑ j ∈ Finset.univ.erase i, realFace x j * y j :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hgood j (Finset.ne_of_mem_erase hj)) (hy j)
  rw [← Finset.mul_sum, hrest] at hprod
  have hlower : ε / 4 ≤ ε * (1 - y i) := by
    calc
      ε / 4 = ε * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hyi]) hε.le
  have htotal := Finset.sum_erase_add Finset.univ (fun j => realFace x j * y j) hi
  simp only [h3Cone_sum_face_mul, hhx, hhy, one_mul] at htotal
  linarith only [hlower, hprod, htotal, mul_nonneg (hface i) (hy i)]

theorem h3Cone_separation (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : RealQuad,
      realHeight x = 1 → (∀ i, 0 ≤ realFace x i) →
        (∀ i j, i ≠ j → ε ≤ x i + x j) →
        realHeight y = 1 → (∀ i, 0 ≤ y i) → 2 * (∑ i, (y i) ^ 2) = 1 →
          c ≤ 1 - 2 * ∑ i, x i * y i := by
  refine ⟨ε / 4, div_pos hε (by norm_num), ?_⟩
  intro x y hhx hface hpair hhy hy hyq
  exact h3Cone_separation_bound ε hε x y hhx hface hpair hhy hy hyq

end Kontorovich.ApollonianLocalGlobal
