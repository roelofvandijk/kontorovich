module

public import Kontorovich.ApollonianLocalGlobal.GeometryValues
public import Kontorovich.ApollonianLocalGlobal.GeometryTangency

/-! Curvilinear gaps and their subdivision by the opposite tangent circle. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

namespace CircleFrame

theorem interior_disjoint (F : CircleFrame) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (circleInterior (F.circle i)) (circleInterior (F.circle j)) := by
  rw [Set.disjoint_left]
  intro p hi hj
  have hp := F.values_pair_nonneg p h
  change F.values p i < 0 at hi
  change F.values p j < 0 at hj
  linarith only [hp, hi, hj]

/-- The open triangular gap facing the circle `i` across the other three
circles. The inequality selecting the side comes from the circle through their
three points of tangency. -/
def gap (F : CircleFrame) (i : Fin 4) : Set (ℝ × ℝ) :=
  {p | (∀ j, 0 < F.values p j) ∧ (∑ j, F.values p j) < 2 * F.values p i}

private theorem separator_eval (F : CircleFrame) (i : Fin 4) (p : ℝ × ℝ) :
    circleEval (F.separator i) p.1 p.2 = (∑ j, F.values p j) / 2 - F.values p i := by
  simp only [separator, values, circleEval, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- A gap consists of points outside the bordering triple and on the chosen
side of the circle through their contacts. -/
private theorem mem_gap_iff (F : CircleFrame) (i : Fin 4) (p : ℝ × ℝ) :
    p ∈ F.gap i ↔ (∀ j, j ≠ i → 0 < F.values p j) ∧ p ∈ circleInterior (F.separator i) := by
  change ((∀ j, 0 < F.values p j) ∧ (∑ j, F.values p j) < 2 * F.values p i) ↔
    (∀ j, j ≠ i → 0 < F.values p j) ∧ circleEval (F.separator i) p.1 p.2 < 0
  rw [F.separator_eval]
  constructor
  · rintro ⟨hp, hg⟩
    exact ⟨fun j _ => hp j, by linarith only [hg]⟩
  · rintro ⟨hp, hg⟩
    have ht := F.values_total_pos p
    refine ⟨fun j => ?_, by linarith only [hg]⟩
    by_cases hj : j = i
    · subst j; linarith only [hg, ht]
    · exact hp j hj

private theorem two_values_le_total (v : Fin 4 → ℝ) (hv : ∀ j, 0 ≤ v j)
    {i j : Fin 4} (h : i ≠ j) : v i + v j ≤ ∑ k, v k := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (f := v) (show {i,j} ⊆ (Finset.univ : Finset (Fin 4)) from Finset.subset_univ _)
    (fun k _ _ => hv k)
  simpa [Finset.sum_insert, h] using hh

private theorem gap_disjoint (F : CircleFrame) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (F.gap i) (F.gap j) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : (∀ k, 0 < F.values p k) ∧ (∑ k, F.values p k) < 2 * F.values p i := hp
  have hq' : (∀ k, 0 < F.values p k) ∧ (∑ k, F.values p k) < 2 * F.values p j := hq
  have hs := two_values_le_total (F.values p) (fun k => (hp'.1 k).le) h
  linarith only [hp'.2, hq'.2, hs]

private theorem exists_gap_of_positive (F : CircleFrame) (p : ℝ × ℝ)
    (hp : ∀ i, 0 < F.values p i) : ∃ i, p ∈ F.gap i := by
  let v := F.values p
  let s := ∑ k, v k
  by_contra! h
  have hle (j : Fin 4) : 2 * v j ≤ s := by
    by_contra! hj
    exact h j ⟨hp, hj⟩
  have hn (j : Fin 4) : 0 ≤ (s - 2 * v j) * v j :=
    mul_nonneg (sub_nonneg.mpr (hle j)) (hp j).le
  have hz : (∑ j, (s - 2 * v j) * v j) = 0 := by
    simp_rw [sub_mul, mul_assoc, ← pow_two]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have he := F.values_cone p
    change 2 * (∑ j, v j ^ 2) = s ^ 2 at he
    change s * s - 2 * ∑ j, v j ^ 2 = 0
    nlinarith only [he]
  have he (j : Fin 4) : s = 2 * v j := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz j (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (hp j).ne')
  have hs : s = v 0 + v 1 + v 2 + v 3 := Fin.sum_univ_four _
  linarith only [hs, he 0, he 1, he 2, he 3, hp 0]

@[simp] theorem flip_values_other (F : CircleFrame) (p : ℝ × ℝ) {i j : Fin 4} (h : j ≠ i) :
    (F.flip i).values p j = F.values p j := by simp [values, flip_circle_other _ h]

private theorem flip_values_total (F : CircleFrame) (p : ℝ × ℝ) (i : Fin 4) :
    ∑ j, (F.flip i).values p j = 3 * (∑ j, F.values p j) - 4 * F.values p i := by
  have he (j : Fin 4) : (F.flip i).values p j = F.values p j +
      (if j = i then (F.flip i).values p i - F.values p i else 0) := by
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [show (∑ j, (F.flip i).values p j) = ∑ j, (F.values p j +
      (if j = i then (F.flip i).values p i - F.values p i else 0)) from
        Finset.sum_congr rfl fun j _ => he j]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), values_flip]
  ring

/-- The replacement circle lies in the existing gap on the opposite side of the triple. -/
theorem opposite_inside_gap (F : CircleFrame) (i : Fin 4) :
    circleInterior (F.opposite i) ⊆ F.gap i := by
  intro p h
  have hn : (F.flip i).values p i < 0 := by simpa [values, circleInterior] using h
  have htotal := F.values_total_pos p
  have hv := F.values_flip p i
  refine ⟨fun j => ?_, by linarith only [htotal, hv, hn]⟩
  by_cases hj : j = i
  · subst j; linarith only [htotal, hv, hn]
  · have hh := (F.flip i).values_pair_nonneg p hj
    rw [flip_values_other _ _ hj] at hh
    linarith only [hh, hn]

/-- The gap has exactly one oriented disk tangent to all three boundary
circles whose interior is contained in the gap. -/
theorem fills_gap_iff (F : CircleFrame) (i : Fin 4) (c : CircleCoordinates) :
    CircleUnit c ∧ (∀ j, j ≠ i → CircleTangent c (F.circle j)) ∧
      circleInterior c ⊆ F.gap i ↔ c = F.opposite i := by
  constructor
  · rintro ⟨hu, ht, hg⟩
    refine (F.eq_circle_or_opposite i c hu ht).resolve_left ?_
    rintro rfl
    obtain ⟨p, hp⟩ := circleInterior_nonempty hu
    have hpos := (hg hp).1 i
    exact hpos.not_gt hp
  · rintro rfl
    refine ⟨F.opposite_unit i, fun j hj => ?_, F.opposite_inside_gap i⟩
    exact (F.opposite_pair i j).trans (ite_eq_right (Ne.symm hj))

/-- Deleting the newly inserted circle together with its boundary leaves
precisely the three child gaps. -/
theorem gap_refined_iff (F : CircleFrame) (i : Fin 4) (p : ℝ × ℝ) :
    p ∈ F.gap i ∧ 0 < (F.flip i).values p i ↔
      ∃ j, j ≠ i ∧ p ∈ (F.flip i).gap j := by
  have hi := F.values_flip p i
  have hs := F.flip_values_total p i
  constructor
  · rintro ⟨⟨hp, hg⟩, hpos⟩
    have he (j : Fin 4) : 0 < (F.flip i).values p j := by
      by_cases hj : j = i
      · simpa only [hj] using hpos
      · rw [flip_values_other _ _ hj]; exact hp j
    obtain ⟨j, hj⟩ := (F.flip i).exists_gap_of_positive p he
    refine ⟨j, ?_, hj⟩
    intro heq
    subst j
    have h' := hj.2
    linarith only [hi, hs, hg, h']
  · rintro ⟨j, hj, hp, hg⟩
    have htotal := F.values_total_pos p
    have hh := two_values_le_total ((F.flip i).values p) (fun k => (hp k).le) hj
    refine ⟨⟨fun k => ?_, ?_⟩, hp i⟩
    · by_cases hk : k = i
      · subst k
        linarith only [hi, hs, hg, hh, htotal]
      · simpa [flip_values_other _ _ hk] using hp k
    · linarith only [hi, hs, hg, hh]

end CircleFrame
end Kontorovich.ApollonianLocalGlobal
