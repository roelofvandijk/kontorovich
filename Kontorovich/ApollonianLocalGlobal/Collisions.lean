module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti

/-- Substitution by the matrix with columns `(g,i)` and `(h,j)`.
The stored middle coefficient is twice the off-diagonal entry. -/
def collisionPullback (A B C g h i j : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨A * g^2 + 2 * B * g * i + C * i^2,
    2 * (A * g * h + B * (g * j + h * i) + C * i * j),
    A * h^2 + 2 * B * h * j + C * j^2⟩

theorem collision_complete_square (A B C a u v : ℤ) (hdet : A * C - B^2 = a^2) :
    C * (A * u^2 + 2 * B * u * v + C * v^2) = (C*v + B*u)^2 + a^2*u^2 := by
  calc
    _ = (C*v + B*u)^2 + (A*C - B^2)*u^2 := by ring
    _ = _ := by rw [hdet]

private theorem abs_first_column_le (A B C a u v : ℤ) (H K : ℕ)
    (hdet : A * C - B^2 = a^2) (ha : a ≠ 0) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hscale : (H : ℤ)^2 ≤ a^2 * (K : ℤ)^2)
    (he : A * u^2 + 2 * B * u * v + C * v^2 ≤ H) : |u| ≤ (K : ℤ) := by
  have hb : a^2 * u^2 ≤ a^2 * (K : ℤ)^2 := calc
    _ ≤ (C*v + B*u)^2 + a^2*u^2 := le_add_of_nonneg_left (sq_nonneg _)
    _ = C * (A * u^2 + 2 * B * u * v + C * v^2) :=
      (collision_complete_square A B C a u v hdet).symm
    _ ≤ C * (H : ℤ) := mul_le_mul_of_nonneg_left he hC
    _ ≤ (H : ℤ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hCH (by positivity)
    _ ≤ _ := hscale
  have hsq : u^2 ≤ (K : ℤ)^2 := le_of_mul_le_mul_left hb (sq_pos_of_ne_zero ha)
  simpa only [abs_of_nonneg (show 0 ≤ (K : ℤ) by positivity)] using sq_le_sq.mp hsq

private theorem collision_column_box (A B C a u v : ℤ) (H K : ℕ)
    (hdet : A * C - B^2 = a^2) (ha : a ≠ 0)
    (hA : 0 ≤ A) (hAH : A ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hscale : (H : ℤ)^2 ≤ a^2 * (K : ℤ)^2)
    (he : A * u^2 + 2 * B * u * v + C * v^2 ≤ H) : |u| ≤ (K : ℤ) ∧ |v| ≤ (K : ℤ) := by
  refine ⟨abs_first_column_le A B C a u v H K hdet ha hC hCH hscale he, ?_⟩
  apply abs_first_column_le C B A a v u H K (by simpa only [mul_comm C A] using hdet)
    ha hA hAH hscale
  convert he using 1
  ring

/-- BK Lemma 5.10. All bounded representatives of one positive-determinant
equivalence class lie in the image of an explicit box of substitution
matrices. The witnesses may include determinant `-1`. -/
private theorem card_collision_representatives_le (S : Finset (BinaryQuadraticForm ℤ))
    (A B C a : ℤ) (H K : ℕ) (hdet : A*C-B^2 = a^2) (ha : a ≠ 0)
    (hA : 0 ≤ A) (hAH : A ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hscale : (H : ℤ)^2 ≤ a^2 * (K : ℤ)^2)
    (hrep : ∀ F ∈ S, F.a ≤ H ∧ F.c ≤ H ∧
      ∃ g h i j, F = collisionPullback A B C g h i j) :
    S.card ≤ (2*K+1)^4 := by
  classical
  let D := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let F (z : Fin 4 → ↥D) := collisionPullback A B C (z 0).val (z 1).val (z 2).val (z 3).val
  have hD (x : ℤ) (hx : |x| ≤ (K : ℤ)) : x ∈ D := Finset.mem_Icc.mpr (abs_le.mp hx)
  have hsub : S ⊆ Finset.univ.image F := by
    intro f hf
    obtain ⟨hfA, hfC, g, h, i, j, rfl⟩ := hrep f hf
    have hg := collision_column_box A B C a g i H K hdet ha hA hAH hC hCH hscale hfA
    have hh := collision_column_box A B C a h j H K hdet ha hA hAH hC hCH hscale hfC
    refine Finset.mem_image.mpr ⟨![⟨g, hD g hg.1⟩, ⟨h, hD h hh.1⟩,
      ⟨i, hD i hg.2⟩, ⟨j, hD j hh.2⟩], Finset.mem_univ _, ?_⟩
    simp [F]
  have hcard : D.card = 2*K+1 := by
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (Finset.univ.image F).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Fin 4 → ↥D) := by simpa only [Finset.card_univ] using
      (Finset.card_image_le (s := Finset.univ) (f := F))
    _ = _ := by rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hcard]

/-- Retain all indexed occurrences of a representative. The number of
distinct forms is multiplied by the per-form multiplicity bound. -/
private theorem card_collision_occurrences_le {ι : Type*} (I : Finset ι)
    (F : ι → BinaryQuadraticForm ℤ) (J M : ℕ)
    (hforms : (I.image F).card ≤ J)
    (hmult : ∀ f ∈ I.image F, (I.filter fun i => F i = f).card ≤ M) :
    I.card ≤ J*M := by
  classical
  rw [Finset.card_eq_sum_card_image F]
  calc
    _ ≤ ∑ _f ∈ I.image F, M := Finset.sum_le_sum hmult
    _ = (I.image F).card * M := by simp
    _ ≤ J*M := Nat.mul_le_mul_right M hforms

/-- The zero represented value forces the zero dual vector for a
positive-definite form of determinant `a^2` with `a ≠ 0`. -/
theorem collision_eval_eq_zero_iff (A B C a u v : ℤ)
    (hdet : A*C-B^2 = a^2) (ha : a ≠ 0) (hC : C ≠ 0) :
    A*u^2 + 2*B*u*v + C*v^2 = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hs := collision_complete_square A B C a u v hdet
    rw [h, mul_zero] at hs
    have hu : a^2 * u^2 = 0 := by nlinarith [sq_nonneg (C*v+B*u), mul_nonneg (sq_nonneg a) (sq_nonneg u)]
    have hu' : u = 0 := by simpa [ha] using hu
    subst u
    exact ⟨rfl, by simpa [hC] using h⟩
  · rintro ⟨rfl, rfl⟩
    ring

end Kontorovich.ApollonianLocalGlobal
