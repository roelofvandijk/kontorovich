module

public import Kontorovich.ApollonianLocalGlobal.Collisions
public import Mathlib.Data.Int.GCD

public section

namespace Kontorovich.ApollonianLocalGlobal

open TauCeti

/-- In BK Lemma 5.11 a primitive representation of a positive value `z`
gives a determinant-one substitution with first column `(m,n)`. The
half-middle coefficient of the pulled-back form lies in `[0,z)`. -/
theorem collision_primitive_representation_normal_form
    (A B C a m n z : ℤ) (hdet : A * C - B ^ 2 = a ^ 2)
    (hprim : Int.gcd m n = 1) (hz : A * m ^ 2 + 2 * B * m * n + C * n ^ 2 = z)
    (hzpos : 0 < z) :
    ∃ h j b c : ℤ, m * j - h * n = 1 ∧
      collisionPullback A B C m h n j = (⟨z, 2 * b, c⟩ : BinaryQuadraticForm ℤ) ∧
      0 ≤ b ∧ b < z ∧ z * c - b ^ 2 = a ^ 2 ∧ b ^ 2 ≡ -(a ^ 2) [ZMOD z] := by
  let h₀ := -Int.gcdB m n
  let j₀ := Int.gcdA m n
  let middle (h j : ℤ) := A * m * h + B * (m * j + h * n) + C * n * j
  let last (h j : ℤ) := A * h ^ 2 + 2 * B * h * j + C * j ^ 2
  let k := middle h₀ j₀ / z
  let h := h₀ - m * k
  let j := j₀ - n * k
  let b := middle h₀ j₀ % z
  let c := last h j
  have he : m * j - h * n = 1 := by
    calc
      _ = m * Int.gcdA m n + n * Int.gcdB m n := by dsimp [h, j, h₀, j₀]; ring
      _ = (Int.gcd m n : ℤ) := (Int.gcd_eq_gcd_ab m n).symm
      _ = 1 := by rw [hprim]; rfl
  have hb : middle h j = b := by
    calc
      _ = middle h₀ j₀ - (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) * k := by
        dsimp only [middle, h, j]
        ring
      _ = middle h₀ j₀ - z * k := by rw [hz]
      _ = b := (Int.emod_def _ _).symm
  have hD : z * c - b ^ 2 = a ^ 2 := by
    calc
      _ = (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) * last h j - (middle h j) ^ 2 := by
        rw [hz, hb]
      _ = (A * C - B ^ 2) * (m * j - h * n) ^ 2 := by dsimp only [middle, last]; ring
      _ = _ := by rw [hdet, he]; simp
  refine ⟨h, j, b, c, he, ?_, Int.emod_nonneg _ hzpos.ne', Int.emod_lt_of_pos _ hzpos, hD, ?_⟩
  · change (⟨A * m ^ 2 + 2 * B * m * n + C * n ^ 2, 2 * middle h j, c⟩ :
      BinaryQuadraticForm ℤ) = ⟨z, 2 * b, c⟩
    rw [hz, hb]
  · apply Int.modEq_iff_dvd.mpr
    exact ⟨-c, by linarith⟩

/-- Dividing both entries of a representation by their gcd reduces to a
primitive representation. The removed square divides the original value. -/
theorem collision_representation_div_gcd
    (A B C m n z : ℤ) (hz : A * m ^ 2 + 2 * B * m * n + C * n ^ 2 = z)
    (hzpos : 0 < z) :
    let d := Int.gcd m n
    let m₁ := m / (d : ℤ)
    let n₁ := n / (d : ℤ)
    let z₁ := A * m₁ ^ 2 + 2 * B * m₁ * n₁ + C * n₁ ^ 2
    0 < d ∧ Int.gcd m₁ n₁ = 1 ∧ 0 < z₁ ∧ z = (d : ℤ) ^ 2 * z₁ := by
  let d := Int.gcd m n
  let m₁ := m / (d : ℤ)
  let n₁ := n / (d : ℤ)
  let z₁ := A * m₁ ^ 2 + 2 * B * m₁ * n₁ + C * n₁ ^ 2
  change 0 < d ∧ Int.gcd m₁ n₁ = 1 ∧ 0 < z₁ ∧ z = (d : ℤ) ^ 2 * z₁
  have hd : 0 < d := by
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by
        intro hn
        simp [hm, hn] at hz
        omega
      exact Int.gcd_pos_of_ne_zero_right _ hn
    · exact Int.gcd_pos_of_ne_zero_left _ hm
  have hm : m₁ * (d : ℤ) = m := Int.ediv_mul_cancel (Int.gcd_dvd_left m n)
  have hn : n₁ * (d : ℤ) = n := Int.ediv_mul_cancel (Int.gcd_dvd_right m n)
  have hz₁ : z = (d : ℤ) ^ 2 * z₁ := by
    calc
      z = A * m ^ 2 + 2 * B * m * n + C * n ^ 2 := hz.symm
      _ = A * (m₁ * d) ^ 2 + 2 * B * (m₁ * d) * (n₁ * d) + C * (n₁ * d) ^ 2 := by rw [hm, hn]
      _ = (d : ℤ) ^ 2 * z₁ := by dsimp only [z₁]; ring
  refine ⟨hd, Int.gcd_ediv_gcd_ediv_gcd hd, ?_, hz₁⟩
  by_contra! he
  rw [hz₁] at hzpos
  exact hzpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he)

end Kontorovich.ApollonianLocalGlobal
