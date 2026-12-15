module

public import Kontorovich.ApollonianLocalGlobal.UniformCounting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

public section

namespace Kontorovich.ApollonianLocalGlobal

/-- Every nonzero Descartes vector over a field of characteristic different
from two has a nonzero slope at some direction distinct from a prescribed label. -/
theorem exists_descartes_slope {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (x : Fin 4 → K) (hcone : coneForm x = 0) (hx : x ≠ 0) (j : Fin 4) :
    ∃ i : Fin 4, i ≠ j ∧ 2 * ((x 0 + x 1 + x 2 + x 3) - 2 * x i) ≠ 0 := by
  classical
  by_contra! h
  let t := x 0 + x 1 + x 2 + x 3
  let c := t / 2
  have ht : t = 2 * c := by
    calc
      t = c * 2 := (div_mul_cancel₀ t h₂).symm
      _ = 2 * c := mul_comm _ _
  have hshape (i : Fin 4) : x i = if i = j then x j else c := by
    by_cases hij : i = j
    · simp [hij]
    · have hzero : t - 2 * x i = 0 := (mul_eq_zero.mp (h i hij)).resolve_left h₂
      have hm : 2 * x i = 2 * c := (sub_eq_zero.mp hzero).symm.trans ht
      simpa only [ite_eq_right hij] using mul_left_cancel₀ h₂ hm
  have hsum : t = x j + 3 * c := by
    change x 0 + x 1 + x 2 + x 3 = x j + 3 * c
    conv_lhs => rw [hshape 0, hshape 1, hshape 2, hshape 3]
    fin_cases j <;> norm_num <;> ring
  have hj : x j = -c := by
    linear_combination ht - hsum
  have hsq (i : Fin 4) : x i ^ 2 = c ^ 2 := by
    rw [hshape i]
    split <;> simp [hj]
  change 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) - t ^ 2 = 0 at hcone
  simp only [hsq, ht] at hcone
  have hz : (2 * c) ^ 2 = 0 := by
    linear_combination hcone
  have hm : 2 * c = 0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hz)
  have hc : c = 0 := (mul_eq_zero.mp hm).resolve_left h₂
  apply hx
  funext i
  simp [hshape i, hj, hc]

/-- Bézout primitivity ensures that an integral Descartes vector has a
nonzero slope modulo each odd prime. -/
private theorem exists_odd_prime_slope {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (v : Quad) (hv : descartes v = 0) (hprim : ∃ b : Quad, b ⬝ᵥ v = 1)
    (j : Fin 4) :
    ∃ i : Fin 4, i ≠ j ∧ ((2 * (total v - 2 * v i) : ℤ) : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hp₁ | hp₂'
    · exact hp.ne_one hp₁
    · exact hp₂ hp₂'
  have hc : coneForm (reduceQuad p v) = 0 := by
    rw [reduce_level, hv, Int.cast_zero]
  have hn : reduceQuad p v ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := hprim
    have hdot := reduce_dot p b v
    rw [h, dotProduct_zero, hb, Int.cast_one] at hdot
    exact zero_ne_one hdot
  simpa [reduceQuad, total] using exists_descartes_slope h₂ (reduceQuad p v) hc hn j

/-- Odd-prime slope nonvanishing at every point of the integral orbit. -/
theorem orbit_exists_odd_prime_slope {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (s : Seed) (w : List (Fin 4)) (j : Fin 4) :
    ∃ i : Fin 4, i ≠ j ∧
      ((2 * (total (orbit s.bend w) - 2 * orbit s.bend w i) : ℤ) : ZMod p) ≠ 0 := by
  exact exists_odd_prime_slope hp hp₂ _ ((orbit_cone ..).trans s.cone) (orbit_bezout s w) j

end Kontorovich.ApollonianLocalGlobal
