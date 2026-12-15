module

public import Kontorovich.ApollonianLocalGlobal.DescartesOrbit
public import Mathlib.Algebra.Ring.Int.Parity

/-! Parity of the integral Descartes orbit and the choice of a dyadic slope. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem descartes_total_even_mod (v : Quad) (hv : descartes v = 0) :
    total v % 2 = 0 := by
  unfold descartes at hv
  have he : total v ^ 2 % 2 = 0 := by omega
  by_contra hn
  have ho : total v % 2 = 1 := by omega
  rw [pow_two, Int.mul_emod, ho] at he
  norm_num at he

/-- A Descartes vector with an odd bend has exactly two odd bends. -/
private theorem descartes_odd_bend_count (v : Quad) (hv : descartes v = 0)
    (hodd : ∃ i, v i % 2 = 1) :
    v 0 % 2 + v 1 % 2 + v 2 % 2 + v 3 % 2 = 2 := by
  have hs := descartes_total_even_mod v hv
  have hh : (v 0 % 2 + v 1 % 2 + v 2 % 2 + v 3 % 2) % 2 = 0 := by
    unfold total at hs
    omega
  have hpos : 0 < v 0 % 2 + v 1 % 2 + v 2 % 2 + v 3 % 2 := by
    obtain ⟨i, hi⟩ := hodd
    fin_cases i <;> norm_num at hi <;> omega
  have hlt : v 0 % 2 + v 1 % 2 + v 2 % 2 + v 3 % 2 < 4 := by
    by_contra! h
    have odd_sq_mod_eight (a : ℤ) (ha : a % 2 = 1) : a^2 % 8 = 1 := by
      have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rw [pow_two, Int.mul_emod]
      rcases hmod with h | h | h | h <;> norm_num [h]
    have h₀ := odd_sq_mod_eight (v 0) (by omega)
    have h₁ := odd_sq_mod_eight (v 1) (by omega)
    have h₂ := odd_sq_mod_eight (v 2) (by omega)
    have h₃ := odd_sq_mod_eight (v 3) (by omega)
    unfold descartes at hv
    have hbad : total v ^ 2 % 16 = 8 := by omega
    have hmod : total v % 16 = 0 ∨ total v % 16 = 2 ∨ total v % 16 = 4 ∨
        total v % 16 = 6 ∨ total v % 16 = 8 ∨ total v % 16 = 10 ∨
        total v % 16 = 12 ∨ total v % 16 = 14 := by omega
    rw [pow_two, Int.mul_emod] at hbad
    rcases hmod with h | h | h | h | h | h | h | h <;> norm_num [h] at hbad
  omega

/-- An odd dyadic slope can be chosen away from any prescribed label. -/
theorem orbit_odd_dyadic_slope (s : Seed) (w : List (Fin 4)) (j : Fin 4) :
    let v := orbit s.bend w
    ∃ i : Fin 4, i ≠ j ∧ ∃ b : ℤ, Odd b ∧ 2 * (total v - 2 * v i) = 4 * b := by
  dsimp only
  let v := orbit s.bend w
  have hv : descartes v = 0 := (orbit_cone s.bend w).trans s.cone
  have hs := descartes_total_even_mod v hv
  have ho : ∃ i, v i % 2 = 1 := by
    by_contra! h
    have htwo : ∀ i, (2 : ℤ) ∣ s.bend i := by
      intro i
      rw [Int.dvd_iff_emod_eq_zero, ← orbit_parity s.bend w i]
      have hi : v i % 2 ≠ 1 := h i
      change v i % 2 = 0
      omega
    exact (by decide : (2 : ℕ) ≠ 1) (s.primitive 2 htwo)
  have hc := descartes_odd_bend_count v hv ho
  have hex : ∃ i : Fin 4, i ≠ j ∧ (total v / 2 - v i) % 2 = 1 := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    have h₃ := h 3
    grind only
  obtain ⟨i, hi, hodd⟩ := hex
  refine ⟨i, hi, total v / 2 - v i, Int.odd_iff.mpr hodd, ?_⟩
  change 2 * (total v - 2 * v i) = 4 * (total v / 2 - v i)
  omega

end Kontorovich.ApollonianLocalGlobal
