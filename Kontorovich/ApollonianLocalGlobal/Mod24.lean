module

public import Kontorovich.ApollonianLocalGlobal.Density
public import Kontorovich.ApollonianLocalGlobal.LabelTransfer
import Kontorovich.ApollonianLocalGlobal.EulerLower
import Kontorovich.ApollonianLocalGlobal.PrimeAction
import Kontorovich.ApollonianLocalGlobal.PrimeConeCount
import Kontorovich.ApollonianLocalGlobal.Stabilization

/-! BK Remark 2.4. The coordinate densities stabilize at 8 and 3.
Every coordinate residue occurs at good primes, and CRT combines the
prime-power conditions at a single label. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem orbitDensity_pos_iff_label_residue (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n q : ℕ) [NeZero q] :
    0 < orbitDensity s σ n q ↔
      ∃ b ∈ labelBends s (σ 3), b ≡ (n : ℤ) [ZMOD (q : ℤ)] := by
  let S := (localOrbit s σ q).filter (fun v => v 3 = (n : ZMod q))
  have hpos : 0 < orbitDensity s σ n q ↔ S.Nonempty := by
    constructor
    · intro hd
      by_contra h
      have hc : S.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      change 0 < (q : ℝ) * (S.card : ℝ) / (localOrbit s σ q).card at hd
      simp [hc] at hd
    · intro h
      have hc := Finset.card_pos.mpr h
      have ho := hc.trans_le (Finset.card_filter_le _ _)
      change 0 < (q : ℝ) * (S.card : ℝ) / (localOrbit s σ q).card
      exact div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (Nat.cast_pos.mpr hc))
        (Nat.cast_pos.mpr ho)
  rw [hpos]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hv, hz⟩ := Finset.mem_filter.mp hv
    obtain ⟨w, hw, rfl⟩ := (localOrbit_words s σ q v).mp hv
    have hmap : (w.map σ).map σ.symm = w := by
      simp [List.map_map, Function.comp_def]
    have hrel := congrFun (orbit_relabel s.bend (w.map σ) σ) 3
    rw [hmap] at hrel
    simp only [Function.comp_apply] at hrel
    refine ⟨_, ⟨w.map σ, by simpa only [List.length_map] using hw, rfl⟩, ?_⟩
    apply (ZMod.intCast_eq_intCast_iff _ _ q).mp
    rw [Int.cast_natCast, ← hrel]
    exact hz
  · rintro ⟨b, ⟨w, hw, rfl⟩, hmod⟩
    let v : Fin 4 → ZMod q := fun i => (orbit (s.bend ∘ σ) (w.map σ.symm) i : ZMod q)
    refine ⟨v, Finset.mem_filter.mpr ⟨(localOrbit_words s σ q v).mpr ⟨w.map σ.symm,
      by simpa only [List.length_map] using hw, rfl⟩, ?_⟩⟩
    dsimp only [v]
    rw [orbit_relabel, Function.comp_apply, ← Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff _ _ q).mpr hmod

private theorem orbitDensity_pos_good_prime (s : Seed) (σ : Equiv.Perm (Fin 4)) (n p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) : 0 < orbitDensity s σ n p := by
  have hc : 0 < ((localOrbit s σ p).filter (fun v => v 3 = (n : ZMod p))).card := by
    rw [localOrbit_eq_primitiveCone s σ hp]
    by_cases hz : (n : ZMod p) = 0
    · rw [hz, card_primitiveCone_coord_three_zero (by omega : p ≠ 2), pow_two]
      have hpp : p ≤ p * p := Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos
      omega
    · rw [card_primitiveCone_coord_three_ne_zero (by omega : p ≠ 2) hz]
      exact (Nat.mul_pos (by omega) (by omega)).trans_le (Nat.le_add_right _ _)
  have ho : 0 < (localOrbit s σ p).card := hc.trans_le (Finset.card_filter_le _ _)
  unfold orbitDensity
  exact div_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos p)) (Nat.cast_pos.mpr hc))
    (Nat.cast_pos.mpr ho)

private theorem orbitDensity_pos_of_mod24 (s : Seed) (σ : Equiv.Perm (Fin 4)) (n q : ℕ)
    [NeZero q] (h24 : ∃ b ∈ labelBends s (σ 3), b ≡ (n : ℤ) [ZMOD 24]) :
    0 < orbitDensity s σ n q := by
  have hsmall (d : ℕ) [NeZero d] (hd : d ∣ 24) : 0 < orbitDensity s σ n d := by
    obtain ⟨b, hb, hmod⟩ := h24
    exact (orbitDensity_pos_iff_label_residue s σ n d).2
      ⟨b, hb, hmod.of_dvd (Int.natCast_dvd_natCast.mpr hd)⟩
  rw [orbitDensity_euler_product]
  apply Finset.prod_pos
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hpp⟩
  let e := q.factorization p
  have he : 0 < e := hpp.factorization_pos_of_dvd (NeZero.ne q) (Nat.dvd_of_mem_primeFactors hp)
  change 0 < ∑ i ∈ Finset.range (e + 1), orbitTerm s σ n (p^i)
  rw [← Nat.sum_divisors_prime_pow hpp, sum_orbitTerm_divisors]
  by_cases hp₂ : p = 2
  · subst p
    by_cases hel : e ≤ 3
    · exact hsmall _ ((pow_dvd_pow 2 hel).trans (by decide : 2^3 ∣ 24))
    · rw [orbitDensity_prime_power_eq_of_tail_zero s σ n 2 3 e (by omega)
        (orbitTerm_dyadic_high s σ n)]
      exact hsmall _ (by decide)
  simp only [orbitDensity_prime_power_eq_of_tail_zero s σ n p 1 e he
    (orbitTerm_odd_high s σ n p hpp hp₂), pow_one]
  by_cases hp₃ : p = 3
  · subst p
    exact hsmall _ (by decide)
  have hp₄ : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 4) hpp
  have hpmin := hpp.two_le
  exact orbitDensity_pos_good_prime s σ n p (by omega)

/-- At each fixed label, passing modulus 24 is equivalent to passing every
positive modulus. -/
theorem label_admissible_iff_mod24 (s : Seed) (j : Fin 4) (n : ℕ) :
    n ∈ admissible (labelBends s j) ↔
      ∃ b ∈ labelBends s j, b ≡ (n : ℤ) [ZMOD 24] := by
  constructor
  · exact fun h => h 24 (by decide)
  · intro h q hq
    let σ := Equiv.swap (3 : Fin 4) j
    have hj : σ 3 = j := Equiv.swap_apply_left _ _
    let _ : NeZero q := ⟨hq.ne'⟩
    rw [← hj] at h ⊢
    exact (orbitDensity_pos_iff_label_residue s σ n q).mp
      (orbitDensity_pos_of_mod24 s σ n q h)

/-- BK Remark 2.4. The admissible integers are precisely the residues occurring
as a coordinate in the Descartes orbit modulo 24. -/
theorem admissible_iff_mod24 (s : Seed) (n : ℕ) :
    n ∈ admissible (bends s) ↔ ∃ b ∈ bends s, b ≡ (n : ℤ) [ZMOD 24] := by
  constructor
  · exact fun h => h 24 (by decide)
  · intro h
    obtain ⟨j, w, hw, hmod⟩ := represented_mod24_even_label s h
    have hj := (label_admissible_iff_mod24 s j n).mpr
      ⟨orbit s.bend w j, ⟨w, hw, rfl⟩, hmod⟩
    intro q hq
    obtain ⟨b, ⟨u, _, rfl⟩, hu⟩ := hj q hq
    exact ⟨_, ⟨u, j, rfl⟩, hu⟩

end Kontorovich.ApollonianLocalGlobal
