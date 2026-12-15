module

public import Kontorovich.ApollonianLocalGlobal.OrbitCRT
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def primeFormA {p : ℕ} (v : Fin 4 → ZMod p) : ZMod p := v 0 + v 1

def primeFormB {p : ℕ} [Fact p.Prime] (v : Fin 4 → ZMod p) : ZMod p :=
  (v 0 + v 1 - v 2 + v 3) / 2

def primeFormC {p : ℕ} (v : Fin 4 → ZMod p) : ZMod p := v 0 + v 3

/-- The powers of `S₂S₃` realize all shears that fix the `C` coefficient. -/
theorem prime_evenOrbit_shearA (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Fin 4 → ZMod p) (t : ZMod p) :
    ∃ w ∈ evenRingOrbit v, w 0 = v 0 ∧
      primeFormA w = primeFormA v + 2 * primeFormB v * t + primeFormC v * t^2 ∧
      primeFormB w = primeFormB v + primeFormC v * t ∧
      primeFormC w = primeFormC v := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  let n := (t/2).val
  have ht : 2 * (n : ZMod p) = t := by
    rw [show (n : ZMod p) = t/2 from ZMod.natCast_zmod_val _,
      mul_comm, div_mul_cancel₀ _ h2]
  let w := ringOrbit v (pairWord 2 1 n)
  obtain ⟨_, hc, hb, hfix⟩ := pairWord_action (R := ZMod p) 2 1 (by decide) v n
  have hother : otherSum 2 1 v = v 0 + v 3 := by unfold otherSum; ring
  rw [hother] at hc hb
  have hw0 : w 0 = v 0 := hfix 0 (by decide) (by decide)
  have hw3 : w 3 = v 3 := hfix 3 (by decide) (by decide)
  change w 2 = _ at hc
  change w 1 = _ at hb
  refine ⟨w, ?_, hw0, ?_, ?_, ?_⟩
  · simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨pairWord 2 1 n, pairWord_even 2 1 n, rfl⟩
  · simp only [primeFormA, primeFormB, primeFormC, hw0, hb, ← ht]
    field_simp [h2]
    ring
  · simp only [primeFormB, primeFormC, hw0, hw3, hc, hb, ← ht]
    field_simp [h2]
    ring
  · simp only [primeFormC, hw0, hw3]

/-- The powers of `S₄S₃` realize all shears that fix the `A` coefficient. -/
theorem prime_evenOrbit_shearC (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Fin 4 → ZMod p) (t : ZMod p) :
    ∃ w ∈ evenRingOrbit v, w 0 = v 0 ∧
      primeFormA w = primeFormA v ∧
      primeFormB w = primeFormB v + primeFormA v * t ∧
      primeFormC w = primeFormC v + 2 * primeFormB v * t + primeFormA v * t^2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
  let n := (t/2).val
  have ht : 2 * (n : ZMod p) = t := by
    rw [show (n : ZMod p) = t/2 from ZMod.natCast_zmod_val _,
      mul_comm, div_mul_cancel₀ _ h2]
  let w := ringOrbit v (pairWord 2 3 n)
  obtain ⟨_, hc, hd, hfix⟩ := pairWord_action (R := ZMod p) 2 3 (by decide) v n
  have hother : otherSum 2 3 v = v 0 + v 1 := by unfold otherSum; ring
  rw [hother] at hc hd
  have hw0 : w 0 = v 0 := hfix 0 (by decide) (by decide)
  have hw1 : w 1 = v 1 := hfix 1 (by decide) (by decide)
  change w 2 = _ at hc
  change w 3 = _ at hd
  refine ⟨w, ?_, hw0, ?_, ?_, ?_⟩
  · simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨pairWord 2 3 n, pairWord_even 2 3 n, rfl⟩
  · simp only [primeFormA, hw0, hw1]
  · simp only [primeFormA, primeFormB, hw0, hw1, hc, hd, ← ht]
    field_simp [h2]
    ring
  · simp only [primeFormA, primeFormB, primeFormC, hw0, hd, ← ht]
    field_simp [h2]
    ring

end Kontorovich.ApollonianLocalGlobal
