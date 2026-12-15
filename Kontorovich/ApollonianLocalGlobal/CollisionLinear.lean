module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem collision_prime_power_linear_form (A B C : ℤ) (p e : ℕ)
    (hp : p.Prime) (he : 0 < e) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hdet : (↑(p^e) : ℤ) ∣ A * C - B^2) :
    ∃ k l : ZMod (p^e), IsCoprime k l ∧ ∀ m n : ZMod (p^e),
      (A : ZMod (p^e))*m^2 + 2*(B : ZMod (p^e))*m*n + (C : ZMod (p^e))*n^2 = 0 →
      (m*k+n*l)^2 = 0 := by
  have unit_of_not_dvd (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p^e)) := by
    have hn : ¬ p ∣ x.natAbs := by
      intro h
      exact hx (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h))
    have hu := (ZMod.isUnit_iff_coprime x.natAbs (p^e)).2
      (hp.coprime_pow_of_not_dvd hn)
    obtain h | h := Int.natAbs_eq x
    · have h' : (x : ZMod (p^e)) = (x.natAbs : ZMod (p^e)) := by
        simpa using congrArg (fun t : ℤ => (t : ZMod (p^e))) h
      rwa [h']
    · have h' : (x : ZMod (p^e)) = -(x.natAbs : ZMod (p^e)) := by
        simpa using congrArg (fun t : ℤ => (t : ZMod (p^e))) h
      rw [h']
      exact hu.neg
  have h0 : (A : ZMod (p^e)) * C - (B : ZMod (p^e))^2 = 0 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdet
  by_cases ha : (p : ℤ) ∣ A
  · have hc : ¬ (p : ℤ) ∣ C := by
      intro hc
      have hd' : (p : ℤ) ∣ A*C-B^2 :=
        dvd_trans (by exact_mod_cast dvd_pow_self p (Nat.ne_of_gt he)) hdet
      have hb2 : (p : ℤ) ∣ B^2 := by
        convert dvd_sub (dvd_mul_of_dvd_left ha C) hd' using 1
        ring
      have hb : (p : ℤ) ∣ B := by
        apply Int.natAbs_dvd_natAbs.mp
        simp only [Int.natAbs_natCast]
        exact hp.dvd_of_dvd_pow (n := 2) (by
          simpa only [Int.natAbs_natCast, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hb2)
      have hdvd : p ∣ Int.gcd (Int.gcd A B : ℤ) C :=
        Int.dvd_gcd (by exact_mod_cast Int.dvd_gcd ha hb) hc
      rw [hprim] at hdvd
      exact hp.not_dvd_one hdvd
    obtain ⟨u, hu⟩ := unit_of_not_dvd C hc
    refine ⟨B, C, ⟨0, (↑u⁻¹ : ZMod (p^e)), ?_⟩, ?_⟩
    · simp [← hu]
    · intro m n hm
      linear_combination (C : ZMod (p^e)) * hm - m^2 * h0
  · obtain ⟨u, hu⟩ := unit_of_not_dvd A ha
    refine ⟨A, B, ⟨(↑u⁻¹ : ZMod (p^e)), 0, ?_⟩, ?_⟩
    · simp [← hu]
    · intro m n hm
      linear_combination (A : ZMod (p^e)) * hm - n^2 * h0

/-- BK Lemma 5.12. Choose a primitive linear functional modulo `d` whose
square vanishes on the zero set of the form. -/
theorem collision_exists_primitive_linear_form (A B C : ℤ) (d : ℕ)
    (hd : d ≠ 0) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hdet : (d : ℤ) ∣ A * C - B^2) :
    ∃ k l : ℤ, IsCoprime (k : ZMod d) (l : ZMod d) ∧ ∀ m n : ℤ,
      (d : ℤ) ∣ A*m^2 + 2*B*m*n + C*n^2 → (d : ℤ) ∣ (m*k+n*l)^2 := by
  classical
  let R (p : d.primeFactors) := ZMod ((p : ℕ) ^ d.factorization p)
  let E : ZMod d ≃+* (∀ p : d.primeFactors, R p) := ZMod.equivPi d hd
  let F (p : d.primeFactors) : ZMod d →+* R p :=
    (Pi.evalRingHom R p).comp E.toRingHom
  have localForms (p : d.primeFactors) : ∃ k l : R p, IsCoprime k l ∧
      ∀ m n : R p, (A : R p)*m^2 + 2*(B : R p)*m*n + (C : R p)*n^2 = 0 →
        (m*k+n*l)^2 = 0 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have he := hp.factorization_pos_of_dvd hd (Nat.dvd_of_mem_primeFactors p.property)
    exact collision_prime_power_linear_form A B C p (d.factorization p) hp he hprim
      (dvd_trans (by exact_mod_cast Nat.ordProj_dvd d (p : ℕ)) hdet)
  choose k l hkl hr using localForms
  choose a b hab using hkl
  obtain ⟨K, hK⟩ := ZMod.intCast_surjective (E.symm k)
  obtain ⟨L, hL⟩ := ZMod.intCast_surjective (E.symm l)
  have fK (p : d.primeFactors) : F p (K : ZMod d) = k p := by
    rw [hK]
    exact congrFun (E.apply_symm_apply k) p
  have fL (p : d.primeFactors) : F p (L : ZMod d) = l p := by
    rw [hL]
    exact congrFun (E.apply_symm_apply l) p
  refine ⟨K, L, ⟨E.symm a, E.symm b, ?_⟩, ?_⟩
  · rw [hK, hL]
    apply E.injective
    simp only [map_add, map_mul, E.apply_symm_apply, map_one]
    exact funext hab
  · intro m n hmn
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    apply E.injective
    apply funext
    intro p
    have hz : (A : R p)*(m : R p)^2 + 2*(B : R p)*(m : R p)*(n : R p) +
        (C : R p)*(n : R p)^2 = 0 := by
      have hh := congrArg (F p) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmn)
      push_cast at hh
      simpa only [map_add, map_mul, map_pow, map_intCast, map_ofNat, map_zero] using hh
    change F p _ = F p 0
    simpa only [map_pow, map_add, map_mul, map_zero, fK, fL, map_intCast] using
      hr p (m : R p) (n : R p) hz

end Kontorovich.ApollonianLocalGlobal
