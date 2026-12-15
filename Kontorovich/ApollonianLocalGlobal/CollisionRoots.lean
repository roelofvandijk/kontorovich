module

public import Mathlib.Data.ZMod.Basic
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.PrincipalUnits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem collision_neg_square_unit_roots_le_two (p e a : ℕ) (hp : p.Prime)
    (he : e ≠ 0) (ha : ¬ p ∣ a) :
    Nat.card {x : ZMod (p^e) // x^2 + (a : ZMod (p^e))^2 = 0} ≤ 2 := by
  by_cases hp2 : p = 2
  · subst p
    by_cases h1 : e = 1
    · subst e
      rw [pow_one]
      simpa only [Nat.card_eq_fintype_card, ZMod.card] using
        (Nat.card_le_card_of_injective Subtype.val
          (Subtype.val_injective : Function.Injective
            (Subtype.val : {x : ZMod 2 // x^2 + (a : ZMod 2)^2 = 0} → ZMod 2)))
    · have h4 : 4 ∣ 2^e := by
        change 2^2 ∣ 2^e
        exact pow_dvd_pow 2 (show 2 ≤ e by omega)
      have ha2 : (a : ZMod 2) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a 2).mp h)
      have hk : ∀ x y : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) y ≠ 0 →
          x^2 + y^2 ≠ 0 := by decide +kernel
      have : IsEmpty {x : ZMod (2^e) // x^2 + (a : ZMod (2^e))^2 = 0} :=
        ⟨fun ⟨x, hx⟩ => hk (ZMod.castHom h4 (ZMod 4) x) (a : ZMod 4)
          (by simpa only [map_natCast] using ha2)
          (by simpa only [map_add, map_pow, map_natCast, map_zero] using
            congrArg (ZMod.castHom h4 (ZMod 4)) hx)⟩
      simp
  · classical
    have : Fact p.Prime := ⟨hp⟩
    let A : ℤ := -(a : ℤ)^2
    have hcast (m : ℕ) : (A : ZMod m) = -(a : ZMod m)^2 := by simp [A]
    have ha' : (A : ZMod p) ≠ 0 := by
      rw [hcast, neg_ne_zero]
      exact pow_ne_zero _ fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
    have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    rw [Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun x : ZMod (p^e) => x^2 + (a : ZMod (p^e))^2 = 0)
      (q := fun x => x^2 = (A : ZMod (p^e)))
      (fun x => by rw [hcast]; exact add_eq_zero_iff_eq_neg))]
    rw [ZMod.natCard_nthRoots_prime_pow_eq_natCard_nthRoots hcop he ha']
    by_cases hx : ∃ t : ZMod p, t^2 = (A : ZMod p)
    · obtain ⟨t, ht⟩ := hx
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card ?_).trans (Finset.card_le_two (a := t) (b := -t))
      intro x hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      have hzero : (x-t)*(x+t) = 0 := by linear_combination hx' - ht
      rcases mul_eq_zero.mp hzero with h | h
      · simp [sub_eq_zero.mp h]
      · simp [add_eq_zero_iff_eq_neg.mp h]
    · have : IsEmpty {t : ZMod p // t^2 = (A : ZMod p)} := ⟨fun ⟨t, ht⟩ => hx ⟨t, ht⟩⟩
      simp

private theorem collision_card_reduction (m k : ℕ) [NeZero m] [NeZero k]
    (Q : ZMod m → Prop) [DecidablePred Q] :
    Nat.card {x : ZMod (m*k) // Q (x.val : ZMod m)} =
      k * Nat.card {z : ZMod m // Q z} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
  simpa only [mul_assoc, mul_left_comm] using
    (ZMod.mul_card_filter_natCast_val (m := m) (n := m*k) (dvd_mul_right m k) Q)

private theorem collision_neg_square_roots_prime_power_card_sq_le (p e a : ℕ) (hp : p.Prime) :
    (Nat.card {x : ZMod (p^e) // x^2 + (a : ZMod (p^e))^2 = 0})^2 ≤
      4 * Nat.gcd (p^e) (a^2) := by
  classical
  have : NeZero (p^e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let T := {x : ZMod (p^e) // x^2 + (a : ZMod (p^e))^2 = 0}
  change (Nat.card T)^2 ≤ _
  have root_dvd (x : T) : p^e ∣ x.val.val ^ 2 + a^2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_pow, ZMod.natCast_zmod_val] using x.property
  have pow_of_sq (v j : ℕ) (h : p^j ∣ v^2) : p^((j+1)/2) ∣ v := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact dvd_zero _
    · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hv), Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at h
      exact (hp.pow_dvd_iff_le_factorization hv).mpr (by omega)
  by_cases hsing : p^e ∣ a^2
  · let j := (e+1)/2
    let k := e/2
    have hjk : j + k = e := by dsimp [j,k]; omega
    have hprod : p^j * p^k = p^e := by rw [← pow_add, hjk]
    have : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hQ (x : T) : (x.val.val : ZMod (p^j)) = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      exact pow_of_sq x.val.val e (by simpa using Nat.dvd_sub (root_dvd x) hsing)
    have hcard : Nat.card T ≤ Nat.card {x : ZMod (p^e) // (x.val : ZMod (p^j)) = 0} :=
      Nat.card_le_card_of_injective (fun x : T => ⟨x.val, hQ x⟩)
        (fun _ _ h => Subtype.ext (congrArg (fun z : {x : ZMod (p^e) // (x.val : ZMod (p^j)) = 0} => z.val) h))
    have hquant : Nat.card {x : ZMod (p^e) // (x.val : ZMod (p^j)) = 0} = p^k := by
      rw [← hprod]
      rw [collision_card_reduction (p^j) (p^k) (fun z => z = 0)]
      simp [Nat.card_eq_fintype_card]
    rw [hquant] at hcard
    have hk : 2*k ≤ e := by dsimp [k]; omega
    have hg : p^e ≤ Nat.gcd (p^e) (a^2) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)) (Nat.dvd_gcd dvd_rfl hsing)
    calc
      _ ≤ (p^k)^2 := Nat.pow_le_pow_left hcard 2
      _ ≤ p^e := by rw [← pow_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ _ := le_trans hg (by omega)
  · have ha0 : a ≠ 0 := by
      intro ha
      simp [ha] at hsing
    let f := a.factorization p
    have hfe : f + f < e := by
      rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ ha0), Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at hsing
      dsimp [f]
      omega
    have hfa : p^f ∣ a := (hp.pow_dvd_iff_le_factorization ha0).mpr le_rfl
    let a' := a / p^f
    have hA : p^f * a' = a := Nat.mul_div_cancel' hfa
    have ha' : ¬ p ∣ a' := by
      intro h
      apply Nat.pow_succ_factorization_not_dvd ha0 hp
      change p^(f+1) ∣ a
      rw [pow_succ, ← hA]
      exact Nat.mul_dvd_mul_left _ h
    let m := p^(e - (f+f))
    have hprod : p^f * (m * p^f) = p^e := by
      dsimp [m]
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p^f) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let b (x : T) := x.val.val / p^f
    have hb (x : T) : p^f ∣ x.val.val := by
      have ha2 : p^(f+f) ∣ a^2 := by
        rw [pow_add]
        simpa only [pow_two] using (pow_dvd_pow_of_dvd hfa 2)
      have hx2 : p^(f+f) ∣ x.val.val^2 := by
        simpa using Nat.dvd_sub
          ((pow_dvd_pow p (show f+f ≤ e by omega)).trans (root_dvd x)) ha2
      simpa only [show (f+f+1)/2 = f by omega] using pow_of_sq x.val.val (f+f) hx2
    have hB (x : T) : p^f * b x = x.val.val := Nat.mul_div_cancel' (hb x)
    have hbLt (x : T) : b x < m*p^f := by
      apply (Nat.div_lt_iff_lt_mul (pow_pos hp.pos f)).mpr
      rw [mul_comm (m*p^f), hprod]
      exact ZMod.val_lt x.val
    let Q (z : ZMod m) := z^2 + (a' : ZMod m)^2 = 0
    have hQ (x : T) : Q (((b x : ZMod (m * p^f)).val : ℕ) : ZMod m) := by
      change ((b x : ZMod (m*p^f)).val : ZMod m)^2 + (a' : ZMod m)^2 = 0
      rw [ZMod.val_natCast_of_lt (hbLt x)]
      have hscale : (p^f)^2 * m = p^e := by
        rw [pow_two, mul_assoc, mul_comm (p^f) m, hprod]
      have hD : m ∣ (b x)^2 + a'^2 := by
        apply Nat.dvd_of_mul_dvd_mul_left (pow_pos (pow_pos hp.pos f) 2)
        rw [hscale, mul_add, ← mul_pow, ← mul_pow, hA, hB]
        exact root_dvd x
      simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hD
    have hcard : Nat.card T ≤ Nat.card {x : ZMod (m*p^f) // Q (x.val : ZMod m)} :=
      Nat.card_le_card_of_injective (fun x : T => ⟨(b x : ZMod (m*p^f)), hQ x⟩) (by
        intro x y heq
        have hxy := congrArg (fun z : {x : ZMod (m*p^f) // Q (x.val : ZMod m)} => z.val.val) heq
        change (b x : ZMod (m*p^f)).val = (b y : ZMod (m*p^f)).val at hxy
        rw [ZMod.val_natCast_of_lt (hbLt x), ZMod.val_natCast_of_lt (hbLt y)] at hxy
        apply Subtype.ext
        apply ZMod.val_injective
        rw [← hB x, ← hB y, hxy])
    rw [collision_card_reduction] at hcard
    have hsmall : Nat.card {z : ZMod m // Q z} ≤ 2 :=
      collision_neg_square_unit_roots_le_two p (e-(f+f)) a' hp (by omega) ha'
    have hle : Nat.card T ≤ p^f * 2 := hcard.trans (Nat.mul_le_mul_left _ hsmall)
    have hg : p^(f+f) ≤ Nat.gcd (p^e) (a^2) := by
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _))
      apply Nat.dvd_gcd (pow_dvd_pow p (by omega))
      rw [pow_add]
      simpa only [pow_two] using (pow_dvd_pow_of_dvd hfa 2)
    calc
      _ ≤ (p^f * 2)^2 := Nat.pow_le_pow_left hle 2
      _ = 4 * p^(f+f) := by rw [mul_pow, pow_add, pow_two (p^f)]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hg

/-- Root count in BK Lemma 5.11, with `B` the off-diagonal entry and
`a^2 = A*C-B^2`. Squaring clears the square root of the gcd. -/
theorem collision_neg_square_roots_card_sq_le (q a : ℕ) (hq : q ≠ 0) :
    (Nat.card {x : ZMod q // x^2 + (a : ZMod q)^2 = 0})^2 ≤
      4^q.primeFactors.card * Nat.gcd q (a^2) := by
  classical
  have hcrt := ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors hq
    (Polynomial.X^2 + Polynomial.C (a : ℤ)^2)
  simp only [map_add, map_pow, Polynomial.aeval_X, map_natCast] at hcrt
  have hgcd : ∏ p ∈ q.primeFactors, Nat.gcd (p^q.factorization p) (a^2) =
      Nat.gcd q (a^2) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.gcd_zero_right] using
        (Nat.prod_primeFactors_pow_factorization hq).symm
    let g := Nat.gcd q (a^2)
    have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq)).ne'
    have hsub : g.primeFactors ⊆ q.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left q (a^2)), hq⟩
    calc
      _ = ∏ p ∈ q.primeFactors, p^g.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hpp).mp
          (Nat.gcd_dvd_left (p^q.factorization p) (a^2))
        have hfac : (Nat.gcd (p^q.factorization p) (a^2)).factorization p =
            g.factorization p := by
          simp only [g, Nat.factorization_gcd (pow_ne_zero _ hpp.ne_zero) (pow_ne_zero _ ha),
            Nat.factorization_gcd hq (pow_ne_zero _ ha), Finsupp.inf_apply,
            hpp.factorization_pow, Finsupp.single_eq_same]
        rw [← hfac, hj', hpp.factorization_pow, Finsupp.single_eq_same]
      _ = ∏ p ∈ g.primeFactors, p^g.factorization p := by
        symm
        apply Finset.prod_subset hsub
        intro p hp hpg
        have hf : g.factorization p = 0 := by
          by_contra hn
          exact hpg (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            Nat.dvd_of_factorization_pos hn, hg⟩)
        rw [hf, pow_zero]
      _ = g := (Nat.prod_primeFactors_pow_factorization hg).symm
  rw [hcrt, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, 4 * Nat.gcd (p^q.factorization p) (a^2) := by
      apply Finset.prod_le_prod
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact collision_neg_square_roots_prime_power_card_sq_le p (q.factorization p) a hpp
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hgcd]

end Kontorovich.ApollonianLocalGlobal
