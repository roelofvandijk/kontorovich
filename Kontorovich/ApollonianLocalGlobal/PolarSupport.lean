module

public import Kontorovich.ApollonianLocalGlobal.QuadraticSums

public section

open scoped BigOperators

namespace Kontorovich.ApollonianLocalGlobal

/-- A nonzero complete sum has zero phase on every direction in the doubled
polar kernel. The quadratic term at the direction is retained. -/
theorem phase_eq_zero_of_complete_ne_zero (q : ℕ) [NeZero q] (A B C : ℤ)
    (r n m : ZMod q) (w : ZMod q × ZMod q)
    (h₁ : 2 * (A * w.1 + B * w.2) = 0) (h₂ : 2 * (B * w.1 + C * w.2) = 0)
    (h : complete q A B C r n m ≠ 0) :
    quadPhase A B C r n m w = 0 := by
  let f := quadPhase A B C r n m
  let χ := ZMod.stdAddChar (N := q)
  let S := ∑ z : ZMod q × ZMod q, χ (f z)
  have hphase (z : ZMod q × ZMod q) : f (z + w) = f z + f w := by
    calc
      _ = f z + f w + r * ((2 * (A * w.1 + B * w.2)) * z.1 +
          (2 * (B * w.1 + C * w.2)) * z.2) := by
        simp only [f, quadPhase, Prod.fst_add, Prod.snd_add]
        ring
      _ = _ := by simp [h₁, h₂]
  have htrans : (∑ z : ZMod q × ZMod q, χ (f (z + w))) = S :=
    Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl
  simp_rw [hphase, χ.map_add_eq_mul] at htrans
  rw [← Finset.sum_mul] at htrans
  have hS : S ≠ 0 := by
    intro hs
    apply h
    change S / (q : ℂ) ^ 2 = 0
    rw [hs, zero_div]
  change S * χ (f w) = S at htrans
  have hχ : χ (f w) = 1 := mul_left_cancel₀ hS (by simpa only [mul_one] using htrans)
  exact ZMod.injective_stdAddChar (by simpa only [AddChar.map_zero_eq_one] using hχ)

/-- Translation by each scaled adjugate column gives a necessary congruence.
Only twice the scaled determinant needs to vanish, so the constant quadratic
terms must be kept for dyadic moduli. -/
private theorem adjugate_phase_eq_zero_of_complete_ne_zero (q : ℕ) [NeZero q]
    (A B C : ℤ) (r n m t : ZMod q)
    (ht : 2 * t * ((A * C - B ^ 2 : ℤ) : ZMod q) = 0)
    (h : complete q A B C r n m ≠ 0) :
    let Δ : ZMod q := ((A * C - B ^ 2 : ℤ) : ZMod q)
    t * (C * n - B * m + r * t * C * Δ) = 0 ∧
      t * (A * m - B * n + r * t * A * Δ) = 0 := by
  push_cast at ht ⊢
  have hC := phase_eq_zero_of_complete_ne_zero q A B C r n m
    (t * C, -(t * B)) (by dsimp; linear_combination ht) (by dsimp; ring) h
  have hA := phase_eq_zero_of_complete_ne_zero q A B C r n m
    (-(t * B), t * A) (by dsimp; ring) (by dsimp; linear_combination ht) h
  simp only [quadPhase] at hC hA
  exact ⟨by linear_combination hC, by linear_combination hA⟩

private theorem cast_div_mul_eq_zero_iff (q d : ℕ) [NeZero q] (hd : d ∣ q) (x : ℤ) :
    ((q / d : ℕ) : ZMod q) * (x : ZMod q) = 0 ↔ (d : ℤ) ∣ x := by
  have hq := Nat.div_mul_cancel hd
  have ht : q / d ≠ 0 := by
    intro hz
    exact NeZero.ne q (by simpa [hz] using hq.symm)
  have hq' := congrArg (fun z : ℕ ↦ (z : ℤ)) hq
  push_cast at hq'
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, ← hq']
  exact mul_dvd_mul_iff_left (by exact_mod_cast ht)

/-- For any common divisor `g` of the modulus and twice the determinant,
the two adjugate columns yield divisibility conditions modulo `g`. -/
private theorem adjugate_dvd_of_complete_ne_zero (q : ℕ) [NeZero q] (A B C r n m : ℤ)
    (g : ℕ) (hgq : g ∣ q) (hgΔ : (g : ℤ) ∣ 2 * (A * C - B ^ 2))
    (h : complete q A B C r n m ≠ 0) :
    let Δ := A * C - B ^ 2
    let t := (q / g : ℕ)
    (g : ℤ) ∣ C * n - B * m + r * t * C * Δ ∧
      (g : ℤ) ∣ A * m - B * n + r * t * A * Δ := by
  let Δ := A * C - B ^ 2
  let t := (q / g : ℕ)
  have ht := (cast_div_mul_eq_zero_iff q g hgq (2 * Δ)).2 hgΔ
  have ht' : 2 * (t : ZMod q) * (Δ : ZMod q) = 0 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, mul_left_comm, mul_assoc] using ht
  have hp := adjugate_phase_eq_zero_of_complete_ne_zero q A B C r n m t ht' h
  refine ⟨(cast_div_mul_eq_zero_iff q g hgq _).1 ?_,
    (cast_div_mul_eq_zero_iff q g hgq _).1 ?_⟩
  · simpa only [t, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      using hp.1
  · simpa only [t, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
      using hp.2

/-- The two determinant-gcd support congruences, including (5.29), for all
positive moduli. The additive numerator need not be a unit. -/
private theorem adjugate_gcd_dvd_of_complete_ne_zero (q : ℕ) [NeZero q] (A B C r n m : ℤ)
    (h : complete q A B C r n m ≠ 0) :
    let g := Int.gcd (q : ℤ) (A * C - B ^ 2)
    (g : ℤ) ∣ C * n - B * m ∧ (g : ℤ) ∣ A * m - B * n := by
  let Δ := A * C - B ^ 2
  let g := Int.gcd (q : ℤ) Δ
  let t := (q / g : ℕ)
  have hgq : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (q : ℤ) Δ)
  have hgΔ : (g : ℤ) ∣ Δ := Int.gcd_dvd_right (q : ℤ) Δ
  have hp := adjugate_dvd_of_complete_ne_zero q A B C r n m g hgq
    (dvd_mul_of_dvd_right hgΔ 2) h
  have hc : (g : ℤ) ∣ r * t * C * Δ := dvd_mul_of_dvd_right hgΔ _
  have ha : (g : ℤ) ∣ r * t * A * Δ := dvd_mul_of_dvd_right hgΔ _
  exact ⟨by simpa only [t, Δ, add_sub_cancel_right] using dvd_sub hp.1 hc,
    by simpa only [t, Δ, add_sub_cancel_right] using dvd_sub hp.2 ha⟩

/-- The modulus `gcd(q, 2Δ)` also yields the two necessary congruences,
with their quadratic correction terms. -/
private theorem adjugate_twice_gcd_dvd_of_complete_ne_zero (q : ℕ) [NeZero q] (A B C r n m : ℤ)
    (h : complete q A B C r n m ≠ 0) :
    let Δ := A * C - B ^ 2
    let g := Int.gcd (q : ℤ) (2 * Δ)
    let t := (q / g : ℕ)
    (g : ℤ) ∣ C * n - B * m + r * t * C * Δ ∧
      (g : ℤ) ∣ A * m - B * n + r * t * A * Δ := by
  dsimp only
  refine adjugate_dvd_of_complete_ne_zero q A B C r n m _ ?_ (Int.gcd_dvd_right ..) h
  exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (q : ℤ) (2 * (A * C - B ^ 2)))

end Kontorovich.ApollonianLocalGlobal
