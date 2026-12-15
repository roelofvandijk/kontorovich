module

public import Kontorovich.ApollonianLocalGlobal.CollisionLinear
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! BK Lemma 5.13. Count one lattice using the canonical square-divisibility modulus. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

/-- Count first coordinates modulo the gcd, then second coordinates modulo
the complementary factor. The quotients inject the lattice into a rectangle. -/
private theorem collision_linear_box_count (S : Finset (ℕ × ℕ)) (M r : ℕ) (k l : ℤ)
    (hr : 0 < r) (hkl : IsCoprime (k : ZMod r) (l : ZMod r))
    (hbox : S ⊆ (Finset.range M).product (Finset.range M))
    (hlin : ∀ x ∈ S, (r : ℤ) ∣ (x.1 : ℤ) * k + (x.2 : ℤ) * l) :
    S.card ≤ (M / Int.gcd l (r : ℤ) + 1) * (M / (r / Int.gcd l (r : ℤ)) + 1) := by
  have eq_of_dvd_sub_of_div_eq {x y h : ℕ}
      (hd : (h : ℤ) ∣ (y : ℤ) - x) (hdiv : x / h = y / h) : x = y := by
    have hm : x ≡ y [MOD h] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
    calc
      x = x % h + h * (x / h) := (Nat.mod_add_div x h).symm
      _ = y % h + h * (y / h) := by rw [show x % h = y % h from hm, hdiv]
      _ = y := Nat.mod_add_div y h
  let w := Int.gcd l (r : ℤ)
  let t := r / w
  have hwr : w ∣ r := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right l (r : ℤ))
  have hw0 : w ≠ 0 := by
    intro hz
    exact hr.ne' (by simpa [hz] using hwr)
  have hwt : w * t = r := Nat.mul_div_cancel' hwr
  have hwl : (w : ℤ) ∣ l := Int.gcd_dvd_left l (r : ℤ)
  have hwr' : (w : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hwr
  have hlw : (l : ZMod w) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd l w).mpr hwl
  have hkw : IsCoprime (k : ZMod w) (l : ZMod w) := by
    simpa using (hkl.map (ZMod.castHom hwr (ZMod w)))
  obtain ⟨u, v, huv⟩ := hkw
  rw [hlw, mul_zero, add_zero] at huv
  let f (z : ℕ × ℕ) := (z.1 / w, z.2 / t)
  let R := (Finset.range (M / w + 1)).product (Finset.range (M / t + 1))
  have hmaps : Set.MapsTo f (S : Set (ℕ × ℕ)) (R : Set (ℕ × ℕ)) := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp (hbox hz)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hz₁).le)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hz₂).le))⟩
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hdiff : (r : ℤ) ∣ ((y.1 : ℤ) - x.1) * k + ((y.2 : ℤ) - x.2) * l := by
      convert dvd_sub (hlin y hy) (hlin x hx) using 1
      ring
    have hfirst : (w : ℤ) ∣ ((y.1 : ℤ) - x.1) * k := by
      simpa only [add_sub_cancel_right] using
        (dvd_sub (hwr'.trans hdiff) (dvd_mul_of_dvd_right hwl ((y.2 : ℤ) - x.2)))
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hfirst
    rw [Int.cast_mul] at hzero
    have hd₁ : (w : ℤ) ∣ (y.1 : ℤ) - x.1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mp
      calc
        _ = (((y.1 : ℤ) - x.1 : ℤ) : ZMod w) * (u * (k : ZMod w)) := by rw [huv, mul_one]
        _ = u * ((((y.1 : ℤ) - x.1 : ℤ) : ZMod w) * (k : ZMod w)) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    have heq₁ : x.1 = y.1 := eq_of_dvd_sub_of_div_eq hd₁ (congrArg Prod.fst hxy)
    rw [heq₁, sub_self, zero_mul, zero_add, mul_comm] at hdiff
    have hcancel := dvd_gcd_mul_of_dvd_mul hdiff
    rw [← Int.coe_gcd, Int.gcd_comm] at hcancel
    change (r : ℤ) ∣ (w : ℤ) * ((y.2 : ℤ) - x.2) at hcancel
    have hcast : (r : ℤ) = (w : ℤ) * (t : ℤ) := by exact_mod_cast hwt.symm
    have hd₂ : (t : ℤ) ∣ (y.2 : ℤ) - x.2 :=
      (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hw0)).mp (hcast ▸ hcancel)
    exact Prod.ext heq₁ (eq_of_dvd_sub_of_div_eq hd₂ (congrArg Prod.snd hxy))
  simpa only [R, Finset.product_eq_sprod, Finset.card_product, Finset.card_range] using
    Finset.card_le_card_of_injOn f hmaps hinj

/-- BK (5.46) with an explicit constant and no divisor loss, using the
primitive linear form supplied by Lemma 5.12. -/
private theorem collision_quadratic_box_count_of_linear (A B C : ℤ) (M d : ℕ) (hd : d ≠ 0)
    (k l : ℤ) (hkl : IsCoprime (k : ZMod d) (l : ZMod d))
    (hlin : ∀ m n : ℤ, (d : ℤ) ∣ A*m^2 + 2*B*m*n + C*n^2 →
      (d : ℤ) ∣ (m*k+n*l)^2) :
    (((Finset.range M).product (Finset.range M)).filter (fun x =>
      (d : ℤ) ∣ A*(x.1 : ℤ)^2 + 2*B*x.1*x.2 + C*(x.2 : ℤ)^2)).card ≤
      (M : ℝ)^2 / Real.sqrt (d : ℝ) + 2 * M + 1 := by
  let r := Nat.ceilRoot 2 d
  let w := Int.gcd l (r : ℤ)
  let t := r / w
  let S := ((Finset.range M).product (Finset.range M)).filter (fun x =>
    (d : ℤ) ∣ A*(x.1 : ℤ)^2 + 2*B*x.1*x.2 + C*(x.2 : ℤ)^2)
  have hSq : ∀ a : ℕ, d ∣ a^2 ↔ r ∣ a := fun _ => Nat.dvd_pow_iff_ceilRoot_dvd (by decide)
  have hrd : r ∣ d := (hSq d).mp (dvd_pow_self d (by decide))
  have hr : 0 < r := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hd⟩)
  have hklr : IsCoprime (k : ZMod r) (l : ZMod r) := by
    simpa using (hkl.map (ZMod.castHom hrd (ZMod r)))
  have hlinr (x : ℕ × ℕ) (hx : x ∈ S) : (r : ℤ) ∣ (x.1 : ℤ) * k + (x.2 : ℤ) * l := by
    let a : ℤ := (x.1 : ℤ) * k + (x.2 : ℤ) * l
    have hs : (d : ℤ) ∣ a^2 := hlin _ _ (Finset.mem_filter.mp hx).2
    have hs' : d ∣ a.natAbs^2 := Int.natCast_dvd_natCast.mp (by
      simpa only [Int.natAbs_pow] using (Int.dvd_natAbs.mpr hs))
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ((hSq _).mp hs'))
  have hc : S.card ≤ (M / w + 1) * (M / t + 1) :=
    collision_linear_box_count S M r k l hr hklr (Finset.filter_subset _ _) hlinr
  have hwr : w ∣ r := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right l (r : ℤ))
  have hwt : w * t = r := Nat.mul_div_cancel' hwr
  have hw : 0 < w := by
    by_contra! h
    have hz : w = 0 := Nat.eq_zero_of_le_zero h
    exact hr.ne' (by simpa [hz] using hwt.symm)
  have ht : 0 < t := by
    by_contra! h
    have hz : t = 0 := Nat.eq_zero_of_le_zero h
    exact hr.ne' (by simpa [hz] using hwt.symm)
  have hroot : Real.sqrt (d : ℝ) ≤ (r : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_dvd (pow_pos hr _) (Nat.dvd_ceilRoot_pow (by decide))⟩
  have hden : 0 < Real.sqrt (d : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hd)
  have hbound (a : ℕ) (ha : 0 < a) : ((M / a : ℕ) : ℝ) ≤ (M : ℝ) / a :=
    (le_div_iff₀ (by exact_mod_cast ha)).2 (by exact_mod_cast Nat.div_mul_le_self M a)
  have h₁ : (M : ℝ) / w ≤ M := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hw)
  have h₂ : (M : ℝ) / t ≤ M := div_le_self (Nat.cast_nonneg _) (by exact_mod_cast ht)
  have hmain : (M : ℝ) / w * ((M : ℝ) / t) ≤ (M : ℝ)^2 / Real.sqrt (d : ℝ) := by
    have hh : (w : ℝ) * (t : ℝ) = (r : ℝ) := by exact_mod_cast hwt
    rw [div_mul_div_comm, hh, ← pow_two]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden hroot
  change (S.card : ℝ) ≤ _
  calc
    _ ≤ ((M / w : ℕ) : ℝ) * ((M / t : ℕ) : ℝ) + ((M / w : ℕ) : ℝ) + ((M / t : ℕ) : ℝ) + 1 := by
      have hh : (S.card : ℝ) ≤ (((M / w : ℕ) : ℝ) + 1) * (((M / t : ℕ) : ℝ) + 1) := by
        exact_mod_cast hc
      linarith
    _ ≤ _ := by
      have hmul := mul_le_mul (hbound w hw) (hbound t ht) (Nat.cast_nonneg (M / t))
        (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg w))
      linarith [hbound w hw, hbound t ht]

/-- BK Lemma 5.13 for primitive forms and positive moduli dividing the determinant. -/
theorem collision_quadratic_box_count (A B C : ℤ) (M d : ℕ) (hd : d ≠ 0)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hdet : (d : ℤ) ∣ A * C - B^2) :
    (((Finset.range M).product (Finset.range M)).filter (fun x =>
      (d : ℤ) ∣ A*(x.1 : ℤ)^2 + 2*B*x.1*x.2 + C*(x.2 : ℤ)^2)).card ≤
      (M : ℝ)^2 / Real.sqrt (d : ℝ) + 2 * M + 1 := by
  obtain ⟨k, l, hkl, hlin⟩ := collision_exists_primitive_linear_form A B C d hd hprim hdet
  exact collision_quadratic_box_count_of_linear A B C M d hd k l hkl hlin

end Kontorovich.ApollonianLocalGlobal
