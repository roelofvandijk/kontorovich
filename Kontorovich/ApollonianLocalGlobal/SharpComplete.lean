module

public import Kontorovich.ApollonianLocalGlobal.PolarSupport
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

open scoped BigOperators

namespace Kontorovich.ApollonianLocalGlobal

abbrev sharpPolar {q : ℕ} (a b c : ZMod q) (z : ZMod q × ZMod q) : Prop :=
  2 * (a * z.1 + b * z.2) = 0 ∧ 2 * (b * z.1 + c * z.2) = 0

theorem sharpUnitPivot (A B C : ℤ) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (q : ℕ) :
    q ≠ 0 → ∃ u v x y : ZMod q,
      u * (A * x + B * y) + v * (B * x + C * y) = 1 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => exact fun _ ↦ ⟨0, 0, 0, 0, Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
      intro _
      have hunit (z : ℤ) (hz : ¬ p ∣ z.natAbs) : IsUnit (z : ZMod (p ^ e)) := by
        have h := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2 hz
        obtain hpos | hneg := Int.natAbs_eq z
        · rw [hpos, Int.cast_natCast]
          exact h
        · rw [hneg, Int.cast_neg, Int.cast_natCast]
          exact h.neg
      by_cases ha : p ∣ A.natAbs
      · by_cases hb : p ∣ B.natAbs
        · have hc : ¬ p ∣ C.natAbs := by
            intro hc
            have hd := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
            have hh : (A.natAbs.gcd B.natAbs).gcd C.natAbs = 1 := by
              simpa [Int.gcd_def] using hprim
            exact hp.not_dvd_one (hh ▸ hd)
          refine ⟨0, (C : ZMod (p ^ e))⁻¹, 0, 1, ?_⟩
          simpa using ZMod.inv_mul_of_unit _ (hunit C hc)
        · refine ⟨0, (B : ZMod (p ^ e))⁻¹, 1, 0, ?_⟩
          simpa using ZMod.inv_mul_of_unit _ (hunit B hb)
      · refine ⟨(A : ZMod (p ^ e))⁻¹, 0, 1, 0, ?_⟩
        simpa using ZMod.inv_mul_of_unit _ (hunit A ha)
  | coprime a b ha hb hab iha ihb =>
      intro _
      obtain ⟨ua, va, xa, ya, hA⟩ := iha (by omega)
      obtain ⟨ub, vb, xb, yb, hB⟩ := ihb (by omega)
      let e := ZMod.chineseRemainder hab
      refine ⟨e.symm (ua, ub), e.symm (va, vb), e.symm (xa, xb), e.symm (ya, yb),
        e.injective ?_⟩
      simp only [map_add, map_mul, map_intCast, map_one, RingEquiv.apply_symm_apply]
      exact Prod.ext hA hB

theorem card_delta_kernel_le (q : ℕ) [NeZero q] (Δ : ℤ) :
    Fintype.card {z : ZMod q // (Δ : ZMod q) * z = 0} ≤ Int.gcd (q : ℤ) Δ := by
  let g := Int.gcd (q : ℤ) Δ
  have hgq : g ∣ q := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (q : ℤ) Δ)
  obtain ⟨t, hqt⟩ := hgq
  have hg : g ≠ 0 := fun h => NeZero.ne q (by simp [hqt, h])
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => NeZero.ne q (by simp [hqt, h])
  have hdiv (z : {z : ZMod q // (Δ : ZMod q) * z = 0}) : t ∣ z.val.val := by
    have hz : (q : ℤ) ∣ Δ * (z.val.val : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using z.property
    have hqg : (q : ℤ) ∣ (g : ℤ) * (z.val.val : ℤ) := by
      rw [show (g : ℤ) = _ from Int.gcd_eq_gcd_ab (q : ℤ) Δ]
      convert dvd_add
        (dvd_mul_right (q : ℤ) (Int.gcdA (q : ℤ) Δ * (z.val.val : ℤ)))
        (dvd_mul_of_dvd_left hz (Int.gcdB (q : ℤ) Δ)) using 1; ring
    have hgt : (g : ℤ) * (t : ℤ) = (q : ℤ) := by exact_mod_cast hqt.symm
    rw [← hgt] at hqg
    exact Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_left (by exact_mod_cast hg)).mp hqg)
  let encode (z : {z : ZMod q // (Δ : ZMod q) * z = 0}) : Fin g :=
    ⟨z.val.val / t, (Nat.div_lt_iff_lt_mul ht).mpr (hqt ▸ z.val.val_lt)⟩
  have hinj : Function.Injective encode := by
    intro z w he
    have h := congrArg Fin.val he
    change z.val.val / t = w.val.val / t at h
    have hv : z.val.val = w.val.val := by
      rw [← Nat.div_mul_cancel (hdiv z), h, Nat.div_mul_cancel (hdiv w)]
    apply Subtype.ext
    rw [← ZMod.natCast_zmod_val z.val, ← ZMod.natCast_zmod_val w.val, hv]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective encode hinj

private theorem card_sharpPolar_le_gcd (q : ℕ) [NeZero q] (A B C : ℤ)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (htwo : IsUnit (2 : ZMod q)) :
    Fintype.card {z : ZMod q × ZMod q // sharpPolar A B C z} ≤
      Int.gcd (q : ℤ) (A * C - B ^ 2) := by
  let Δ := A * C - B ^ 2
  obtain ⟨u, v, x, y, h⟩ := sharpUnitPivot A B C hprim q (NeZero.ne q)
  let a : ZMod q := u * A + v * B
  let b : ZMod q := u * B + v * C
  have hp : a * x + b * y = 1 := by
    dsimp [a, b]
    linear_combination h
  have hcancel (z : ZMod q) (hz : 2 * z = 0) : z = 0 :=
    (htwo.mul_right_inj (b := z) (c := 0)).mp (by simpa only [mul_zero] using hz)
  have hrow₁ (z : {z : ZMod q × ZMod q // sharpPolar A B C z}) :
      (A : ZMod q) * z.val.1 + (B : ZMod q) * z.val.2 = 0 := hcancel _ z.property.1
  have hrow₂ (z : {z : ZMod q × ZMod q // sharpPolar A B C z}) :
      (B : ZMod q) * z.val.1 + (C : ZMod q) * z.val.2 = 0 := hcancel _ z.property.2
  have hcoord (z : {z : ZMod q × ZMod q // sharpPolar A B C z}) :
      a * z.val.1 + b * z.val.2 = 0 := by
    dsimp [a, b]
    linear_combination u * hrow₁ z + v * hrow₂ z
  let encode (z : {z : ZMod q × ZMod q // sharpPolar A B C z}) :
      {w : ZMod q // (Δ : ZMod q) * w = 0} :=
    ⟨x * z.val.2 - y * z.val.1, by
      dsimp [Δ]
      push_cast
      linear_combination (x * (A : ZMod q) + y * (B : ZMod q)) * hrow₂ z -
        (x * (B : ZMod q) + y * (C : ZMod q)) * hrow₁ z⟩
  have hinj : Function.Injective encode := by
    intro z w he
    have h₂ := congrArg Subtype.val he
    change x * z.val.2 - y * z.val.1 = x * w.val.2 - y * w.val.1 at h₂
    have e₁ (t : ZMod q × ZMod q) :
        x * (a * t.1 + b * t.2) - b * (x * t.2 - y * t.1) = t.1 := by
      linear_combination t.1 * hp
    have e₂ (t : ZMod q × ZMod q) :
        y * (a * t.1 + b * t.2) + a * (x * t.2 - y * t.1) = t.2 := by
      linear_combination t.2 * hp
    apply Subtype.ext
    exact Prod.ext (by rw [← e₁ z.val, ← e₁ w.val, hcoord z, hcoord w, h₂])
      (by rw [← e₂ z.val, ← e₂ w.val, hcoord z, hcoord w, h₂])
  exact (Fintype.card_le_of_injective encode hinj).trans (card_delta_kernel_le q Δ)

private theorem sharp_sum_stdAddChar_mul {q : ℕ} [NeZero q] (a : ZMod q) :
    (∑ z : ZMod q, ZMod.stdAddChar (a * z)) = if a = 0 then (q : ℂ) else 0 := by
  classical
  let ψ := (ZMod.stdAddChar (N := q)).mulShift a
  change (∑ z, ψ z) = _
  have hψ : ψ = 0 ↔ a = 0 := by
    constructor
    · intro h
      have h₁ := DFunLike.congr_fun h (1 : ZMod q)
      exact ZMod.injective_stdAddChar (by simpa [ψ] using h₁)
    · rintro rfl
      simp [ψ, AddChar.one_eq_zero]
  rw [ψ.sum_eq_ite, ZMod.card]
  simp only [hψ]

/-- Translate the doubled polar kernel bound to a squared complete-sum bound. -/
theorem sharp_norm_complete_sq_le_of_card (q : ℕ) [NeZero q] (A B C : ℤ)
    (r n m : ZMod q) (hr : IsUnit r) (bound : ℕ)
    (hcount : Fintype.card {z : ZMod q × ZMod q // sharpPolar A B C z} ≤ bound) :
    ‖complete q A B C r n m‖ ^ 2 ≤ (bound : ℝ) / (q : ℝ) ^ 2 := by
  classical
  let R := ZMod q
  let χ := ZMod.stdAddChar (N := q)
  let f := quadPhase A B C r n m
  let S := ∑ z : R × R, χ (f z)
  let K := sharpPolar (q := q) A B C
  have hd : S * star S = ∑ u : R × R, ∑ v : R × R, χ (f (u + v) - f v) := by
    calc
      S * star S = ∑ v : R × R, ∑ w : R × R, χ (f w - f v) := by
        rw [show S = ∑ z : R × R, χ (f z) from rfl, star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← starRingEnd_apply, ← AddChar.map_neg_eq_conj, ← χ.map_add_eq_mul, ← sub_eq_add_neg]
      _ = ∑ v : R × R, ∑ u : R × R, χ (f (u + v) - f v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        exact (Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ ↦ rfl).symm
      _ = _ := Finset.sum_comm
  have hkernel (u : R × R) :
      (∑ v : R × R, χ (f (u + v) - f v)) =
        χ (f u) * (if K u then (q : ℂ) ^ 2 else 0) := by
    let b₁ : R := r * (2 * (A * u.1 + B * u.2))
    let b₂ : R := r * (2 * (B * u.1 + C * u.2))
    have hphase (v : R × R) : f (u + v) - f v = f u + (b₁ * v.1 + b₂ * v.2) := by
      simp only [f, quadPhase, b₁, b₂, Prod.fst_add, Prod.snd_add]
      ring
    simp_rw [hphase, χ.map_add_eq_mul]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, sharp_sum_stdAddChar_mul, sharp_sum_stdAddChar_mul]
    have hr₀ (t : ZMod q) : r * t = 0 ↔ t = 0 := by
      simpa only [mul_zero] using (hr.mul_right_inj (b := t) (c := 0))
    simp only [b₁, b₂, hr₀, K, sharpPolar]
    split_ifs <;> simp_all [pow_two]
  have hunscaled : ‖S‖ ^ 2 ≤ (bound : ℝ) * (q : ℝ) ^ 2 := by
    calc
      ‖S‖ ^ 2 = ‖S * star S‖ := by rw [norm_mul, norm_star, pow_two]
      _ = ‖∑ u : R × R, χ (f u) * (if K u then (q : ℂ) ^ 2 else 0)‖ := by
        rw [hd]; simp_rw [hkernel]
      _ ≤ ∑ u : R × R, ‖χ (f u) * (if K u then (q : ℂ) ^ 2 else 0)‖ :=
        norm_sum_le _ _
      _ = (Fintype.card {z : R × R // K z} : ℝ) * (q : ℝ) ^ 2 := by
        simp only [norm_mul, χ, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
        simp_rw [apply_ite (fun x : ℂ ↦ ‖x‖), norm_pow, Complex.norm_natCast, norm_zero]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  change ‖S / (q : ℂ) ^ 2‖ ^ 2 ≤ _
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow]
  apply (div_le_iff₀ (by positivity)).2
  convert hunscaled using 1
  push_cast
  field_simp

/-- For odd moduli the primitive doubled polar kernel has size at most
the gcd of the modulus with the determinant. The linear frequencies are arbitrary. -/
theorem norm_complete_sq_le_gcd (q : ℕ) [NeZero q] (A B C : ℤ)
    (r n m : ZMod q) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hr : IsUnit r) (htwo : IsUnit (2 : ZMod q)) :
    ‖complete q A B C r n m‖ ^ 2 ≤
      (Int.gcd (q : ℤ) (A * C - B ^ 2) : ℝ) / (q : ℝ) ^ 2 :=
  sharp_norm_complete_sq_le_of_card q A B C r n m hr _
    (card_sharpPolar_le_gcd q A B C hprim htwo)

end Kontorovich.ApollonianLocalGlobal
