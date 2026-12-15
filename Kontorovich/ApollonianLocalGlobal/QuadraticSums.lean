module

public import Kontorovich.ApollonianLocalGlobal.ShiftedForms
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

open scoped BigOperators

namespace Kontorovich.ApollonianLocalGlobal

/-- The quadratic and linear terms of the complete-sum phase as a residue. -/
def quadPhase {q : ℕ} (a b c r n m : ZMod q) (z : ZMod q × ZMod q) : ZMod q :=
  r * (a * z.1 ^ 2 + 2 * b * z.1 * z.2 + c * z.2 ^ 2) + n * z.1 + m * z.2

/-- The complete exponential sum in (5.25), with the numerator and linear frequencies
represented by their residues modulo the positive modulus `q`. -/
noncomputable def complete (q : ℕ) [NeZero q] (A B C : ℤ) (r n m : ZMod q) : ℂ :=
  (∑ z : ZMod q × ZMod q, ZMod.stdAddChar (quadPhase A B C r n m z)) / (q : ℂ) ^ 2

private abbrev polarZero {q : ℕ} (a b c : ZMod q) (z : ZMod q × ZMod q) : Prop :=
  2 * (a * z.1 + b * z.2) = 0 ∧ 2 * (b * z.1 + c * z.2) = 0

/-- A primitive symmetric matrix has, modulo every positive modulus, an image
vector on which a linear functional takes the value `1`. Over a prime power
any unit entry suffices, including an off-diagonal entry. -/
private theorem unitPivot (A B C : ℤ) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (q : ℕ) :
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

private theorem card_two_torsion_le (q : ℕ) [NeZero q] :
    Fintype.card {z : ZMod q // 2 * z = 0} ≤ 2 := by
  classical
  let candidates : Finset (ZMod q) := {0, ((q / 2 : ℕ) : ZMod q)}
  have hm (z : {z : ZMod q // 2 * z = 0}) : z.1 ∈ candidates := by
    have hneg : -z.1 = z.1 := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul]
      exact z.2
    rcases (ZMod.neg_eq_self_iff z.1).mp hneg with hz | hz
    · simp [candidates, hz]
    · have hval : z.1.val = q / 2 := by omega
      have hcast : z.1 = ((q / 2 : ℕ) : ZMod q) := by
        rw [← hval, ZMod.natCast_zmod_val]
      simp [candidates, hcast]
  let f (z : {z : ZMod q // 2 * z = 0}) : ↥candidates := ⟨z.1, hm z⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : ↥candidates ↦ z.1) h)
  have hcard : candidates.card ≤ 2 := by
    simpa [candidates] using
      (Finset.card_insert_le (0 : ZMod q) {((q / 2 : ℕ) : ZMod q)})
  exact (Fintype.card_le_of_injective f hf).trans (by simpa using hcard)

private theorem card_polarZero_le (q : ℕ) [NeZero q] (A B C : ℤ)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) :
    Fintype.card {z : ZMod q × ZMod q // polarZero A B C z} ≤ 2 * q := by
  classical
  obtain ⟨u, v, x, y, h⟩ := unitPivot A B C hprim q (NeZero.ne q)
  let a : ZMod q := u * A + v * B
  let b : ZMod q := u * B + v * C
  have hp : a * x + b * y = 1 := by
    dsimp [a, b]
    linear_combination h
  let f (z : {z : ZMod q × ZMod q // polarZero A B C z}) :
      {w : ZMod q // 2 * w = 0} × ZMod q :=
    (⟨a * z.1.1 + b * z.1.2, by
      rcases z.2 with ⟨h₁, h₂⟩
      dsimp [a, b]
      linear_combination u * h₁ + v * h₂⟩, x * z.1.2 - y * z.1.1)
  -- The second coordinate completes the first one to a determinant-one map.
  have hf : Function.Injective f := by
    intro z w he
    have h₁ := congrArg (fun p : {t : ZMod q // 2 * t = 0} × ZMod q ↦ p.1.val) he
    have h₂ := congrArg Prod.snd he
    change a * z.1.1 + b * z.1.2 = a * w.1.1 + b * w.1.2 at h₁
    change x * z.1.2 - y * z.1.1 = x * w.1.2 - y * w.1.1 at h₂
    have e₁ (t : ZMod q × ZMod q) :
        x * (a * t.1 + b * t.2) - b * (x * t.2 - y * t.1) = t.1 := by
      linear_combination t.1 * hp
    have e₂ (t : ZMod q × ZMod q) :
        y * (a * t.1 + b * t.2) + a * (x * t.2 - y * t.1) = t.2 := by
      linear_combination t.2 * hp
    apply Subtype.ext
    exact Prod.ext (by rw [← e₁ z.1, ← e₁ w.1, h₁, h₂])
      (by rw [← e₂ z.1, ← e₂ w.1, h₁, h₂])
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod, ZMod.card]
  exact Nat.mul_le_mul_right q (card_two_torsion_le q)

private theorem card_zero_comp_le {X Y Z : Type*}
    [AddGroup X] [AddGroup Y] [AddGroup Z] [Fintype X] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z] (f : X →+ Y) (g : Y →+ Z) :
    Fintype.card {x : X // g (f x) = 0} ≤
      Fintype.card {x : X // f x = 0} * Fintype.card {y : Y // g y = 0} := by
  classical
  let preimage (y : Y) : X := if h : ∃ x, f x = y then Classical.choose h else 0
  have hpreimage (x : X) : f (preimage (f x)) = f x := by
    have h : ∃ w, f w = f x := ⟨x, rfl⟩
    dsimp only [preimage]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  let encode (x : {x : X // g (f x) = 0}) :
      {w : X // f w = 0} × {y : Y // g y = 0} :=
    (⟨x.1 - preimage (f x.1), by rw [map_sub, hpreimage, sub_self]⟩, ⟨f x.1, x.2⟩)
  have hinj : Function.Injective encode := by
    intro x y he
    have h₁ := congrArg (fun z : {w : X // f w = 0} × {y : Y // g y = 0} ↦ z.1.val) he
    have h₂ := congrArg (fun z : {w : X // f w = 0} × {y : Y // g y = 0} ↦ z.2.val) he
    change (x.1 : X) - preimage (f x.1) = y.1 - preimage (f y.1) at h₁
    change f x.1 = f y.1 at h₂
    rw [h₂] at h₁
    exact Subtype.ext (sub_left_inj.mp h₁)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective encode hinj

private def doubleFirst (q : ℕ) : (ZMod q × ZMod q) →+ (ZMod q × ZMod q) where
  toFun z := (2 * z.1, z.2)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private def polar {q : ℕ} (a b c : ZMod q) : (ZMod q × ZMod q) →+ (ZMod q × ZMod q) where
  toFun z := (2 * (a * z.1 + b * z.2), 2 * (b * z.1 + c * z.2))
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private theorem card_polarZero_scaled_le (q : ℕ) [NeZero q] (A B C : ℤ)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) :
    Fintype.card {z : ZMod q × ZMod q // polarZero (4 * A : ℤ) (2 * B : ℤ) C z} ≤ 8 * q := by
  let R := ZMod q
  let D := doubleFirst q
  let M := polar (q := q) A B C
  have hD : Fintype.card {z : R × R // D z = 0} ≤ 2 := by
    let encode (z : {z : R × R // D z = 0}) : {w : R // 2 * w = 0} :=
      ⟨z.1.1, congrArg Prod.fst z.2⟩
    have hz (z : {z : R × R // D z = 0}) : z.1.2 = 0 := congrArg Prod.snd z.2
    have hinj : Function.Injective encode := fun z w h ↦
      Subtype.ext (Prod.ext (congrArg (fun x : {t : R // 2 * t = 0} ↦ x.val) h)
        ((hz z).trans (hz w).symm))
    exact (Fintype.card_le_of_injective encode hinj).trans (card_two_torsion_le q)
  have hM : Fintype.card {z : R × R // M z = 0} ≤ 2 * q := by
    have he (z : R × R) : M z = 0 ↔ polarZero A B C z := Prod.ext_iff
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
    exact card_polarZero_le q A B C hprim
  have hscaled (z : R × R) :
      polarZero (4 * A : ℤ) (2 * B : ℤ) C z ↔ D (M (D z)) = 0 := by
    change (2 * ((↑(4 * A) : R) * z.1 + ↑(2 * B) * z.2) = 0 ∧
      2 * (↑(2 * B) * z.1 + (C : R) * z.2) = 0) ↔
      (2 * (2 * ((A : R) * (2 * z.1) + (B : R) * z.2)),
        2 * ((B : R) * (2 * z.1) + (C : R) * z.2)) = 0
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    push_cast
    ring_nf
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hscaled)]
  calc
    _ ≤ Fintype.card {z : R × R // D z = 0} * Fintype.card {z : R × R // D (M z) = 0} :=
      card_zero_comp_le D (D.comp M)
    _ ≤ 2 * (Fintype.card {z : R × R // M z = 0} *
        Fintype.card {z : R × R // D z = 0}) := Nat.mul_le_mul hD (card_zero_comp_le M D)
    _ ≤ 2 * ((2 * q) * 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hM hD)
    _ = _ := by omega

private theorem sum_stdAddChar_mul {q : ℕ} [NeZero q] (a : ZMod q) :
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
private theorem norm_complete_sq_le_of_card (q : ℕ) [NeZero q] (A B C : ℤ)
    (r n m : ZMod q) (hr : IsUnit r) (bound : ℕ)
    (hcount : Fintype.card {z : ZMod q × ZMod q // polarZero A B C z} ≤ bound * q) :
    ‖complete q A B C r n m‖ ^ 2 ≤ (bound : ℝ) / q := by
  classical
  let R := ZMod q
  let χ := ZMod.stdAddChar (N := q)
  let f := quadPhase A B C r n m
  let S := ∑ z : R × R, χ (f z)
  let K := polarZero (q := q) A B C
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
    rw [← Finset.sum_mul, sum_stdAddChar_mul, sum_stdAddChar_mul]
    have hr₀ (t : ZMod q) : r * t = 0 ↔ t = 0 := by
      simpa only [mul_zero] using (hr.mul_right_inj (b := t) (c := 0))
    simp only [b₁, b₂, hr₀, K, polarZero]
    split_ifs <;> simp_all [pow_two]
  have hunscaled : ‖S‖ ^ 2 ≤ ((bound * q : ℕ) : ℝ) * (q : ℝ) ^ 2 := by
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

/-- Differencing and orthogonality give the squared complete-sum bound for
every positive modulus, with arbitrary linear frequencies. -/
theorem norm_complete_sq_le (q : ℕ) [NeZero q] (A B C : ℤ) (r n m : ZMod q)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hr : IsUnit r) :
    ‖complete q A B C r n m‖ ^ 2 ≤ 2 / (q : ℝ) := by
  simpa only [Nat.cast_ofNat] using
    norm_complete_sq_le_of_card q A B C r n m hr 2 (card_polarZero_le q A B C hprim)

/-- The uniform version of (5.26) with the dyadic factor retained. -/
private theorem norm_complete_le (q : ℕ) [NeZero q] (A B C : ℤ) (r n m : ZMod q)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hr : IsUnit r) :
    ‖complete q A B C r n m‖ ≤ Real.sqrt (2 / (q : ℝ)) :=
  Real.le_sqrt_of_sq_le (norm_complete_sq_le q A B C r n m hprim hr)

/-- The first coordinate is doubled in the odd-`u` case of §7. The two
doubling maps surrounding the polar map cost at most two each in its kernel. -/
theorem norm_complete_scaled_sq_le (q : ℕ) [NeZero q] (A B C : ℤ) (r n m : ZMod q)
    (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1) (hr : IsUnit r) :
    ‖complete q (4 * A) (2 * B) C r n m‖ ^ 2 ≤ 8 / (q : ℝ) := by
  simpa only [Nat.cast_ofNat] using norm_complete_sq_le_of_card q (4 * A) (2 * B) C r n m hr 8
    (card_polarZero_scaled_le q A B C hprim)

end Kontorovich.ApollonianLocalGlobal
