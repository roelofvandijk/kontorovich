module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Three distinct roots in a short interval give a positive Vandermonde
product annihilating both nonconstant coefficients. -/
theorem quadratic_short_fibre_card_le_two (q L : ℕ) (A B C : ZMod q)
    (h : ∀ z : ℕ, 0 < z → z ≤ L ^ 3 →
      A * (z : ZMod q) = 0 → B * (z : ZMod q) = 0 → False) :
    ((Finset.range L).filter fun n : ℕ =>
      A * (n : ZMod q)^2 + B * (n : ZMod q) + C = 0).card ≤ 2 := by
  by_contra! hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hcard
  rw [Finset.mem_filter, Finset.mem_range] at hx hy hz
  let v : ℤ := ((y : ℤ) - x) * ((z : ℤ) - x) * ((z : ℤ) - y)
  have hv : v ≠ 0 := by
    dsimp [v]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hxy.symm))
      (sub_ne_zero.mpr (by exact_mod_cast hxz.symm))) (sub_ne_zero.mpr (by exact_mod_cast hyz.symm))
  have hbound : v.natAbs ≤ L ^ 3 := by
    have h₁ : ((y : ℤ) - x).natAbs ≤ L := by omega
    have h₂ : ((z : ℤ) - x).natAbs ≤ L := by omega
    have h₃ : ((z : ℤ) - y).natAbs ≤ L := by omega
    simpa only [v, Int.natAbs_mul, pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have ha : A * (v : ZMod q) = 0 := by
    simp only [v, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    linear_combination ((z : ZMod q) - y) * hx.2 - ((z : ZMod q) - x) * hy.2 +
      ((y : ZMod q) - x) * hz.2
  have hb : B * (v : ZMod q) = 0 := by
    simp only [v, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    linear_combination
      -((y : ZMod q) + z) * ((z : ZMod q) - y) * hx.2 +
      ((x : ZMod q) + z) * ((z : ZMod q) - x) * hy.2 -
      ((x : ZMod q) + y) * ((y : ZMod q) - x) * hz.2
  have annihilates (K : ZMod q) (hk : K * (v : ZMod q) = 0) :
      K * (v.natAbs : ZMod q) = 0 := by
    obtain he | he := Int.natAbs_eq v
    · have he' : (v : ZMod q) = (v.natAbs : ZMod q) := by
        simpa using congrArg (fun a : ℤ => (a : ZMod q)) he
      rwa [he'] at hk
    · have he' : (v : ZMod q) = -(v.natAbs : ZMod q) := by
        simpa using congrArg (fun a : ℤ => (a : ZMod q)) he
      rwa [he', mul_neg, neg_eq_zero] at hk
  exact h v.natAbs (Int.natAbs_pos.mpr hv) hbound (annihilates A ha) (annihilates B hb)

end Kontorovich.ApollonianLocalGlobal
